/**
 * 自動証明器 (決定手続き)。
 *
 * 直観主義命題論理の決定手続きとして Dyckhoff の縮約なしシーケント計算 G4ip (LJT) を使う。
 * G4ip は各規則で式の多重集合の重みが真に減るため、ループ検出なしで必ず停止する。
 * したがって「探索が失敗した」ことは「証明が存在しない」ことの証明になる。
 *
 * 見つかった導出は自然演繹 (フィッチ形式) の証明に翻訳し、独立した検査カーネルで再検査する。
 *
 * 古典論理 (NK) は Glivenko の定理
 *   Γ ⊢_NK φ  ⇔  Γ, ¬φ ⊢_NJ ⊥
 * を用いて直観主義の探索に帰着し、最後に背理法 (RAA) を 1 回使う証明に翻訳する。
 */
import { type Formula, Bot, Not, asImplication, equals, key, mkImp } from './formula';
import { type Logic, type Proof, type ProofItem, type Ref, type RuleId, countLines } from './proof';
import type { Sequent } from './checker';
import { type Term, naturalSearch } from './natural';

// ---------------------------------------------------------------------------
// G4ip の導出木
// ---------------------------------------------------------------------------

export type Deriv =
  | { readonly r: 'ax' }
  | { readonly r: 'botL' }
  | { readonly r: 'andL'; readonly f: Formula; readonly sub: Deriv }
  | { readonly r: 'andR'; readonly left: Deriv; readonly right: Deriv }
  | { readonly r: 'impR'; readonly sub: Deriv }
  | { readonly r: 'orR'; readonly side: 0 | 1; readonly sub: Deriv }
  | { readonly r: 'orL'; readonly f: Formula; readonly left: Deriv; readonly right: Deriv }
  /** 前件が文脈にある含意: Γ, A, A→B ⇒ C  ⟸  Γ, A, B ⇒ C (G4ip の L0→ の一般化) */
  | { readonly r: 'mp'; readonly imp: Formula; readonly sub: Deriv }
  /** (A∧B)→D ⟹ A→(B→D) */
  | { readonly r: 'impAnd'; readonly imp: Formula; readonly nf: Formula; readonly sub: Deriv }
  /** (A∨B)→D ⟹ A→D, B→D */
  | { readonly r: 'impOr'; readonly imp: Formula; readonly f1: Formula; readonly f2: Formula; readonly sub: Deriv }
  /** (A→B)→D: 左 Γ, B→D ⇒ A→B / 右 Γ, D ⇒ C */
  | { readonly r: 'impImp'; readonly imp: Formula; readonly nf: Formula; readonly left: Deriv; readonly right: Deriv }
  /** ⊥→D は常に成り立つので捨てる */
  | { readonly r: 'drop'; readonly imp: Formula; readonly sub: Deriv };

export class SearchBudgetExceeded extends Error {
  constructor() {
    super('証明探索の上限に達しました');
  }
}

export interface SearchStats {
  calls: number;
}

/** 文脈 (式の集合)。キーで重複を除く。 */
type Ctx = ReadonlyMap<string, Formula>;

function ctxWith(ctx: Ctx, add: readonly Formula[], remove: readonly Formula[] = []): Ctx {
  const m = new Map(ctx);
  for (const f of remove) m.delete(key(f));
  for (const f of add) m.set(key(f), f);
  return m;
}

function ctxKey(ctx: Ctx, goal: Formula): string {
  return [...ctx.keys()].sort().join(' , ') + ' ⊢ ' + key(goal);
}

/**
 * G4ip で Γ ⇒ goal を探索する。証明が存在すれば導出木、存在しなければ null。
 * budget を超えたら SearchBudgetExceeded を投げる (判定不能を「不可能」と取り違えないため)。
 */
export function searchG4ip(premises: readonly Formula[], goal: Formula, budget = 200_000, stats: SearchStats = { calls: 0 }): Deriv | null {
  const memo = new Map<string, Deriv | null>();

  const search = (ctx: Ctx, goal: Formula): Deriv | null => {
    const mk = ctxKey(ctx, goal);
    const cached = memo.get(mk);
    if (cached !== undefined) return cached;
    if (++stats.calls > budget) throw new SearchBudgetExceeded();
    const res = step(ctx, goal);
    memo.set(mk, res);
    return res;
  };

  const step = (ctx: Ctx, goal: Formula): Deriv | null => {
    const fs = [...ctx.values()];
    // --- 公理 ---
    if (ctx.has(key(Bot))) return { r: 'botL' };
    if (ctx.has(key(goal))) return { r: 'ax' };

    // --- 可逆な規則 (適用しても証明可能性が変わらないので、バックトラック不要) ---
    for (const f of fs) {
      if (f.k === 'and') {
        const sub = search(ctxWith(ctx, [f.a, f.b], [f]), goal);
        return sub && { r: 'andL', f, sub };
      }
    }
    if (goal.k === 'and') {
      const left = search(ctx, goal.a);
      if (!left) return null;
      const right = search(ctx, goal.b);
      return right && { r: 'andR', left, right };
    }
    const gi = asImplication(goal);
    if (gi) {
      const sub = search(ctxWith(ctx, [gi.a]), gi.b);
      return sub && { r: 'impR', sub };
    }
    for (const f of fs) {
      const v = asImplication(f);
      if (!v) continue;
      if (v.a.k === 'bot') {
        const sub = search(ctxWith(ctx, [], [f]), goal);
        return sub && { r: 'drop', imp: f, sub };
      }
      if (ctx.has(key(v.a))) {
        const sub = search(ctxWith(ctx, [v.b], [f]), goal);
        return sub && { r: 'mp', imp: f, sub };
      }
      if (v.a.k === 'and') {
        const nf = mkImp(v.a.a, mkImp(v.a.b, v.b));
        const sub = search(ctxWith(ctx, [nf], [f]), goal);
        return sub && { r: 'impAnd', imp: f, nf, sub };
      }
      if (v.a.k === 'or') {
        const f1 = mkImp(v.a.a, v.b);
        const f2 = mkImp(v.a.b, v.b);
        const sub = search(ctxWith(ctx, [f1, f2], [f]), goal);
        return sub && { r: 'impOr', imp: f, f1, f2, sub };
      }
    }
    for (const f of fs) {
      if (f.k === 'or') {
        const left = search(ctxWith(ctx, [f.a], [f]), goal);
        if (!left) return null;
        const right = search(ctxWith(ctx, [f.b], [f]), goal);
        return right && { r: 'orL', f, left, right };
      }
    }

    // --- 可逆でない規則 (すべての選択肢を試す) ---
    if (goal.k === 'or') {
      const l = search(ctx, goal.a);
      if (l) return { r: 'orR', side: 0, sub: l };
      const r = search(ctx, goal.b);
      if (r) return { r: 'orR', side: 1, sub: r };
    }
    for (const f of fs) {
      const v = asImplication(f);
      if (!v) continue;
      const inner = asImplication(v.a);
      if (!inner) continue;
      const nf = mkImp(inner.b, v.b);
      const left = search(ctxWith(ctx, [nf], [f]), v.a);
      if (!left) continue;
      const right = search(ctxWith(ctx, [v.b], [f]), goal);
      if (right) return { r: 'impImp', imp: f, nf, left, right };
    }
    return null;
  };

  const ctx = ctxWith(new Map(), premises);
  return search(ctx, goal);
}

// ---------------------------------------------------------------------------
// 導出木 → フィッチ形式の証明
// ---------------------------------------------------------------------------

type IRef = { line: number } | { box: number };
type ILine = { type: 'line'; id: number; formula: Formula; rule: RuleId; refs: IRef[] };
type IBox = { type: 'box'; id: number; items: IItem[] };
type IItem = ILine | IBox;

class FitchBuilder {
  private nextId = 0;
  readonly root: IItem[] = [];
  private stack: IItem[][] = [this.root];
  readonly lineById = new Map<number, ILine>();
  readonly boxById = new Map<number, IBox>();

  private get cur(): IItem[] {
    return this.stack[this.stack.length - 1];
  }

  add(formula: Formula, rule: RuleId, refs: IRef[]): number {
    const line: ILine = { type: 'line', id: this.nextId++, formula, rule, refs };
    this.cur.push(line);
    this.lineById.set(line.id, line);
    return line.id;
  }

  open(assumption: Formula): number {
    const box: IBox = { type: 'box', id: this.nextId++, items: [] };
    this.cur.push(box);
    this.boxById.set(box.id, box);
    this.stack.push(box.items);
    return this.add(assumption, 'assume', []);
  }

  /** 箱を閉じる。結果の行が箱の最後の行でなければ反復で写す。 */
  close(result: number): IRef {
    const items = this.cur;
    const last = items[items.length - 1];
    if (!(last.type === 'line' && last.id === result)) {
      this.add(this.lineById.get(result)!.formula, 'reit', [{ line: result }]);
    }
    this.stack.pop();
    const parent = this.cur;
    return { box: (parent[parent.length - 1] as IBox).id };
  }

  formulaOf(id: number): Formula {
    return this.lineById.get(id)!.formula;
  }
}

const introRule = (f: Formula): RuleId => (f.k === 'not' ? 'notI' : 'impI');
const elimRule = (imp: Formula): RuleId => (imp.k === 'not' ? 'notE' : 'impE');

type Env = ReadonlyMap<string, number>;

function envWith(env: Env, add: [Formula, number][], remove: Formula[] = []): Env {
  const m = new Map(env);
  for (const f of remove) m.delete(key(f));
  for (const [f, id] of add) m.set(key(f), id);
  return m;
}

function emit(b: FitchBuilder, d: Deriv, env: Env, goal: Formula): number {
  const get = (f: Formula): number => {
    const id = env.get(key(f));
    if (id === undefined) throw new Error(`内部エラー: 文脈に ${key(f)} がありません`);
    return id;
  };
  switch (d.r) {
    case 'ax':
      return get(goal);
    case 'botL': {
      const bot = get(Bot);
      return goal.k === 'bot' ? bot : b.add(goal, 'botE', [{ line: bot }]);
    }
    case 'andL': {
      if (d.f.k !== 'and') throw new Error('内部エラー');
      const e = get(d.f);
      const l1 = b.add(d.f.a, 'andE', [{ line: e }]);
      const l2 = b.add(d.f.b, 'andE', [{ line: e }]);
      return emit(b, d.sub, envWith(env, [[d.f.a, l1], [d.f.b, l2]], [d.f]), goal);
    }
    case 'andR': {
      if (goal.k !== 'and') throw new Error('内部エラー');
      const l = emit(b, d.left, env, goal.a);
      const r = emit(b, d.right, env, goal.b);
      return b.add(goal, 'andI', [{ line: l }, { line: r }]);
    }
    case 'impR': {
      const v = asImplication(goal)!;
      const a = b.open(v.a);
      const res = emit(b, d.sub, envWith(env, [[v.a, a]]), v.b);
      const box = b.close(res);
      return b.add(goal, introRule(goal), [box]);
    }
    case 'orR': {
      if (goal.k !== 'or') throw new Error('内部エラー');
      const s = emit(b, d.sub, env, d.side === 0 ? goal.a : goal.b);
      return b.add(goal, 'orI', [{ line: s }]);
    }
    case 'orL': {
      if (d.f.k !== 'or') throw new Error('内部エラー');
      const e = get(d.f);
      const a = b.open(d.f.a);
      const box1 = b.close(emit(b, d.left, envWith(env, [[d.f.a, a]], [d.f]), goal));
      const c = b.open(d.f.b);
      const box2 = b.close(emit(b, d.right, envWith(env, [[d.f.b, c]], [d.f]), goal));
      return b.add(goal, 'orE', [{ line: e }, box1, box2]);
    }
    case 'mp': {
      const v = asImplication(d.imp)!;
      const l = b.add(v.b, elimRule(d.imp), [{ line: get(d.imp) }, { line: get(v.a) }]);
      return emit(b, d.sub, envWith(env, [[v.b, l]], [d.imp]), goal);
    }
    case 'impAnd': {
      // (A∧B)→D から A→(B→D) を導く
      const v = asImplication(d.imp)!;
      if (v.a.k !== 'and') throw new Error('内部エラー');
      const ii = get(d.imp);
      const inner = mkImp(v.a.b, v.b);
      const x = b.open(v.a.a);
      const y = b.open(v.a.b);
      const ab = b.add(v.a, 'andI', [{ line: x }, { line: y }]);
      const dd = b.add(v.b, elimRule(d.imp), [{ line: ii }, { line: ab }]);
      const box2 = b.close(dd);
      const il = b.add(inner, introRule(inner), [box2]);
      const box1 = b.close(il);
      const nfl = b.add(d.nf, introRule(d.nf), [box1]);
      return emit(b, d.sub, envWith(env, [[d.nf, nfl]], [d.imp]), goal);
    }
    case 'impOr': {
      // (A∨B)→D から A→D と B→D を導く
      const v = asImplication(d.imp)!;
      if (v.a.k !== 'or') throw new Error('内部エラー');
      const ii = get(d.imp);
      const derive = (part: Formula, nf: Formula): number => {
        const x = b.open(part);
        const o = b.add(v.a, 'orI', [{ line: x }]);
        const dd = b.add(v.b, elimRule(d.imp), [{ line: ii }, { line: o }]);
        return b.add(nf, introRule(nf), [b.close(dd)]);
      };
      const l1 = derive(v.a.a, d.f1);
      const l2 = derive(v.a.b, d.f2);
      return emit(b, d.sub, envWith(env, [[d.f1, l1], [d.f2, l2]], [d.imp]), goal);
    }
    case 'impImp': {
      // (A→B)→D から B→D を導き、それを使って A→B を示し、→E で D を得る
      const v = asImplication(d.imp)!;
      const inner = asImplication(v.a)!;
      const ii = get(d.imp);
      const y = b.open(inner.b);
      b.open(inner.a);
      const box2 = b.close(y);
      const xl = b.add(v.a, introRule(v.a), [box2]);
      const dd = b.add(v.b, elimRule(d.imp), [{ line: ii }, { line: xl }]);
      const nfl = b.add(d.nf, introRule(d.nf), [b.close(dd)]);
      const t = emit(b, d.left, envWith(env, [[d.nf, nfl]], [d.imp]), v.a);
      const dl = b.add(v.b, elimRule(d.imp), [{ line: ii }, { line: t }]);
      return emit(b, d.right, envWith(env, [[v.b, dl]], [d.imp]), goal);
    }
    case 'drop':
      return emit(b, d.sub, envWith(env, [], [d.imp]), goal);
  }
}

/** 結論に寄与しない行・箱を取り除き、行番号付きの証明に変換する。前提の行は常に残す。 */
function finalize(b: FitchBuilder, result: number): Proof {
  const needed = new Set<number>();
  const neededBoxes = new Set<number>();
  const work = [result];
  for (const item of b.root) if (item.type === 'line' && item.rule === 'premise') work.push(item.id);
  const lastLineOf = (box: IBox): ILine => box.items[box.items.length - 1] as ILine;
  while (work.length) {
    const id = work.pop()!;
    if (needed.has(id)) continue;
    needed.add(id);
    for (const ref of b.lineById.get(id)!.refs) {
      if ('line' in ref) work.push(ref.line);
      else {
        const box = b.boxById.get(ref.box)!;
        neededBoxes.add(box.id);
        work.push((box.items[0] as ILine).id, lastLineOf(box).id);
      }
    }
  }

  const prune = (items: IItem[]): IItem[] =>
    items.flatMap((it): IItem[] => {
      if (it.type === 'line') return needed.has(it.id) ? [it] : [];
      return neededBoxes.has(it.id) ? [{ ...it, items: prune(it.items) }] : [];
    });
  const pruned = prune(b.root);

  // 行番号を振る
  const num = new Map<number, number>();
  const range = new Map<number, [number, number]>();
  let n = 0;
  const assign = (items: IItem[]) => {
    for (const it of items) {
      if (it.type === 'line') num.set(it.id, ++n);
      else {
        const from = n + 1;
        assign(it.items);
        range.set(it.id, [from, n]);
      }
    }
  };
  assign(pruned);

  const convert = (items: IItem[]): ProofItem[] =>
    items.map((it): ProofItem => {
      if (it.type === 'box') return { type: 'box', items: convert(it.items) };
      const refs: Ref[] = it.refs.map((r) => ('line' in r ? num.get(r.line)! : range.get(r.box)!));
      return { type: 'line', line: { formula: it.formula, rule: it.rule, refs } };
    });
  return convert(pruned);
}

// ---------------------------------------------------------------------------
// 公開 API
// ---------------------------------------------------------------------------

export interface ProveResult {
  readonly provable: boolean;
  /** 証明可能なときの模範解答 (フィッチ形式) */
  readonly proof?: Proof;
  /** NK で、直観主義では証明できず背理法が本質的に必要だった */
  readonly needsClassical?: boolean;
  readonly searchCalls: number;
}

/**
 * 与えられたシーケントを指定の論理で判定し、証明可能なら証明を構成する。
 * 戻り値の provable は G4ip の完全性・停止性によって決定的に確定する。
 * 模範解答は「自然演繹の直接探索」と「G4ip 導出の翻訳」のうち短い方を採る。
 */
export function prove(seq: Sequent, logic: Logic, budget = 200_000): ProveResult {
  const stats: SearchStats = { calls: 0 };
  const d = searchG4ip(seq.premises, seq.conclusion, budget, stats);
  if (d) {
    const viaG4 = build(seq, (b, env) => emit(b, d, env, seq.conclusion));
    return { provable: true, proof: shorter(viaG4, natural(seq, false)), searchCalls: stats.calls };
  }
  if (logic === 'NJ') return { provable: false, searchCalls: stats.calls };

  // Glivenko: Γ ⊢_NK φ ⇔ Γ, ¬φ ⊢_NJ ⊥
  const neg = Not(seq.conclusion);
  const dc = searchG4ip([...seq.premises, neg], Bot, budget, stats);
  if (!dc) return { provable: false, searchCalls: stats.calls };
  const viaG4 = build(seq, (b, env) => {
    const a = b.open(neg);
    const res = emit(b, dc, envWith(env, [[neg, a]]), Bot);
    return b.add(seq.conclusion, 'raa', [b.close(res)]);
  });
  return { provable: true, proof: shorter(viaG4, natural(seq, true)), needsClassical: true, searchCalls: stats.calls };
}

function natural(seq: Sequent, classical: boolean): Proof | null {
  const t = naturalSearch(seq.premises, seq.conclusion, { classical });
  return t && build(seq, (b, env) => emitTerm(b, t, new Map(env)));
}

function shorter(a: Proof, b: Proof | null): Proof {
  return b && countLines(b) <= countLines(a) ? b : a;
}

/** 自然演繹の証明項をフィッチ形式に書き出す。同じ式が既に使える行にあれば再利用する。 */
function emitTerm(b: FitchBuilder, t: Term, env: Map<string, number>): number {
  const f = t.t === 'notE' ? Bot : t.f;
  const existing = env.get(key(f));
  if (existing !== undefined) return existing;
  if (t.t === 'hyp') throw new Error(`内部エラー: 文脈に ${key(t.f)} がありません`);
  const add = (rule: RuleId, refs: IRef[]) => {
    const id = b.add(f, rule, refs);
    env.set(key(f), id);
    return id;
  };
  const sub = (assumption: Formula, body: Term): IRef => {
    const inner = new Map(env);
    const a = b.open(assumption);
    inner.set(key(assumption), a);
    return b.close(emitTerm(b, body, inner));
  };
  switch (t.t) {
    case 'andI':
      return add('andI', [{ line: emitTerm(b, t.l, env) }, { line: emitTerm(b, t.r, env) }]);
    case 'andE':
    case 'orI':
    case 'botE':
      return add(t.t, [{ line: emitTerm(b, t.p, env) }]);
    case 'orE': {
      if (t.disj.k !== 'or') throw new Error('内部エラー');
      const e = emitTerm(b, t.p, env);
      const box1 = sub(t.disj.a, t.l);
      const box2 = sub(t.disj.b, t.r);
      return add('orE', [{ line: e }, box1, box2]);
    }
    case 'impI':
    case 'notI': {
      const v = asImplication(t.f)!;
      return add(t.t, [sub(v.a, t.body)]);
    }
    case 'raa':
      return add('raa', [sub(Not(t.f), t.body)]);
    case 'impE':
      return add('impE', [{ line: emitTerm(b, t.fn, env) }, { line: emitTerm(b, t.arg, env) }]);
    case 'notE':
      return add('notE', [{ line: emitTerm(b, t.neg, env) }, { line: emitTerm(b, t.pos, env) }]);
  }
}

function build(seq: Sequent, body: (b: FitchBuilder, env: Env) => number): Proof {
  const b = new FitchBuilder();
  let env: Env = new Map();
  for (const p of seq.premises) {
    if (env.has(key(p))) continue;
    env = envWith(env, [[p, b.add(p, 'premise', [])]]);
  }
  let result = body(b, env);
  // 結論が最外部の最後の行になるようにする (前提そのものが結論の場合など)
  const last = b.root[b.root.length - 1];
  if (!(last && last.type === 'line' && last.id === result && equals(last.formula, seq.conclusion))) {
    result = b.add(seq.conclusion, 'reit', [{ line: result }]);
  }
  return finalize(b, result);
}

/** 直観主義で証明可能か (導出は作らない)。 */
export function provableNJ(seq: Sequent, budget?: number): boolean {
  return searchG4ip(seq.premises, seq.conclusion, budget) !== null;
}

/** 古典論理で証明可能か (G4ip + Glivenko)。 */
export function provableNK(seq: Sequent, budget?: number): boolean {
  return provableNJ(seq, budget) || searchG4ip([...seq.premises, Not(seq.conclusion)], Bot, budget) !== null;
}
