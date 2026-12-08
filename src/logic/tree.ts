/**
 * 判断 Γ ⊢ A を節点とする、木の形の自然演繹 (シーケント形式の自然演繹)。
 *
 *   (Ax)   A ∈ Γ なら  Γ ⊢ A
 *   (∧I)   Γ ⊢ A,  Γ ⊢ B          ⟹  Γ ⊢ A ∧ B
 *   (∧E1)  Γ ⊢ A ∧ B              ⟹  Γ ⊢ A        (∧E2 は右側)
 *   (∨I1)  Γ ⊢ A                  ⟹  Γ ⊢ A ∨ B    (∨I2 は右側)
 *   (∨E)   Γ ⊢ A ∨ B,  Γ, A ⊢ C,  Γ, B ⊢ C  ⟹  Γ ⊢ C
 *   (⇒I)   Γ, A ⊢ B               ⟹  Γ ⊢ A ⇒ B
 *   (⇒E)   Γ ⊢ A ⇒ B,  Γ ⊢ A      ⟹  Γ ⊢ B
 *   (¬I)   Γ, A ⊢ ⊥               ⟹  Γ ⊢ ¬A
 *   (¬E)   Γ ⊢ ¬A,  Γ ⊢ A         ⟹  Γ ⊢ ⊥
 *   (⊥E)   Γ ⊢ ⊥                  ⟹  Γ ⊢ A
 *   (PbC)  Γ, ¬A ⊢ ⊥              ⟹  Γ ⊢ A        (背理法。古典論理のみ)
 *
 * 証明は結論 (根) から上に向かって規則を当てて組み立てる。
 * 規則の「上に何が来るか」は applyRule ただ一つで定義し、UI も検査カーネルもこれを使う。
 */
import { type Formula, Bot, Not, equals, key, show } from './formula';
import { type Logic, type Proof, numberProof } from './proof';
import { prove, provableNJ, provableNK } from './prover';

export interface Judgment {
  /** 仮定の集合 Γ (重複なし、順序は追加順) */
  readonly ctx: readonly Formula[];
  readonly goal: Formula;
}

export type TreeRule = 'Ax' | 'andI' | 'andE1' | 'andE2' | 'orI1' | 'orI2' | 'orE' | 'impI' | 'impE' | 'notI' | 'notE' | 'botE' | 'PbC';

export interface TreeRuleInfo {
  readonly id: TreeRule;
  readonly label: string;
  readonly name: string;
  /** 規則を当てるのに、目標以外に式を 1 つ決める必要があるか (その式の意味) */
  readonly arg?: string;
  readonly classical?: boolean;
  /** 規則の形 (説明用): 上の判断と下の判断 */
  readonly schema: { readonly above: readonly string[]; readonly below: string; readonly side?: string };
}

export const TREE_RULES: Record<TreeRule, TreeRuleInfo> = {
  Ax: { id: 'Ax', label: 'Ax', name: '仮定 (公理)', schema: { above: [], below: 'Γ ⊢ A', side: 'A ∈ Γ' } },
  andI: { id: 'andI', label: '∧I', name: '連言導入', schema: { above: ['Γ ⊢ A', 'Γ ⊢ B'], below: 'Γ ⊢ A ∧ B' } },
  andE1: { id: 'andE1', label: '∧E1', name: '連言除去 (左)', arg: '相方の B', schema: { above: ['Γ ⊢ A ∧ B'], below: 'Γ ⊢ A' } },
  andE2: { id: 'andE2', label: '∧E2', name: '連言除去 (右)', arg: '相方の A', schema: { above: ['Γ ⊢ A ∧ B'], below: 'Γ ⊢ B' } },
  orI1: { id: 'orI1', label: '∨I1', name: '選言導入 (左)', schema: { above: ['Γ ⊢ A'], below: 'Γ ⊢ A ∨ B' } },
  orI2: { id: 'orI2', label: '∨I2', name: '選言導入 (右)', schema: { above: ['Γ ⊢ B'], below: 'Γ ⊢ A ∨ B' } },
  orE: { id: 'orE', label: '∨E', name: '選言除去 (場合分け)', arg: '場合分けする A ∨ B', schema: { above: ['Γ ⊢ A ∨ B', 'Γ, A ⊢ C', 'Γ, B ⊢ C'], below: 'Γ ⊢ C' } },
  impI: { id: 'impI', label: '⇒I', name: '含意導入', schema: { above: ['Γ, A ⊢ B'], below: 'Γ ⊢ A ⇒ B' } },
  impE: { id: 'impE', label: '⇒E', name: '含意除去', arg: '前件 A', schema: { above: ['Γ ⊢ A ⇒ B', 'Γ ⊢ A'], below: 'Γ ⊢ B' } },
  notI: { id: 'notI', label: '¬I', name: '否定導入', schema: { above: ['Γ, A ⊢ ⊥'], below: 'Γ ⊢ ¬A' } },
  notE: { id: 'notE', label: '¬E', name: '否定除去', arg: '矛盾させる A', schema: { above: ['Γ ⊢ ¬A', 'Γ ⊢ A'], below: 'Γ ⊢ ⊥' } },
  botE: { id: 'botE', label: '⊥E', name: '矛盾からの爆発', schema: { above: ['Γ ⊢ ⊥'], below: 'Γ ⊢ A' } },
  PbC: { id: 'PbC', label: 'PbC', name: '背理法', classical: true, schema: { above: ['Γ, ¬A ⊢ ⊥'], below: 'Γ ⊢ A' } },
};

export const RULE_ORDER: readonly TreeRule[] = ['Ax', 'impI', 'impE', 'andI', 'andE1', 'andE2', 'orI1', 'orI2', 'orE', 'notI', 'notE', 'botE', 'PbC'];

export function treeRulesFor(logic: Logic): TreeRuleInfo[] {
  return RULE_ORDER.map((r) => TREE_RULES[r]).filter((r) => logic === 'NK' || !r.classical);
}

export function extend(ctx: readonly Formula[], f: Formula): Formula[] {
  return ctx.some((g) => equals(g, f)) ? [...ctx] : [...ctx, f];
}

export function inCtx(ctx: readonly Formula[], f: Formula): boolean {
  return ctx.some((g) => equals(g, f));
}

export function sameCtx(a: readonly Formula[], b: readonly Formula[]): boolean {
  const ka = new Set(a.map(key));
  const kb = new Set(b.map(key));
  return ka.size === kb.size && [...ka].every((k) => kb.has(k));
}

export function sameJudgment(a: Judgment, b: Judgment): boolean {
  return equals(a.goal, b.goal) && sameCtx(a.ctx, b.ctx);
}

export function judgmentKey(j: Judgment): string {
  return [...new Set(j.ctx.map(key))].sort().join(',') + ' ⊢ ' + key(j.goal);
}

/**
 * 判断 j に規則 rule を (必要なら式 arg とともに) 当てたとき、上に並ぶ判断の列。
 * 当てられなければ理由の文字列を返す。
 */
export function applyRule(j: Judgment, rule: TreeRule, logic: Logic, arg?: Formula): Judgment[] | string {
  const { ctx, goal: g } = j;
  const info = TREE_RULES[rule];
  if (info.classical && logic !== 'NK') return `(${info.label}) は古典論理 NK の規則です。NJ では使えません`;
  if (info.arg && !arg) return `(${info.label}) を使うには「${info.arg}」を決めてください`;
  const at = (goal: Formula, add?: Formula): Judgment => ({ ctx: add ? extend(ctx, add) : ctx, goal });
  switch (rule) {
    case 'Ax':
      return inCtx(ctx, g) ? [] : `${show(g)} は仮定 Γ に含まれていません`;
    case 'andI':
      return g.k === 'and' ? [at(g.a), at(g.b)] : '(∧I) は目標が A ∧ B の形のときに使います';
    case 'andE1':
      return [at({ k: 'and', a: g, b: arg! })];
    case 'andE2':
      return [at({ k: 'and', a: arg!, b: g })];
    case 'orI1':
      return g.k === 'or' ? [at(g.a)] : '(∨I1) は目標が A ∨ B の形のときに使います';
    case 'orI2':
      return g.k === 'or' ? [at(g.b)] : '(∨I2) は目標が A ∨ B の形のときに使います';
    case 'orE':
      return arg!.k === 'or' ? [at(arg!), at(g, arg!.a), at(g, arg!.b)] : `${show(arg!)} は A ∨ B の形ではありません`;
    case 'impI':
      return g.k === 'imp' ? [at(g.b, g.a)] : '(⇒I) は目標が A ⇒ B の形のときに使います';
    case 'impE':
      return [at({ k: 'imp', a: arg!, b: g }), at(arg!)];
    case 'notI':
      return g.k === 'not' ? [at(Bot, g.a)] : '(¬I) は目標が ¬A の形のときに使います';
    case 'notE':
      return g.k === 'bot' ? [at(Not(arg!)), at(arg!)] : '(¬E) は目標が ⊥ のときに使います';
    case 'botE':
      return g.k === 'bot' ? '目標がすでに ⊥ です' : [at(Bot)];
    case 'PbC':
      return g.k === 'bot' ? '目標が ⊥ のときに背理法を使っても意味がありません' : [at(Bot, Not(g))];
  }
}

// ---------------------------------------------------------------------------
// 証明木
// ---------------------------------------------------------------------------

export interface TreeNode {
  readonly j: Judgment;
  /** 未定 (まだ規則を当てていない目標) なら undefined */
  readonly rule?: TreeRule;
  readonly arg?: Formula;
  readonly children: readonly TreeNode[];
}

export const openNode = (j: Judgment): TreeNode => ({ j, children: [] });

export interface TreeCheck {
  readonly ok: boolean;
  readonly complete: boolean;
  readonly errors: string[];
  readonly open: number;
}

/**
 * 検査カーネル: 各節点で、規則と式から決まる「上の判断」と、実際の子の判断が完全に一致するかを確かめる。
 * 未定の目標が残っていなければ complete。
 */
export function checkTree(root: TreeNode, expected: Judgment, logic: Logic): TreeCheck {
  const errors: string[] = [];
  let open = 0;
  if (!sameJudgment(root.j, expected)) errors.push('根の判断が問題と一致しません');
  const walk = (n: TreeNode) => {
    if (!n.rule) {
      open++;
      if (n.children.length) errors.push('未定の目標に子があります');
      return;
    }
    const above = applyRule(n.j, n.rule, logic, n.arg);
    if (typeof above === 'string') {
      errors.push(`${showJudgment(n.j)}: ${above}`);
      return;
    }
    if (above.length !== n.children.length || !above.every((a, i) => sameJudgment(a, n.children[i].j))) {
      errors.push(`${showJudgment(n.j)}: (${TREE_RULES[n.rule].label}) の上の判断が正しくありません`);
    }
    n.children.forEach(walk);
  };
  walk(root);
  return { ok: errors.length === 0, complete: errors.length === 0 && open === 0, errors, open };
}

export function showJudgment(j: Judgment): string {
  return `${j.ctx.map(show).join(', ')} ⊢ ${show(j.goal)}`;
}

export function countNodes(n: TreeNode): number {
  return 1 + n.children.reduce((s, c) => s + countNodes(c), 0);
}

export function treeHeight(n: TreeNode): number {
  return 1 + Math.max(0, ...n.children.map(treeHeight));
}

/** 前順 (根 → 左の子 → ...) に並べた、未定でない節点の列 (お手本の再生順) */
export function preorder(n: TreeNode, acc: TreeNode[] = []): TreeNode[] {
  acc.push(n);
  n.children.forEach((c) => preorder(c, acc));
  return acc;
}

// ---------------------------------------------------------------------------
// 自動証明器の出力 (フィッチ形式) を証明木に変換する
// ---------------------------------------------------------------------------

/**
 * フィッチ形式の証明を、判断の木に変換する。
 * 行 n を Γ のもとで導く木を、参照をたどって再帰的に作る (箱は仮定を Γ に足して入る)。
 * 仮定は増える一方なので、外側で導いた式を内側で使っても同じ形の木がそのまま成り立つ。
 */
export function fitchToTree(proof: Proof, premises: readonly Formula[], goal: Formula): TreeNode {
  const { lines } = numberProof(proof);
  const ln = (n: number) => lines[n - 1].line;
  const build = (n: number, ctx: readonly Formula[]): TreeNode => {
    const line = ln(n);
    const f = line.formula;
    const j: Judgment = { ctx, goal: f };
    const refLine = (i: number) => line.refs[i] as number;
    const refBox = (i: number) => line.refs[i] as readonly [number, number];
    const node = (rule: TreeRule, children: TreeNode[], arg?: Formula): TreeNode => ({ j, rule, arg, children });
    if (inCtx(ctx, f) && line.rule !== 'reit') return node('Ax', []);
    switch (line.rule) {
      case 'premise':
      case 'assume':
        return node('Ax', []);
      case 'reit':
        return build(refLine(0), ctx);
      case 'andI': {
        if (f.k !== 'and') break;
        const [x, y] = [refLine(0), refLine(1)];
        const [l, r] = equals(ln(x).formula, f.a) ? [x, y] : [y, x];
        return node('andI', [build(l, ctx), build(r, ctx)]);
      }
      case 'andE': {
        const c = ln(refLine(0)).formula;
        if (c.k !== 'and') break;
        const left = equals(c.a, f);
        return node(left ? 'andE1' : 'andE2', [build(refLine(0), ctx)], left ? c.b : c.a);
      }
      case 'orI': {
        if (f.k !== 'or') break;
        const left = equals(f.a, ln(refLine(0)).formula);
        return node(left ? 'orI1' : 'orI2', [build(refLine(0), ctx)]);
      }
      case 'orE': {
        const d = ln(refLine(0)).formula;
        if (d.k !== 'or') break;
        const [b1, b2] = [refBox(1), refBox(2)];
        const [bl, br] = equals(ln(b1[0]).formula, d.a) ? [b1, b2] : [b2, b1];
        return node('orE', [build(refLine(0), ctx), build(bl[1], extend(ctx, d.a)), build(br[1], extend(ctx, d.b))], d);
      }
      case 'impI': {
        if (f.k !== 'imp') break;
        return node('impI', [build(refBox(0)[1], extend(ctx, f.a))]);
      }
      case 'impE': {
        const [x, y] = [refLine(0), refLine(1)];
        const [fn, a] = ln(x).formula.k === 'imp' && equals((ln(x).formula as { a: Formula }).a, ln(y).formula) ? [x, y] : [y, x];
        return node('impE', [build(fn, ctx), build(a, ctx)], ln(a).formula);
      }
      case 'notI': {
        if (f.k !== 'not') break;
        return node('notI', [build(refBox(0)[1], extend(ctx, f.a))]);
      }
      case 'notE': {
        const [x, y] = [refLine(0), refLine(1)];
        const [neg, pos] = ln(x).formula.k === 'not' && equals((ln(x).formula as { a: Formula }).a, ln(y).formula) ? [x, y] : [y, x];
        return node('notE', [build(neg, ctx), build(pos, ctx)], ln(pos).formula);
      }
      case 'botE':
        return node('botE', [build(refLine(0), ctx)]);
      case 'raa':
        return node('PbC', [build(refBox(0)[1], extend(ctx, Not(f)))]);
      case 'dne':
      case 'lem':
        break;
    }
    throw new Error(`内部エラー: 行 ${n} (${line.rule}) を木に変換できません`);
  };
  const root = build(lines.length, [...premises]);
  if (!equals(root.j.goal, goal)) throw new Error('内部エラー: 根が結論と一致しません');
  return root;
}

/** 判断 j のお手本の証明木 (証明できなければ null)。自動証明器の証明を変換し、カーネルで検査してから返す。 */
export function sampleTree(j: Judgment, logic: Logic): TreeNode | null {
  const r = prove({ premises: j.ctx, conclusion: j.goal }, logic);
  if (!r.provable) return null;
  const t = fitchToTree(r.proof!, j.ctx, j.goal);
  if (!checkTree(t, j, logic).complete) throw new Error('内部エラー: お手本の木が検査を通りません');
  return t;
}

/** 判断 j が証明可能か (G4ip、NK では Glivenko 経由)。必ず停止し、結果は一つに定まる。 */
export function decide(j: Judgment, logic: Logic): boolean {
  const s = { premises: j.ctx, conclusion: j.goal };
  return logic === 'NK' ? provableNK(s) : provableNJ(s);
}

/**
 * ヒント帳: 「判断 → その判断を示す木」を覚えておく。
 * 子から先に (後順で) 登録し、先に登録したものを優先するので、各判断が指す木の子は必ずそれより前に
 * 登録された判断になる。したがってヒントに従い続けると、同じ判断に戻ることなく有限の手数で木が完成する。
 */
export class HintBook {
  private readonly book = new Map<string, TreeNode>();
  constructor(private readonly logic: Logic) {}

  /** 判断 j に当てるべき規則を持つ節点。証明できなければ null。 */
  for(j: Judgment): TreeNode | null {
    const k = judgmentKey(j);
    const hit = this.book.get(k);
    if (hit) return hit;
    const t = sampleTree(j, this.logic);
    if (!t) return null;
    const register = (n: TreeNode) => {
      n.children.forEach(register);
      const nk = judgmentKey(n.j);
      if (!this.book.has(nk)) this.book.set(nk, n);
    };
    register(t);
    return this.book.get(k)!;
  }
}
