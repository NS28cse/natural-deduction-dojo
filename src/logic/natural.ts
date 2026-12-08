/**
 * 「人間らしい」模範解答を作るための、自然演繹の直接探索 (intercalation 探索)。
 *
 * これは証明の見た目をよくするためだけの補助であり、成否の判定には使わない。
 * (判定は停止性が保証された G4ip が行う。) 深さ制限つきの反復深化で探索し、
 * 予算内に見つからなければ null を返して、G4ip からの翻訳に任せる。
 */
import { type Formula, Bot, Not, equals, key } from './formula';

export type Term =
  | { readonly t: 'hyp'; readonly f: Formula }
  | { readonly t: 'andI'; readonly f: Formula; readonly l: Term; readonly r: Term }
  | { readonly t: 'andE'; readonly f: Formula; readonly p: Term }
  | { readonly t: 'orI'; readonly f: Formula; readonly p: Term }
  | { readonly t: 'orE'; readonly f: Formula; readonly p: Term; readonly disj: Formula; readonly l: Term; readonly r: Term }
  | { readonly t: 'impI'; readonly f: Formula; readonly body: Term }
  | { readonly t: 'impE'; readonly f: Formula; readonly fn: Term; readonly arg: Term }
  | { readonly t: 'notI'; readonly f: Formula; readonly body: Term }
  | { readonly t: 'notE'; readonly neg: Term; readonly pos: Term }
  | { readonly t: 'botE'; readonly f: Formula; readonly p: Term }
  | { readonly t: 'raa'; readonly f: Formula; readonly body: Term };

class OutOfBudget extends Error {}

/** F から除去規則をたどって到達できる式 (F 自身、連言の成分、含意の後件、否定なら ⊥) */
function reaches(f: Formula, goal: Formula): boolean {
  if (equals(f, goal)) return true;
  switch (f.k) {
    case 'and':
      return reaches(f.a, goal) || reaches(f.b, goal);
    case 'imp':
      return reaches(f.b, goal);
    case 'not':
      return goal.k === 'bot';
    default:
      return false;
  }
}

function hasBotTarget(f: Formula): boolean {
  return f.k === 'bot' || reaches(f, Bot);
}

export interface NaturalOptions {
  readonly classical: boolean;
  readonly maxDepth?: number;
  readonly budget?: number;
}

type Entry = { readonly f: Formula; readonly t: Term };
type Ctx = readonly Entry[];

/**
 * 文脈を「前向きに」飽和させる: ∧E、前件がそろった →E、¬E を、新しい式が出なくなるまで適用する。
 * 出てくる式はすべて文脈の部分式なので、必ず有限回で止まる。
 */
function saturate(entries: Entry[]): Entry[] {
  const out = [...entries];
  const byKey = new Map(out.map((e) => [key(e.f), e] as const));
  let changed = true;
  const add = (f: Formula, t: Term) => {
    const k = key(f);
    if (byKey.has(k)) return;
    const e = { f, t };
    byKey.set(k, e);
    out.push(e);
    changed = true;
  };
  while (changed) {
    changed = false;
    for (const e of [...out]) {
      const f = e.f;
      if (f.k === 'and') {
        add(f.a, { t: 'andE', f: f.a, p: e.t });
        add(f.b, { t: 'andE', f: f.b, p: e.t });
      } else if (f.k === 'imp') {
        const arg = byKey.get(key(f.a));
        if (arg) add(f.b, { t: 'impE', f: f.b, fn: e.t, arg: arg.t });
      } else if (f.k === 'not') {
        const pos = byKey.get(key(f.a));
        if (pos) add(Bot, { t: 'notE', neg: e.t, pos: pos.t });
      }
    }
  }
  return out;
}

function extend(ctx: Ctx, f: Formula): Ctx {
  return saturate([...ctx, { f, t: { t: 'hyp', f } }]);
}

export function naturalSearch(premises: readonly Formula[], goal: Formula, opts: NaturalOptions): Term | null {
  const maxDepth = opts.maxDepth ?? 9;
  let calls = 0;
  const budget = opts.budget ?? 40_000;
  const failed = new Map<string, number>(); // (文脈, 目標) → 失敗が確定した最大の深さ

  const prove = (ctx: Ctx, g: Formula, d: number, raaLeft: number): Term | null => {
    if (d < 0) return null;
    if (++calls > budget) throw new OutOfBudget();
    const hit = ctx.find((h) => equals(h.f, g));
    if (hit) return hit.t;
    const bot = ctx.find((h) => h.f.k === 'bot');
    if (bot) return { t: 'botE', f: g, p: bot.t };
    const mk = ctx.map((e) => key(e.f)).sort().join(',') + '⊢' + key(g) + '#' + raaLeft;
    const fd = failed.get(mk);
    if (fd !== undefined && fd >= d) return null;
    const res = proveInner(ctx, g, d, raaLeft);
    if (!res) failed.set(mk, Math.max(fd ?? -1, d));
    return res;
  };

  /** 文脈の式 h (証明 t) から除去規則で g を取り出す */
  const extract = (ctx: Ctx, t: Term, h: Formula, g: Formula, d: number, raaLeft: number): Term | null => {
    if (equals(h, g)) return t;
    if (!reaches(h, g)) return null;
    switch (h.k) {
      case 'and':
        return extract(ctx, { t: 'andE', f: h.a, p: t }, h.a, g, d, raaLeft) ?? extract(ctx, { t: 'andE', f: h.b, p: t }, h.b, g, d, raaLeft);
      case 'imp': {
        const arg = prove(ctx, h.a, d - 1, raaLeft);
        return arg && extract(ctx, { t: 'impE', f: h.b, fn: t, arg }, h.b, g, d, raaLeft);
      }
      case 'not': {
        const pos = prove(ctx, h.a, d - 1, raaLeft);
        return pos && { t: 'notE', neg: t, pos };
      }
      default:
        return null;
    }
  };

  const proveInner = (ctx: Ctx, g: Formula, d: number, raaLeft: number): Term | null => {
    // 1. 目標の形から導入規則を使う (→I と ¬I は可逆なので最優先)
    if (g.k === 'imp') {
      const body = prove(extend(ctx, g.a), g.b, d - 1, raaLeft);
      return body && { t: 'impI', f: g, body };
    }
    if (g.k === 'not') {
      const body = prove(extend(ctx, g.a), Bot, d - 1, raaLeft);
      return body && { t: 'notI', f: g, body };
    }

    // 2. 文脈から除去規則で取り出す
    for (const h of ctx) {
      const r = extract(ctx, h.t, h.f, g, d, raaLeft);
      if (r) return r;
    }

    // 3. 選言導入 (片方がすぐ手に入る場合)
    if (g.k === 'or') {
      for (const side of [g.a, g.b]) {
        const h = ctx.find((e) => equals(e.f, side));
        if (h) return { t: 'orI', f: g, p: h.t };
      }
    }

    // 4. 連言導入
    if (g.k === 'and') {
      const l = prove(ctx, g.a, d - 1, raaLeft);
      const r = l && prove(ctx, g.b, d - 1, raaLeft);
      if (l && r) return { t: 'andI', f: g, l, r };
    }

    // 5. 場合分け (∨E)
    for (const h of ctx) {
      if (h.f.k !== 'or') continue;
      const rest = ctx.filter((x) => x !== h);
      const l = prove(extend(rest, h.f.a), g, d - 1, raaLeft);
      if (!l) continue;
      const r = prove(extend(rest, h.f.b), g, d - 1, raaLeft);
      if (r) return { t: 'orE', f: g, p: h.t, disj: h.f, l, r };
    }

    // 6. 選言導入
    if (g.k === 'or') {
      for (const side of [g.a, g.b]) {
        const p = prove(ctx, side, d - 1, raaLeft);
        if (p) return { t: 'orI', f: g, p };
      }
    }

    // 7. 矛盾を導いて爆発させる
    if (g.k !== 'bot' && ctx.some((h) => hasBotTarget(h.f))) {
      const p = prove(ctx, Bot, d - 1, raaLeft);
      if (p) return { t: 'botE', f: g, p };
    }

    // 8. 背理法 (NK のみ)
    if (opts.classical && g.k !== 'bot' && raaLeft > 0 && !ctx.some((h) => equals(h.f, Not(g)))) {
      const body = prove(extend(ctx, Not(g)), Bot, d - 1, raaLeft - 1);
      if (body) return { t: 'raa', f: g, body };
    }
    return null;
  };

  try {
    const ctx = saturate(premises.map((f) => ({ f, t: { t: 'hyp', f } })));
    for (let d = 1; d <= maxDepth; d++) {
      const r = prove(ctx, goal, d, opts.classical ? 2 : 0);
      if (r) return r;
    }
  } catch (e) {
    if (e instanceof OutOfBudget) return null;
    throw e;
  }
  return null;
}
