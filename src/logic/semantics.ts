/**
 * 意味論による判定。
 *
 * - 古典論理: 真理値表の全数検査 (原子が n 個なら 2^n 通り)。有限なので必ず停止し、決定的。
 * - 直観主義論理: 有限クリプキモデルの評価と、小さな反例モデルの全数探索。
 */
import { type Formula, atomsOf } from './formula';
import type { Sequent } from './checker';

export type Valuation = Readonly<Record<string, boolean>>;

export function evaluate(f: Formula, v: Valuation): boolean {
  switch (f.k) {
    case 'atom':
      return v[f.name] === true;
    case 'bot':
      return false;
    case 'not':
      return !evaluate(f.a, v);
    case 'and':
      return evaluate(f.a, v) && evaluate(f.b, v);
    case 'or':
      return evaluate(f.a, v) || evaluate(f.b, v);
    case 'imp':
      return !evaluate(f.a, v) || evaluate(f.b, v);
  }
}

export function sequentAtoms(s: Sequent): string[] {
  const acc = new Set<string>();
  for (const p of s.premises) atomsOf(p, acc);
  atomsOf(s.conclusion, acc);
  return [...acc].sort();
}

export function* allValuations(atoms: readonly string[]): Generator<Valuation> {
  const n = atoms.length;
  for (let mask = 0; mask < 1 << n; mask++) {
    const v: Record<string, boolean> = {};
    // 先頭の原子が最上位ビット (真理値表の慣習どおり T が先に来るよう反転)
    atoms.forEach((a, i) => (v[a] = ((mask >> (n - 1 - i)) & 1) === 0));
    yield v;
  }
}

/** 前提がすべて真で結論が偽になる付値か (= 古典論理での反例)。 */
export function isCountermodel(s: Sequent, v: Valuation): boolean {
  return s.premises.every((p) => evaluate(p, v)) && !evaluate(s.conclusion, v);
}

export interface TruthTableVerdict {
  readonly valid: boolean;
  readonly rows: number;
  readonly countermodel?: Valuation;
}

/** 真理値表による古典的な妥当性の判定 (完全かつ停止する決定手続き)。 */
export function classicalCheck(s: Sequent): TruthTableVerdict {
  const atoms = sequentAtoms(s);
  let rows = 0;
  for (const v of allValuations(atoms)) {
    rows++;
    if (isCountermodel(s, v)) return { valid: false, rows, countermodel: v };
  }
  return { valid: true, rows };
}

/** 前提が同時に真になりうるか (前提が矛盾していないか)。 */
export function satisfiable(fs: readonly Formula[]): boolean {
  const acc = new Set<string>();
  fs.forEach((f) => atomsOf(f, acc));
  for (const v of allValuations([...acc].sort())) if (fs.every((f) => evaluate(f, v))) return true;
  return false;
}

// ---------------------------------------------------------------------------
// クリプキモデル (直観主義論理)
// ---------------------------------------------------------------------------

/**
 * 根付き木の形をした有限クリプキモデル。
 * 世界 0 が根。parent[i] (< i) が世界 i の親。順序は木の祖先関係 (反射的)。
 * truth[i] は世界 i で真な原子の集合で、上に向かって単調 (親で真なら子でも真)。
 */
export interface KripkeModel {
  readonly parent: readonly number[];
  readonly truth: readonly (readonly string[])[];
}

function above(m: KripkeModel): number[][] {
  // above[w] = w 以上の世界 (w 自身を含む)
  const n = m.parent.length;
  const res: number[][] = Array.from({ length: n }, (_, w) => [w]);
  for (let w = 1; w < n; w++) {
    let p = m.parent[w];
    while (p >= 0) {
      res[p].push(w);
      p = p === 0 ? -1 : m.parent[p];
    }
  }
  return res;
}

export function isWellFormedModel(m: KripkeModel): boolean {
  const n = m.parent.length;
  if (n === 0 || m.truth.length !== n || m.parent[0] !== -1) return false;
  for (let w = 1; w < n; w++) if (!(m.parent[w] >= 0 && m.parent[w] < w)) return false;
  for (let w = 1; w < n; w++) {
    const child = new Set(m.truth[w]);
    if (!m.truth[m.parent[w]].every((a) => child.has(a))) return false; // 単調性
  }
  return true;
}

/** 世界 w で f が強制されるか。 */
export function forces(m: KripkeModel, w: number, f: Formula, up: number[][] = above(m)): boolean {
  switch (f.k) {
    case 'atom':
      return m.truth[w].includes(f.name);
    case 'bot':
      return false;
    case 'and':
      return forces(m, w, f.a, up) && forces(m, w, f.b, up);
    case 'or':
      return forces(m, w, f.a, up) || forces(m, w, f.b, up);
    case 'imp':
      return up[w].every((v) => !forces(m, v, f.a, up) || forces(m, v, f.b, up));
    case 'not':
      return up[w].every((v) => !forces(m, v, f.a, up));
  }
}

export function isKripkeCountermodel(s: Sequent, m: KripkeModel): boolean {
  if (!isWellFormedModel(m)) return false;
  const up = above(m);
  return s.premises.every((p) => forces(m, 0, p, up)) && !forces(m, 0, s.conclusion, up);
}

/** 世界数 n の根付き木 (親配列) をすべて列挙する。 */
function* trees(n: number): Generator<number[]> {
  const parent = new Array<number>(n).fill(-1);
  function* go(i: number): Generator<number[]> {
    if (i === n) {
      yield [...parent];
      return;
    }
    for (let p = 0; p < i; p++) {
      parent[i] = p;
      yield* go(i + 1);
    }
  }
  yield* go(1);
}

/** 木の上閉集合 (親で真なら子孫でも真) をすべて列挙する。 */
function upSets(parent: readonly number[]): number[][] {
  const n = parent.length;
  const res: number[][] = [];
  for (let mask = 0; mask < 1 << n; mask++) {
    let ok = true;
    for (let w = 1; w < n && ok; w++) if (mask & (1 << parent[w]) && !(mask & (1 << w))) ok = false;
    if (ok) res.push([...Array(n).keys()].filter((w) => mask & (1 << w)));
  }
  return res;
}

/**
 * 小さなクリプキ反例モデルを全数探索する (世界数 maxWorlds まで)。
 * 見つからなくても証明可能とは限らない (証明不能性の判定は G4ip が担う)。
 */
export function findKripkeCountermodel(s: Sequent, maxWorlds = 4, budget = 2_000_000): KripkeModel | null {
  const atoms = sequentAtoms(s);
  let work = 0;
  for (let n = 1; n <= maxWorlds; n++) {
    for (const parent of trees(n)) {
      const sets = upSets(parent);
      const choice = new Array<number>(atoms.length).fill(0);
      for (;;) {
        if (++work > budget) return null;
        const truth: string[][] = Array.from({ length: n }, () => []);
        atoms.forEach((a, i) => sets[choice[i]].forEach((w) => truth[w].push(a)));
        const m: KripkeModel = { parent, truth };
        if (isKripkeCountermodel(s, m)) return m;
        // 次の組み合わせへ
        let i = 0;
        while (i < atoms.length && ++choice[i] === sets.length) choice[i++] = 0;
        if (i === atoms.length) break;
      }
    }
  }
  return null;
}
