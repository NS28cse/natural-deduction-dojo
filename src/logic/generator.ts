/**
 * 問題生成器。
 *
 * 問題の表 (固定の問題集) は一切持たない。毎回、シード付き乱数で
 *   ① 原子パーツ (p, q, r, s ...) を選び
 *   ② それらと結合子パーツ (¬ ∧ ∨ →) を組み合わせて小さな「部品式」を作り
 *   ③ 部品式をさらに結合子で組み立てて前提と結論を作る
 * という手順で候補のシーケントを作り、決定手続き (analysis.ts) で成否を確定してから、
 * 品質の条件 (前提の無矛盾性・前提の必要性・難易度など) を満たすものだけを採用する。
 */
import { type BinaryKind, type Formula, Atom, Bin, Not, atomsOf, depth, equals, key, show, size } from './formula';
import { type Certificate, analyze } from './analysis';
import { satisfiable } from './semantics';
import { SearchBudgetExceeded, provableNJ } from './prover';
import { classicalCheck } from './semantics';
import { countLines, type Logic } from './proof';
import { Rng } from './rng';
import type { Sequent } from './checker';

export type Level = 1 | 2 | 3;
export type Mode = 'prove' | 'judge';

export interface GenOptions {
  readonly seed: string;
  readonly logic: Logic;
  readonly level: Level;
  readonly mode: Mode;
}

export interface Problem {
  readonly options: GenOptions;
  readonly sequent: Sequent;
  readonly certificate: Certificate;
  /** 組み立てに使った部品 */
  readonly parts: { readonly atoms: string[]; readonly pieces: string[]; readonly connectives: string[] };
  /** 判定問題で、正しい推論を書き換えて作った場合の書き換え方 */
  readonly trap?: { readonly mutation: Mutation; readonly original: Sequent };
  /** 生成の経過 (何回目の候補で採用したか、何をなぜ棄却したか) */
  readonly stats: { readonly attempts: number; readonly rejected: Readonly<Record<string, number>> };
}

interface LevelConfig {
  readonly atoms: readonly [number, number];
  readonly premises: readonly [number, number];
  /** 部品式を組み立てる深さ */
  readonly buildDepth: readonly [number, number];
  readonly maxFormulaSize: number;
  /** 模範解答の行数の範囲 (難易度の目安) */
  readonly proofLines: readonly [number, number];
  readonly connectives: readonly (readonly [BinaryKind | 'not', number])[];
}

export const LEVELS: Record<Level, LevelConfig & { name: string }> = {
  1: {
    name: '入門',
    atoms: [2, 3],
    premises: [1, 2],
    buildDepth: [1, 1],
    maxFormulaSize: 7,
    proofLines: [4, 9],
    connectives: [['imp', 4], ['and', 3], ['or', 2], ['not', 2]],
  },
  2: {
    name: '標準',
    atoms: [3, 3],
    premises: [1, 3],
    buildDepth: [1, 2],
    maxFormulaSize: 9,
    proofLines: [8, 16],
    connectives: [['imp', 4], ['and', 2], ['or', 3], ['not', 3]],
  },
  3: {
    name: '難問',
    atoms: [3, 4],
    premises: [0, 3],
    buildDepth: [1, 2],
    maxFormulaSize: 11,
    proofLines: [14, 32],
    connectives: [['imp', 4], ['and', 2], ['or', 3], ['not', 3]],
  },
};

const ATOM_NAMES = ['P', 'Q', 'R', 'S'];
const MAX_ATTEMPTS = 8000;
const SEARCH_BUDGET = 20_000;

function buildPieces(rng: Rng, cfg: LevelConfig, atoms: Formula[]): Formula[] {
  // 部品式: 原子・否定された原子・原子同士の二項結合
  const pieces: Formula[] = [];
  const count = atoms.length + rng.int(1, 2);
  while (pieces.length < count) {
    const kind = rng.weighted<'atom' | 'neg' | 'bin'>([
      ['atom', 4],
      ['neg', 1],
      ['bin', 2],
    ]);
    let f: Formula;
    if (kind === 'atom') f = rng.pick(atoms);
    else if (kind === 'neg') f = Not(rng.pick(atoms));
    else {
      const [x, y] = rng.shuffle(atoms);
      f = Bin(rng.weighted(cfg.connectives.filter(([c]) => c !== 'not')) as BinaryKind, x, y);
    }
    if (!pieces.some((p) => equals(p, f))) pieces.push(f);
  }
  return pieces;
}

/**
 * 部品式を結合子パーツでつないで式を組み立てる。
 * 組み立てるたびにその節点が「意味のある形」か (isGoodNode) を確かめ、だめなら組み直す。
 */
function assemble(rng: Rng, cfg: LevelConfig, pieces: readonly Formula[], d: number, allowValidTop = false): Formula {
  if (d <= 0 || rng.chance(0.15)) return rng.pick(pieces);
  for (let i = 0; i < 6; i++) {
    const c = rng.weighted(cfg.connectives);
    const f = c === 'not' ? Not(assemble(rng, cfg, pieces, d - 1)) : Bin(c, assemble(rng, cfg, pieces, d - 1), assemble(rng, cfg, pieces, d - 1));
    if (size(f) <= cfg.maxFormulaSize && isGoodNode(f, allowValidTop)) return f;
  }
  return rng.pick(pieces);
}

/** 節点が無意味でないか: ¬¬A、A ∘ A、恒真・矛盾、子と同値 (p ∨ (p ∧ q) など) を除く */
function isGoodNode(f: Formula, allowValid = false): boolean {
  if (f.k === 'atom' || f.k === 'bot') return true;
  if (!allowValid && isTautology(f)) return false;
  if (!satisfiable([f])) return false;
  if (f.k === 'not') return f.a.k !== 'not';
  return !equals(f.a, f.b) && !equivalent(f, f.a) && !equivalent(f, f.b);
}

function isTautology(f: Formula): boolean {
  return classicalCheck({ premises: [], conclusion: f }).valid;
}

function collectConnectives(f: Formula, acc: Set<string>): Set<string> {
  switch (f.k) {
    case 'atom':
    case 'bot':
      return acc;
    case 'not':
      acc.add('¬');
      return collectConnectives(f.a, acc);
    default:
      acc.add({ and: '∧', or: '∨', imp: '⇒' }[f.k]);
      collectConnectives(f.a, acc);
      return collectConnectives(f.b, acc);
  }
}

type Target = 'provable' | 'unprovable';

/** p ∧ p や (A → A) のように、同じ部分式を結合しただけの無意味な節点を含むか */
function hasDegenerateNode(f: Formula): boolean {
  switch (f.k) {
    case 'atom':
    case 'bot':
      return false;
    case 'not':
      return f.a.k === 'not' || hasDegenerateNode(f.a);
    default:
      return equals(f.a, f.b) || hasDegenerateNode(f.a) || hasDegenerateNode(f.b);
  }
}

function equivalent(x: Formula, y: Formula): boolean {
  return classicalCheck({ premises: [x], conclusion: y }).valid && classicalCheck({ premises: [y], conclusion: x }).valid;
}

/** 恒真または充足不能な (= 実質的に ⊤ か ⊥ の) 真部分式を含むか。例: q ∧ ¬q, r → r ∧ r */
function hasTrivialSubformula(f: Formula, top = true): boolean {
  if (f.k === 'atom' || f.k === 'bot') return false;
  if (!top && (isTautology(f) || !satisfiable([f]))) return true;
  // (p ∨ s) ∨ p や p → (p → s) のように、子のどちらかと同値な二項結合は冗長
  if (f.k !== 'not' && (equivalent(f, f.a) || equivalent(f, f.b))) return true;
  if (f.k === 'not') return hasTrivialSubformula(f.a, false);
  return hasTrivialSubformula(f.a, false) || hasTrivialSubformula(f.b, false);
}

/** 「罠」のパーツ: 正しい推論の一部を書き換えて、よくある誤りの形にする */
export type Mutation = 'converse' | 'swapAndOr' | 'toggleNot' | 'replaceAtom';

export const MUTATION_NAMES: Record<Mutation, string> = {
  converse: '含意の前件と後件を入れ替えた (逆)',
  swapAndOr: '∧ と ∨ を入れ替えた',
  toggleNot: '否定を付け外しした',
  replaceAtom: '原子を別の原子に置き換えた',
};

/** 式の部分式の位置 (根からの道) をすべて列挙する */
function positions(f: Formula, path: number[] = [], acc: number[][] = []): number[][] {
  acc.push(path);
  if (f.k === 'not') positions(f.a, [...path, 0], acc);
  else if (f.k === 'and' || f.k === 'or' || f.k === 'imp') {
    positions(f.a, [...path, 0], acc);
    positions(f.b, [...path, 1], acc);
  }
  return acc;
}

function at(f: Formula, path: readonly number[]): Formula {
  return path.reduce<Formula>((g, i) => (g.k === 'not' ? g.a : i === 0 ? (g as { a: Formula }).a : (g as { b: Formula }).b), f);
}

function replaceAt(f: Formula, path: readonly number[], g: Formula): Formula {
  if (path.length === 0) return g;
  const [i, ...rest] = path;
  if (f.k === 'not') return Not(replaceAt(f.a, rest, g));
  if (f.k === 'and' || f.k === 'or' || f.k === 'imp') {
    return i === 0 ? Bin(f.k, replaceAt(f.a, rest, g), f.b) : Bin(f.k, f.a, replaceAt(f.b, rest, g));
  }
  return f;
}

function mutate(rng: Rng, f: Formula, m: Mutation, atoms: readonly Formula[]): Formula | null {
  const ps = positions(f);
  const cands = ps.filter((p) => {
    const g = at(f, p);
    switch (m) {
      case 'converse':
        return g.k === 'imp';
      case 'swapAndOr':
        return g.k === 'and' || g.k === 'or';
      case 'toggleNot':
        return true;
      case 'replaceAtom':
        return g.k === 'atom';
    }
  });
  if (cands.length === 0) return null;
  const p = rng.pick(cands);
  const g = at(f, p);
  switch (m) {
    case 'converse':
      return g.k === 'imp' ? replaceAt(f, p, Bin('imp', g.b, g.a)) : null;
    case 'swapAndOr':
      return g.k === 'and' || g.k === 'or' ? replaceAt(f, p, Bin(g.k === 'and' ? 'or' : 'and', g.a, g.b)) : null;
    case 'toggleNot':
      return replaceAt(f, p, g.k === 'not' ? g.a : Not(g));
    case 'replaceAtom': {
      const others = atoms.filter((a) => !equals(a, g));
      return others.length ? replaceAt(f, p, rng.pick(others)) : null;
    }
  }
}

/**
 * シードと設定から問題を 1 つ生成する。同じ入力からは必ず同じ問題ができる。
 */
export function generate(opts: GenOptions): Problem {
  const cfg = LEVELS[opts.level];
  const rng = new Rng(`${opts.seed}|${opts.logic}|${opts.level}|${opts.mode}`);
  const rejected: Record<string, number> = {};
  const reject = (why: string) => {
    rejected[why] = (rejected[why] ?? 0) + 1;
  };

  // 判定モードでは半々で「証明できる問題」と「証明できない問題」を出す
  const target: Target = opts.mode === 'prove' || rng.chance(0.5) ? 'provable' : 'unprovable';
  // NK の証明問題では、ときどき背理法が本質的に必要な問題を狙う
  const wantClassical = opts.logic === 'NK' && target === 'provable' && opts.level >= 2 && rng.chance(0.4);
  // NJ の判定問題では、ときどき「古典的には正しいが NJ では証明できない」問題を狙う
  const wantNJOnlyFail = opts.logic === 'NJ' && target === 'unprovable' && rng.chance(0.3);

  for (let attempt = 1; attempt <= MAX_ATTEMPTS; attempt++) {
    // 条件が厳しすぎて見つからないときは、途中から緩める (決定性は保たれる)
    const relaxed = attempt > MAX_ATTEMPTS / 2;

    const nAtoms = rng.int(cfg.atoms[0], cfg.atoms[1]);
    const atoms = rng.shuffle(ATOM_NAMES).slice(0, nAtoms).sort().map(Atom);
    const pieces = buildPieces(rng, cfg, atoms);
    const nPrem = rng.int(cfg.premises[0], cfg.premises[1]);
    let premises: Formula[] = [];
    for (let i = 0; i < nPrem; i++) premises.push(assemble(rng, cfg, pieces, rng.int(cfg.buildDepth[0], cfg.buildDepth[1])));
    // 結論は、前提に現れる原子だけでできた部品から組み立てる
    const premAtomSet = new Set<string>();
    premises.forEach((p) => atomsOf(p, premAtomSet));
    const conclPieces = nPrem === 0 ? pieces : pieces.filter((pc) => [...atomsOf(pc)].every((a) => premAtomSet.has(a)));
    let conclusion = assemble(
      rng,
      cfg,
      conclPieces.length ? conclPieces : pieces,
      rng.int(cfg.buildDepth[0], cfg.buildDepth[1]) + (nPrem === 0 ? 1 : 0),
      nPrem === 0,
    );

    // 判定問題の「証明できない」側は、まず正しい推論を作り、その一部を罠のパーツで書き換えて作る
    let trap: Problem['trap'];
    if (target === 'unprovable' && !wantNJOnlyFail && !(relaxed && rng.chance(0.5))) {
      const original: Sequent = { premises, conclusion };
      if (!premises.every((p) => !hasDegenerateNode(p)) || hasDegenerateNode(conclusion)) {
        reject('無意味な部分式 (p ∧ p など) を含む');
        continue;
      }
      let base: Certificate;
      try {
        base = analyze(original, opts.logic, SEARCH_BUDGET);
      } catch (e) {
        if (!(e instanceof SearchBudgetExceeded)) throw e;
        reject('探索が大きすぎる');
        continue;
      }
      if (!base.provable || (nPrem > 0 && !premisesAllNeeded(original, opts.logic))) {
        reject('書き換えの元になる正しい推論になっていない');
        continue;
      }
      const mutation = rng.pick<Mutation>(['converse', 'converse', 'swapAndOr', 'toggleNot', 'replaceAtom']);
      const which = rng.int(0, nPrem); // nPrem なら結論を書き換える
      const src = which === nPrem ? conclusion : premises[which];
      const mutated = mutate(rng, src, mutation, atoms);
      if (!mutated || equals(mutated, src)) {
        reject('罠のパーツを適用できない');
        continue;
      }
      if (which === nPrem) conclusion = mutated;
      else premises = premises.map((p, i) => (i === which ? mutated : p));
      trap = { mutation, original };
    }
    const seq: Sequent = { premises, conclusion };

    // --- 形の上での条件 ---
    if ([...premises, conclusion].some((f) => size(f) > cfg.maxFormulaSize || depth(f) > 4)) {
      reject('式が大きすぎる');
      continue;
    }
    if ([...premises, conclusion].some(hasDegenerateNode)) {
      reject('無意味な部分式 (p ∧ p など) を含む');
      continue;
    }
    if ([...premises, conclusion].some((f) => hasTrivialSubformula(f))) {
      reject('恒真・矛盾な部分式 (q ∧ ¬q など) を含む');
      continue;
    }
    if (premises.some(isTautology)) {
      reject('前提が恒真式で役に立たない');
      continue;
    }
    if (new Set(premises.map(key)).size !== premises.length) {
      reject('前提が重複');
      continue;
    }
    if (premises.some((p) => equals(p, conclusion))) {
      reject('結論が前提そのもの');
      continue;
    }
    const premAtoms = new Set<string>();
    premises.forEach((p) => atomsOf(p, premAtoms));
    if (nPrem > 0 && ![...atomsOf(conclusion)].every((a) => premAtoms.has(a)) && !relaxed) {
      reject('結論に前提にない原子がある');
      continue;
    }
    if (atomsOf(conclusion).size + premAtoms.size < 2) {
      reject('原子が少なすぎる');
      continue;
    }
    if (!satisfiable(premises)) {
      reject('前提が矛盾している');
      continue;
    }

    // --- 決定手続きによる判定 ---
    let cert: Certificate;
    try {
      cert = analyze(seq, opts.logic, SEARCH_BUDGET);
    } catch (e) {
      if (e instanceof SearchBudgetExceeded) {
        reject('探索が大きすぎる');
        continue;
      }
      throw e;
    }

    if (target === 'provable') {
      if (!cert.provable) {
        reject('証明できない');
        continue;
      }
      if (wantClassical && !relaxed && !cert.needsClassical) {
        reject('NJ でも証明できる (古典的な問題を狙っている)');
        continue;
      }
      if (nPrem > 0 && classicalCheck({ premises: [], conclusion }).valid && !relaxed) {
        reject('結論が前提なしで成り立つ');
        continue;
      }
      if (!premisesAllNeeded(seq, opts.logic)) {
        reject('使わない前提がある');
        continue;
      }
      const lines = countLines(cert.proof!);
      const [lo, hi] = cfg.proofLines;
      if (lines < lo || lines > hi + (relaxed ? 8 : 0)) {
        reject('難易度が合わない');
        continue;
      }
    } else {
      if (cert.provable) {
        reject('証明できてしまう');
        continue;
      }
      if (wantNJOnlyFail && !relaxed && !(cert.provableNK && cert.kripke)) {
        reject('古典的にも成り立たない (NJ 固有の問題を狙っている)');
        continue;
      }
      if (cert.provableNK && !cert.kripke) {
        reject('小さな反例モデルが見つからない');
        continue;
      }
      if (!satisfiable([...premises, conclusion]) && !relaxed) {
        reject('結論が前提と明らかに矛盾');
        continue;
      }
    }

    const connectives = new Set<string>();
    [...premises, conclusion].forEach((f) => collectConnectives(f, connectives));
    return {
      options: opts,
      sequent: seq,
      certificate: cert,
      parts: {
        atoms: atoms.map(show),
        pieces: pieces.map(show),
        connectives: [...connectives],
      },
      trap,
      stats: { attempts: attempt, rejected },
    };
  }
  throw new Error('問題を生成できませんでした (別のシードを試してください)');
}

/** どの前提を取り除いても証明できなくなるか */
function premisesAllNeeded(seq: Sequent, logic: Logic): boolean {
  return seq.premises.every((_, i) => {
    const rest: Sequent = { premises: seq.premises.filter((__, j) => j !== i), conclusion: seq.conclusion };
    return logic === 'NK' ? !classicalCheck(rest).valid : !provableNJ(rest, SEARCH_BUDGET);
  });
}

/** 問題の識別子 (URL に載せる) */
export function problemId(o: GenOptions): string {
  return `${o.logic}-${o.level}-${o.mode}-${o.seed}`;
}

export function parseProblemId(id: string): GenOptions | null {
  const m = /^(NJ|NK)-([123])-(prove|judge)-([a-z0-9]{1,32})$/.exec(id);
  if (!m) return null;
  return { logic: m[1] as Logic, level: Number(m[2]) as Level, mode: m[3] as Mode, seed: m[4] };
}
