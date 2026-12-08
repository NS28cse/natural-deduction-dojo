import { describe, expect, it } from 'vitest';
import { type Formula, Atom, Bin, Bot, Not, equals, parse, show, tryParse } from '../src/logic/formula';
import { type Sequent, checkProof } from '../src/logic/checker';
import { type Proof, type ProofItem, type ProofLine, type RuleId, type Ref, proofToText } from '../src/logic/proof';
import { prove, provableNJ, provableNK } from '../src/logic/prover';
import { classicalCheck, findKripkeCountermodel, isKripkeCountermodel } from '../src/logic/semantics';
import { analyze } from '../src/logic/analysis';
import { Rng } from '../src/logic/rng';

const seq = (premises: string[], conclusion: string): Sequent => ({ premises: premises.map(parse), conclusion: parse(conclusion) });
const L = (formula: string, rule: RuleId, ...refs: Ref[]): ProofItem => ({ type: 'line', line: { formula: parse(formula), rule, refs } as ProofLine });
const Box = (...items: ProofItem[]): ProofItem => ({ type: 'box', items });

/** 検査用のランダムな式 (アプリの問題生成器とは独立) */
function randomFormula(rng: Rng, atoms: string[], d: number): Formula {
  if (d === 0 || rng.chance(0.25)) return rng.chance(0.05) ? Bot : Atom(rng.pick(atoms));
  const c = rng.pick(['and', 'or', 'imp', 'imp', 'not'] as const);
  if (c === 'not') return Not(randomFormula(rng, atoms, d - 1));
  return Bin(c, randomFormula(rng, atoms, d - 1), randomFormula(rng, atoms, d - 1));
}

describe('論理式の構文解析と表示', () => {
  it('いろいろな記法を受け付ける', () => {
    expect(show(parse('p -> q -> r'))).toBe('p ⇒ q ⇒ r');
    expect(show(parse('(p -> q) -> r'))).toBe('(p ⇒ q) ⇒ r');
    expect(show(parse('P ⇒ Q → R'))).toBe('P ⇒ Q ⇒ R');
    expect(show(parse('~p & q | r'))).toBe('(¬p ∧ q) ∨ r');
    expect(show(parse('p /\\ q \\/ ¬r => _|_'))).toBe('(p ∧ q) ∨ ¬r ⇒ ⊥');
    expect(show(parse('!(p & q)'))).toBe('¬(p ∧ q)');
    expect(equals(parse('p ∧ q ∧ r'), parse('(p ∧ q) ∧ r'))).toBe(true);
  });

  it('不正な入力はエラーになる', () => {
    for (const bad of ['', 'p ->', '(p', 'p q', 'p <-> q', 'p ∧ ∧ q', '#']) {
      expect(tryParse(bad).ok).toBe(false);
    }
  });

  it('表示した式を読み直すと元に戻る (ランダム検査)', () => {
    const rng = new Rng('roundtrip');
    for (let i = 0; i < 2000; i++) {
      const f = randomFormula(rng, ['p', 'q', 'r'], 5);
      expect(equals(parse(show(f)), f)).toBe(true);
    }
  });
});

describe('検査カーネル', () => {
  const s1 = seq(['p → q', 'q → r'], 'p → r');
  const good: Proof = [L('p → q', 'premise'), L('q → r', 'premise'), Box(L('p', 'assume'), L('q', 'impE', 1, 3), L('r', 'impE', 2, 4)), L('p → r', 'impI', [3, 5])];

  it('正しい証明を受理する', () => {
    const r = checkProof(good, s1, 'NJ');
    expect(r.lines.every((l) => l.ok)).toBe(true);
    expect(r.complete).toBe(true);
  });

  it('閉じた箱の中の行は参照できない', () => {
    const bad: Proof = [...good, L('q', 'reit', 4)];
    const r = checkProof(bad, s1, 'NJ');
    expect(r.lines[6].ok).toBe(false);
    expect(r.valid).toBe(false);
  });

  it('規則に合わない行を拒否する', () => {
    const cases: Proof[] = [
      [L('p → q', 'premise'), L('q', 'impE', 1, 1)], // 前件がない
      [L('p', 'premise')], // 前提にない式
      [L('p → q', 'premise'), L('p', 'assume')], // 箱の外の仮定
      [L('p → q', 'premise'), Box(L('p', 'assume'), L('q', 'impE', 1, 2)), L('q → p', 'impI', [2, 3])], // 前件・後件が逆
      [L('p → q', 'premise'), L('q', 'impE', 1, 3), L('p', 'premise')], // 後の行を参照
      [Box(L('p', 'assume')), L('p → p', 'impI', [1, 2])], // 箱の範囲が違う
    ];
    for (const c of cases) expect(checkProof(c, s1, 'NJ').valid, proofToText(c)).toBe(false);
  });

  it('NJ では古典的な規則を使えない', () => {
    const s = seq([], 'p ∨ ¬p');
    const p: Proof = [L('p ∨ ¬p', 'lem')];
    expect(checkProof(p, s, 'NK').complete).toBe(true);
    expect(checkProof(p, s, 'NJ').valid).toBe(false);
  });

  it('箱の中で結論を導いても完成ではない', () => {
    const s = seq(['p'], 'p');
    const p: Proof = [L('p', 'premise')];
    expect(checkProof(p, s, 'NJ').complete).toBe(true);
    const s2 = seq([], 'q → q');
    const p2: Proof = [Box(L('q', 'assume'))];
    expect(checkProof(p2, s2, 'NJ').complete).toBe(false);
  });

  it('∨E は箱の順序によらず、両方の箱が結論で終わることを要求する', () => {
    const s = seq(['p ∨ q'], 'q ∨ p');
    const p: Proof = [
      L('p ∨ q', 'premise'),
      Box(L('q', 'assume'), L('q ∨ p', 'orI', 2)),
      Box(L('p', 'assume'), L('q ∨ p', 'orI', 4)),
      L('q ∨ p', 'orE', 1, [2, 3], [4, 5]),
    ];
    expect(checkProof(p, s, 'NJ').complete).toBe(true);
  });
});

describe('決定手続き (G4ip) と意味論の一致', () => {
  it('よく知られた直観主義で証明できない式', () => {
    for (const f of ['p ∨ ¬p', '¬¬p → p', '((p → q) → p) → p', '(p → q) ∨ (q → p)', '¬(p ∧ q) → ¬p ∨ ¬q']) {
      const s = seq([], f);
      expect(provableNJ(s), f).toBe(false);
      expect(provableNK(s), f).toBe(true);
      const m = findKripkeCountermodel(s);
      expect(m, f).not.toBeNull();
      expect(isKripkeCountermodel(s, m!)).toBe(true);
    }
  });

  it('よく知られた直観主義で証明できる式', () => {
    for (const f of ['p → ¬¬p', '¬¬¬p → ¬p', '¬(p ∨ q) → ¬p ∧ ¬q', '¬¬(p ∨ ¬p)', '(p → q) → ¬q → ¬p', '((p ∨ q) → r) → (p → r) ∧ (q → r)']) {
      expect(provableNJ(seq([], f)), f).toBe(true);
    }
  });

  it('ランダムなシーケントで、G4ip+Glivenko と真理値表の判定が一致し、生成した証明はカーネルを通る', () => {
    const rng = new Rng('cross-check');
    let provableCount = 0;
    for (let i = 0; i < 1500; i++) {
      const atoms = ['p', 'q', 'r'].slice(0, rng.int(1, 3));
      const premises = Array.from({ length: rng.int(0, 3) }, () => randomFormula(rng, atoms, 3));
      const s: Sequent = { premises, conclusion: randomFormula(rng, atoms, 3) };
      const tt = classicalCheck(s);
      const nj = prove(s, 'NJ');
      const nk = prove(s, 'NK');
      expect(nk.provable, `${premises.map(show)} ⊢ ${show(s.conclusion)}`).toBe(tt.valid);
      if (nj.provable) {
        expect(nk.provable).toBe(true);
        expect(checkProof(nj.proof!, s, 'NJ').complete, proofToText(nj.proof!)).toBe(true);
      }
      if (nk.provable) {
        provableCount++;
        expect(checkProof(nk.proof!, s, 'NK').complete, proofToText(nk.proof!)).toBe(true);
      }
    }
    expect(provableCount).toBeGreaterThan(100);
  });

  it('NJ で証明できない古典的恒真式には、見つかればクリプキ反例があり、それは正しい', () => {
    const rng = new Rng('kripke');
    let found = 0;
    for (let i = 0; i < 3000 && found < 30; i++) {
      const s: Sequent = { premises: [], conclusion: randomFormula(rng, ['p', 'q'], 4) };
      if (!classicalCheck(s).valid || provableNJ(s)) continue;
      const m = findKripkeCountermodel(s);
      if (m) {
        expect(isKripkeCountermodel(s, m)).toBe(true);
        found++;
      }
    }
    expect(found).toBeGreaterThan(5);
  });

  it('analyze は証明可能なら検査済みの証明を、不可能なら反例を返す', () => {
    const a = analyze(seq(['p → q', '¬q'], '¬p'), 'NJ');
    expect(a.provable).toBe(true);
    expect(a.proof).toBeDefined();
    const b = analyze(seq(['p → q', 'q'], 'p'), 'NK');
    expect(b.provable).toBe(false);
    expect(b.countermodel).toEqual({ p: false, q: true });
    const c = analyze(seq([], 'p ∨ ¬p'), 'NJ');
    expect(c.provable).toBe(false);
    expect(c.provableNK).toBe(true);
    expect(c.kripke).toBeDefined();
  });
});
