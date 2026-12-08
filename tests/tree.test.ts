import { describe, expect, it } from 'vitest';
import { type Formula, Atom, Bin, Bot, Not, parse, show } from '../src/logic/formula';
import { type Judgment, type TreeNode, HintBook, applyRule, checkTree, decide, openNode, sampleTree, countNodes } from '../src/logic/tree';
import { classicalCheck } from '../src/logic/semantics';
import { generate } from '../src/logic/generator';
import { Rng } from '../src/logic/rng';

const J = (ctx: string[], goal: string): Judgment => ({ ctx: ctx.map(parse), goal: parse(goal) });

function randomFormula(rng: Rng, atoms: string[], d: number): Formula {
  if (d === 0 || rng.chance(0.25)) return rng.chance(0.05) ? Bot : Atom(rng.pick(atoms));
  const c = rng.pick(['and', 'or', 'imp', 'imp', 'not'] as const);
  if (c === 'not') return Not(randomFormula(rng, atoms, d - 1));
  return Bin(c, randomFormula(rng, atoms, d - 1), randomFormula(rng, atoms, d - 1));
}

describe('証明木 (Γ ⊢ A の木)', () => {
  it('動画のクイズ ¬(P ∧ Q) ⊢ ¬P ∨ ¬Q を PbC で組み立てられる', () => {
    const goal = J(['¬(P ∧ Q)'], '¬P ∨ ¬Q');
    const C = parse('¬(¬P ∨ ¬Q)');
    const g1 = applyRule(goal, 'PbC', 'NK') as Judgment[]; // Γ, C ⊢ ⊥
    expect(g1).toHaveLength(1);
    const g2 = applyRule(g1[0], 'notE', 'NK', C.k === 'not' ? C.a : C) as Judgment[]; // Γ,C ⊢ ¬(¬P∨¬Q) / Γ,C ⊢ ¬P∨¬Q
    expect(applyRule(g2[0], 'Ax', 'NK')).toEqual([]);
    expect(typeof applyRule(goal, 'PbC', 'NJ')).toBe('string');
    const t = sampleTree(goal, 'NK')!;
    expect(checkTree(t, goal, 'NK').complete).toBe(true);
    expect(sampleTree(goal, 'NJ')).toBeNull();
  });

  it('カーネルは食い違った木を拒否する', () => {
    const goal = J(['P ⇒ Q', 'P'], 'Q');
    const good: TreeNode = {
      j: goal,
      rule: 'impE',
      arg: parse('P'),
      children: [{ j: goal.ctx.length ? J(['P ⇒ Q', 'P'], 'P ⇒ Q') : goal, rule: 'Ax', children: [] }, { j: J(['P ⇒ Q', 'P'], 'P'), rule: 'Ax', children: [] }],
    };
    expect(checkTree(good, goal, 'NJ').complete).toBe(true);
    const bad: TreeNode = { ...good, arg: parse('Q') };
    expect(checkTree(bad, goal, 'NJ').ok).toBe(false);
    const partial: TreeNode = { ...good, children: [good.children[0], openNode(J(['P ⇒ Q', 'P'], 'P'))] };
    const r = checkTree(partial, goal, 'NJ');
    expect(r.ok && !r.complete && r.open === 1).toBe(true);
  });

  it('ランダムな判断で、お手本の木はカーネルを通り、証明可能性は真理値表と一致する (NK)', () => {
    const rng = new Rng('tree-cross');
    let n = 0;
    for (let i = 0; i < 600; i++) {
      const atoms = ['P', 'Q', 'R'].slice(0, rng.int(1, 3));
      const j: Judgment = { ctx: Array.from({ length: rng.int(0, 2) }, () => randomFormula(rng, atoms, 3)), goal: randomFormula(rng, atoms, 3) };
      const valid = classicalCheck({ premises: j.ctx, conclusion: j.goal }).valid;
      expect(decide(j, 'NK'), `${j.ctx.map(show)} ⊢ ${show(j.goal)}`).toBe(valid);
      for (const logic of ['NJ', 'NK'] as const) {
        const t = sampleTree(j, logic);
        expect(t !== null).toBe(decide(j, logic));
        if (t) {
          expect(checkTree(t, j, logic).complete).toBe(true);
          n++;
        }
      }
    }
    expect(n).toBeGreaterThan(100);
  });

  it('生成した問題にはすべてお手本の木がある', () => {
    for (const logic of ['NJ', 'NK'] as const)
      for (const level of [1, 2, 3] as const)
        for (let i = 0; i < 5; i++) {
          const p = generate({ logic, level, mode: 'prove', seed: `tree${i}` });
          const j = { ctx: p.sequent.premises, goal: p.sequent.conclusion };
          const t = sampleTree(j, logic)!;
          expect(checkTree(t, j, logic).complete).toBe(true);
          expect(countNodes(t)).toBeGreaterThan(1);
        }
  });

  it('ヒントに従い続けると、必ず有限の手数で木が完成する', () => {
    const expand = (n: TreeNode, book: HintBook, logic: 'NJ' | 'NK', budget: { left: number }): TreeNode => {
      if (--budget.left < 0) throw new Error('ヒントがループしました');
      const h = book.for(n.j)!;
      const above = applyRule(n.j, h.rule!, logic, h.arg) as Judgment[];
      return { j: n.j, rule: h.rule, arg: h.arg, children: above.map((j) => expand(openNode(j), book, logic, budget)) };
    };
    for (const logic of ['NJ', 'NK'] as const)
      for (const level of [1, 2, 3] as const)
        for (let i = 0; i < 8; i++) {
          const p = generate({ logic, level, mode: 'prove', seed: `hint${i}` });
          const root = { ctx: p.sequent.premises, goal: p.sequent.conclusion };
          const t = expand(openNode(root), new HintBook(logic), logic, { left: 500 });
          expect(checkTree(t, root, logic).complete).toBe(true);
        }
    // 以前ループしていた問題
    const p = generate({ logic: 'NJ', level: 3, mode: 'prove', seed: 'h2' });
    const root = { ctx: p.sequent.premises, goal: p.sequent.conclusion };
    expect(checkTree(expand(openNode(root), new HintBook('NJ'), 'NJ', { left: 500 }), root, 'NJ').complete).toBe(true);
  });
});
