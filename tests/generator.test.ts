import { describe, expect, it } from 'vitest';
import { type Level, type Mode, generate, parseProblemId, problemId } from '../src/logic/generator';
import { analyze } from '../src/logic/analysis';
import { checkProof } from '../src/logic/checker';
import { isCountermodel, isKripkeCountermodel } from '../src/logic/semantics';
import { provableNJ } from '../src/logic/prover';
import { show } from '../src/logic/formula';
import type { Logic } from '../src/logic/proof';

const configs: { logic: Logic; level: Level; mode: Mode }[] = [];
for (const logic of ['NJ', 'NK'] as const) for (const level of [1, 2, 3] as const) for (const mode of ['prove', 'judge'] as const) configs.push({ logic, level, mode });

describe('問題生成器', () => {
  it('同じシードと設定からは同じ問題ができる (再現性)', () => {
    for (const c of configs) {
      const a = generate({ ...c, seed: 'same' });
      const b = generate({ ...c, seed: 'same' });
      expect(a.sequent).toEqual(b.sequent);
    }
  });

  it('シードを変えると毎回違う問題ができる (問題の表を持たない)', () => {
    const seen = new Set<string>();
    for (let i = 0; i < 40; i++) {
      const p = generate({ logic: 'NJ', level: 2, mode: 'prove', seed: `v${i}` });
      seen.add(p.sequent.premises.map(show).join(',') + '⊢' + show(p.sequent.conclusion));
    }
    expect(seen.size).toBeGreaterThanOrEqual(38);
  });

  it('生成された問題の成否は、独立に判定し直しても同じで、証明・反例は検査を通る', () => {
    for (const c of configs) {
      for (let i = 0; i < 6; i++) {
        const p = generate({ ...c, seed: `check${i}` });
        const again = analyze(p.sequent, c.logic);
        const cert = p.certificate;
        expect(again.provable).toBe(cert.provable);
        if (c.mode === 'prove') expect(cert.provable).toBe(true);
        if (cert.provable) {
          expect(checkProof(cert.proof!, p.sequent, c.logic).complete).toBe(true);
          // どの前提も必要
          p.sequent.premises.forEach((_, j) => {
            const rest = { premises: p.sequent.premises.filter((__, k) => k !== j), conclusion: p.sequent.conclusion };
            expect(analyze(rest, c.logic).provable).toBe(false);
          });
        } else if (cert.countermodel) {
          expect(isCountermodel(p.sequent, cert.countermodel)).toBe(true);
        } else {
          expect(c.logic).toBe('NJ');
          expect(provableNJ(p.sequent)).toBe(false);
          expect(isKripkeCountermodel(p.sequent, cert.kripke!)).toBe(true);
        }
      }
    }
  });

  it('判定問題では証明できる問題とできない問題の両方が出る', () => {
    let yes = 0;
    let no = 0;
    for (let i = 0; i < 30; i++) {
      const p = generate({ logic: 'NK', level: 1, mode: 'judge', seed: `j${i}` });
      if (p.certificate.provable) yes++;
      else no++;
    }
    expect(yes).toBeGreaterThan(5);
    expect(no).toBeGreaterThan(5);
  });

  it('問題 ID は往復できる', () => {
    const o = { logic: 'NK', level: 3, mode: 'judge', seed: 'abc123' } as const;
    expect(parseProblemId(problemId(o))).toEqual(o);
    expect(parseProblemId('XX-1-prove-a')).toBeNull();
  });
});
