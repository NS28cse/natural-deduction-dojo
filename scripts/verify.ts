/**
 * 大量に問題を生成し、そのすべてについて成否を独立に判定し直して検査する。
 *   npm run verify -- 200     (設定ごとに 200 問)
 */
import { type Level, type Mode, generate } from '../src/logic/generator';
import { analyze } from '../src/logic/analysis';
import { checkProof } from '../src/logic/checker';
import { isCountermodel, isKripkeCountermodel } from '../src/logic/semantics';
import type { Logic } from '../src/logic/proof';

const LEVEL_NAME: Record<number, string> = { 1: '入門', 2: '標準', 3: '難問' };
const perConfig = Number(process.argv[2] ?? 50);
let total = 0;
let failures = 0;
for (const logic of ['NJ', 'NK'] as Logic[])
  for (const level of [1, 2, 3] as Level[])
    for (const mode of ['prove', 'judge'] as Mode[]) {
      const t0 = performance.now();
      let provable = 0;
      for (let i = 0; i < perConfig; i++) {
        const p = generate({ logic, level, mode, seed: `verify${i}` });
        const c = analyze(p.sequent, logic);
        let ok = c.provable === p.certificate.provable;
        if (c.provable) ok &&= checkProof(c.proof!, p.sequent, logic).complete;
        else if (c.countermodel) ok &&= isCountermodel(p.sequent, c.countermodel);
        else ok &&= !!c.kripke && isKripkeCountermodel(p.sequent, c.kripke);
        if (mode === 'prove') ok &&= c.provable;
        if (c.provable) provable++;
        total++;
        if (!ok) {
          failures++;
          console.error('NG', logic, level, mode, `verify${i}`);
        }
      }
      const ms = (performance.now() - t0) / perConfig;
      console.log(`${logic} ${LEVEL_NAME[level]} ${mode.padEnd(5)}: ${perConfig} 問を検査 (うち証明可能 ${provable}) 平均 ${ms.toFixed(1)} ms/問`);
    }
console.log(failures === 0 ? `すべて合格 (${total} 問)` : `${failures} 問で不一致`);
process.exit(failures === 0 ? 0 : 1);
