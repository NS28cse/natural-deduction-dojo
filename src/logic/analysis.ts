/**
 * 問題 (シーケント) の成否を決定的に確定する手続き。
 *
 * 複数の独立した方法で判定し、互いに矛盾しないことを確かめる:
 *  1. 真理値表 (古典論理の意味論。完全・停止)
 *  2. G4ip による証明探索 (直観主義の決定手続き。停止性が保証されている)
 *     + Glivenko の定理による古典論理への拡張
 *  3. 見つかった証明を、探索器とは独立した検査カーネルで再検査
 *  4. 証明不能な場合は反例 (付値 / クリプキモデル) を構成し、その正しさも検査
 *
 * 健全性・完全性定理により 1 と 2 は必ず一致するはずで、一致しなければ例外を投げる。
 */
import { type Sequent, checkProof } from './checker';
import { type KripkeModel, type TruthTableVerdict, type Valuation, classicalCheck, findKripkeCountermodel, isCountermodel, isKripkeCountermodel } from './semantics';
import { prove } from './prover';
import type { Logic, Proof } from './proof';

export interface Certificate {
  readonly logic: Logic;
  /** 選ばれた論理で証明可能か (これが「問題の成否」) */
  readonly provable: boolean;
  readonly provableNJ: boolean;
  readonly provableNK: boolean;
  /** 真理値表による判定 */
  readonly truthTable: TruthTableVerdict;
  /** 証明可能なときの模範解答 (検査カーネルで検査済み) */
  readonly proof?: Proof;
  /** 背理法などの古典的な規則が本質的に必要 (NJ では証明できない) */
  readonly needsClassical: boolean;
  /** 古典論理での反例 (前提が真・結論が偽になる付値) */
  readonly countermodel?: Valuation;
  /** 直観主義論理での反例 (古典的には妥当だが NJ で証明できない場合) */
  readonly kripke?: KripkeModel;
  /** G4ip の探索ステップ数 */
  readonly searchCalls: number;
}

export class InconsistentVerdict extends Error {}

export function analyze(seq: Sequent, logic: Logic, budget?: number): Certificate {
  const truthTable = classicalCheck(seq);
  const nj = prove(seq, 'NJ', budget);
  const nk = nj.provable ? nj : prove(seq, 'NK', budget);

  // 健全性・完全性による相互検査
  if (nk.provable !== truthTable.valid) {
    throw new InconsistentVerdict(`真理値表 (${truthTable.valid}) と証明探索 (${nk.provable}) の判定が食い違いました`);
  }

  const provable = logic === 'NJ' ? nj.provable : nk.provable;
  const proof = logic === 'NJ' ? nj.proof : nk.proof;
  if (provable) {
    const chk = checkProof(proof!, seq, logic);
    if (!chk.complete) throw new InconsistentVerdict('自動生成した証明が検査カーネルを通りませんでした');
  }

  let countermodel: Valuation | undefined;
  let kripke: KripkeModel | undefined;
  if (!truthTable.valid) {
    countermodel = truthTable.countermodel!;
    if (!isCountermodel(seq, countermodel)) throw new InconsistentVerdict('反例の付値が正しくありません');
  } else if (logic === 'NJ' && !nj.provable) {
    kripke = findKripkeCountermodel(seq) ?? undefined;
    if (kripke && !isKripkeCountermodel(seq, kripke)) throw new InconsistentVerdict('クリプキ反例が正しくありません');
  }

  return {
    logic,
    provable,
    provableNJ: nj.provable,
    provableNK: nk.provable,
    truthTable,
    proof: provable ? proof : undefined,
    needsClassical: !nj.provable && nk.provable,
    countermodel,
    kripke,
    searchCalls: nj.searchCalls + (nj === nk ? 0 : nk.searchCalls),
  };
}
