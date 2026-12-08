/**
 * HTML 片を作る関数群 (状態を持たない)。
 */
import { type Formula, equals, show } from '../logic/formula';
import type { Sequent } from '../logic/checker';
import { allValuations, evaluate, isCountermodel, sequentAtoms } from '../logic/semantics';
import { type Problem, LEVELS } from '../logic/generator';
import { type Judgment, type TreeNode, TREE_RULES, type TreeRuleInfo } from '../logic/tree';

export function esc(s: string): string {
  return s.replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c]!);
}

export const fm = (f: Formula) => esc(show(f));

/** 判断 Γ ⊢ A の表示。問題の前提は Γ とまとめて書ける (動画と同じ流儀)。 */
export function judgmentHtml(j: Judgment, premises: readonly Formula[], abbreviate: boolean): string {
  const extra = j.ctx.filter((f) => !premises.some((p) => equals(p, f)));
  const parts: string[] = [];
  if (abbreviate && premises.length > 0) parts.push('<span class="gamma">Γ</span>');
  else parts.push(...j.ctx.filter((f) => premises.some((p) => equals(p, f))).map(fm));
  parts.push(...extra.map((f) => `<span class="hyp">${fm(f)}</span>`));
  const ctx = parts.join('<span class="sep">, </span>');
  return `${ctx}${ctx ? ' ' : ''}<span class="vdash">⊢</span> <span class="goal">${fm(j.goal)}</span>`;
}

export interface TreeViewOptions {
  readonly premises: readonly Formula[];
  readonly abbreviate: boolean;
  /** クリックで選べるようにする */
  readonly interactive?: boolean;
  readonly selected?: string;
  /** 証明できないと確定した未定の目標 (パスの文字列) */
  readonly dead?: ReadonlySet<string>;
  /** お手本の再生用: この節点の規則を見せるか */
  readonly revealed?: (n: TreeNode) => boolean;
  /** 直前に追加された節点 (パスの文字列) */
  readonly fresh?: ReadonlySet<string>;
}

export function treeHtml(node: TreeNode, opts: TreeViewOptions, path: number[] = []): string {
  const pk = path.join('.');
  const shown = node.rule && (!opts.revealed || opts.revealed(node));
  const cls = ['inf'];
  if (!shown) cls.push('open');
  if (opts.selected === pk) cls.push('selected');
  if (!shown && opts.dead?.has(pk)) cls.push('dead');
  if (opts.fresh?.has(pk)) cls.push('fresh');
  const judg = `<div class="judg" ${opts.interactive ? `data-path="${pk}" tabindex="0" role="button"` : ''}>${judgmentHtml(node.j, opts.premises, opts.abbreviate)}</div>`;
  if (!shown) {
    const mark = opts.dead?.has(pk) ? '<div class="goal-mark dead-mark" title="この目標は証明できないと確定しています">✗ 証明不能</div>' : '<div class="goal-mark">?</div>';
    return `<div class="${cls.join(' ')}">${mark}${judg}</div>`;
  }
  const info = TREE_RULES[node.rule!];
  const prems = node.children.map((c, i) => treeHtml(c, opts, [...path, i])).join('');
  return `<div class="${cls.join(' ')}"><div class="prems">${prems}</div><div class="rule-line"></div><div class="rule-label">(${esc(info.label)})</div>${judg}</div>`;
}

/** 規則の形 (Γ, A, B のままの図式) */
export function schemaHtml(r: TreeRuleInfo): string {
  const prems = r.schema.above.map((a) => `<div class="inf"><div class="judg">${esc(a)}</div></div>`).join('');
  const side = r.schema.side ? `<span class="side">${esc(r.schema.side)}</span>` : '';
  return `<div class="schema"><div class="inf"><div class="prems">${prems}</div><div class="rule-line"></div><div class="rule-label">(${esc(r.label)})</div><div class="judg">${esc(r.schema.below)}</div></div>${side}</div>`;
}

export function partsHtml(p: Problem): string {
  const rejected = Object.entries(p.stats.rejected).sort((a, b) => b[1] - a[1]);
  const chips = (xs: string[]) => xs.map((x) => `<span class="chip">${esc(x)}</span>`).join('');
  return `<details class="parts"><summary>この問題の組み立て (使ったパーツと生成の記録)</summary>
    <dl class="parts-grid">
      <dt>原子パーツ</dt><dd>${chips(p.parts.atoms)}</dd>
      <dt>部品式</dt><dd>${chips(p.parts.pieces)}</dd>
      <dt>結合子パーツ</dt><dd>${chips(p.parts.connectives)}</dd>
      <dt>難易度</dt><dd>${LEVELS[p.options.level].name}</dd>
      <dt>採用</dt><dd>${p.stats.attempts} 個目の候補 (それまでの ${p.stats.attempts - 1} 個は棄却)</dd>
      ${rejected.length ? `<dt>棄却の理由</dt><dd>${rejected.map(([k, v]) => `${esc(k)} × ${v}`).join(' / ')}</dd>` : ''}
    </dl></details>`;
}

const tf = (b: boolean) => (b ? 'T' : 'F');

export function truthTableHtml(seq: Sequent): string {
  const atoms = sequentAtoms(seq);
  if (atoms.length > 4) return '';
  const head =
    atoms.map((a) => `<th>${esc(a)}</th>`).join('') +
    seq.premises.map((p, i) => `<th class="${i === 0 ? 'sep' : ''}">${fm(p)}</th>`).join('') +
    `<th class="sep">${fm(seq.conclusion)}</th>`;
  const rows = [...allValuations(atoms)]
    .map((v) => {
      const cells =
        atoms.map((a) => `<td>${tf(v[a])}</td>`).join('') +
        seq.premises.map((p, i) => `<td class="${i === 0 ? 'sep' : ''}">${tf(evaluate(p, v))}</td>`).join('') +
        `<td class="sep">${tf(evaluate(seq.conclusion, v))}</td>`;
      return `<tr class="${isCountermodel(seq, v) ? 'counter' : ''}">${cells}</tr>`;
    })
    .join('');
  return `<div class="tt-wrap"><table class="truth-table"><thead><tr>${head}</tr></thead><tbody>${rows}</tbody></table></div>`;
}
