/**
 * HTML 片を作る関数群 (状態を持たない)。
 */
import { type Formula, equals, show } from '../logic/formula';
import { type NumberedBox, type Proof, RULES, numberProof, showRef } from '../logic/proof';
import type { Sequent } from '../logic/checker';
import { type KripkeModel, type Valuation, allValuations, evaluate, isCountermodel, sequentAtoms } from '../logic/semantics';
import type { Problem } from '../logic/generator';
import { LEVELS, MUTATION_NAMES } from '../logic/generator';
import type { Accessibility, Selection } from './editorModel';
import { refKey } from './editorModel';

export function esc(s: string): string {
  return s.replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c]!);
}

export const fm = (f: Formula) => esc(show(f));

export function sequentHtml(seq: Sequent): string {
  const prem = seq.premises.map((p, i) => `<span class="prem">${fm(p)}</span>${i < seq.premises.length - 1 ? '<span class="comma">,</span>' : ''}`).join('');
  return `<div class="sequent" aria-label="前提から結論を導く">${prem}<span class="turnstile">⊢</span><span class="concl">${fm(seq.conclusion)}</span></div>`;
}

export interface ProofViewOptions {
  readonly interactive?: {
    readonly selection: Selection;
    readonly access: Accessibility;
    /** 開いている箱の ID (外側から) */
    readonly openPath: readonly number[];
  };
  readonly goal?: Formula;
  readonly highlight?: number;
  /** 表示する行数の上限 (ヒントで途中まで見せる用) */
  readonly onlyTopLevel?: boolean;
}

export function proofHtml(proof: Proof, opts: ProofViewOptions = {}): string {
  const { lines, boxes } = numberProof(proof);
  const boxById = new Map<number, NumberedBox>(boxes.map((b) => [b.id, b]));
  const it = opts.interactive;
  const selected = new Set((it?.selection ?? []).map(refKey));
  const premiseCount = lines.filter((l) => l.line.rule === 'premise').length;
  const out: string[] = [];
  for (const l of lines) {
    if (opts.onlyTopLevel && l.path.length > 0) continue;
    const bars = l.path
      .map((id) => {
        const b = boxById.get(id)!;
        const cls = ['bar'];
        if (b.from === l.n) cls.push('start');
        if (b.to === l.n) cls.push('end');
        const open = it?.openPath.includes(id);
        if (open) cls.push('open');
        const k = `${b.from}-${b.to}`;
        if (it && !open && it.access.boxes.has(k)) cls.push('selectable');
        if (selected.has(k)) cls.push('selected');
        const title = open ? '開いている箱' : `箱 ${b.from}–${b.to}`;
        return `<span class="${cls.join(' ')}" data-box="${k}" title="${title}"></span>`;
      })
      .join('');
    const cls = ['row-line'];
    if (l.opensBox) cls.push('assumption', 'box-start');
    if (l.line.rule === 'premise') cls.push('premise');
    if (it) {
      if (it.access.lines.has(l.n)) cls.push('selectable');
      else cls.push('inaccessible');
      if (selected.has(String(l.n))) cls.push('selected');
    }
    if (opts.goal && l.path.length === 0 && equals(l.line.formula, opts.goal) && l.line.rule !== 'premise') cls.push('goal');
    if (opts.highlight === l.n) cls.push('new');
    const rule = RULES[l.line.rule];
    const refs = l.line.refs.map(showRef).join(', ');
    out.push(
      `<div class="${cls.join(' ')}" data-line="${l.n}" role="listitem">` +
        `<span class="num">${l.n}</span><span class="bars">${bars}</span>` +
        `<span class="f">${fm(l.line.formula)}</span>` +
        `<span class="just" title="${esc(rule.name)}"><span class="rule">${esc(rule.label)}</span>${esc(refs)}</span>` +
        `</div>`,
    );
    if (l.n === premiseCount && premiseCount > 0) out.push('<div class="premise-line-sep"></div>');
  }
  if (it) {
    const bars = it.openPath.map(() => '<span class="bar open"></span>').join('');
    const where = it.openPath.length ? `次の行は開いている箱 (深さ ${it.openPath.length}) の中に書かれます` : '次の行は最も外側に書かれます';
    out.push(`<div class="cursor-row"><span></span><span class="bars">${bars}</span><span class="hint">▸ ${where}</span></div>`);
  }
  return out.join('');
}

export function partsHtml(p: Problem): string {
  const rejected = Object.entries(p.stats.rejected).sort((a, b) => b[1] - a[1]);
  const chips = (xs: string[]) => xs.map((x) => `<span class="chip">${esc(x)}</span>`).join('');
  return `<details class="parts"><summary>この問題の組み立て (使ったパーツと生成の記録)</summary>
    <dl class="parts-grid">
      <dt>原子パーツ</dt><dd>${chips(p.parts.atoms)}</dd>
      <dt>部品式</dt><dd>${chips(p.parts.pieces)}</dd>
      <dt>結合子パーツ</dt><dd>${chips(p.parts.connectives)}</dd>
      <dt>難易度の条件</dt><dd>${LEVELS[p.options.level].name}: 模範解答が ${LEVELS[p.options.level].proofLines.join('〜')} 行程度</dd>
      <dt>採用</dt><dd>${p.stats.attempts} 個目の候補 (それまでの ${p.stats.attempts - 1} 個は棄却)</dd>
      ${rejected.length ? `<dt>棄却の理由</dt><dd>${rejected.map(([k, v]) => `${esc(k)} × ${v}`).join(' / ')}</dd>` : ''}
    </dl></details>`;
}

const tf = (b: boolean) => (b ? 'T' : 'F');

export function valuationText(v: Valuation): string {
  return Object.entries(v)
    .map(([a, b]) => `${esc(a)} = ${tf(b)}`)
    .join(', ');
}

/** 付値のもとで前提・結論の真偽を一覧にする */
export function evalTableHtml(seq: Sequent, v: Valuation): string {
  const rows = [
    ...seq.premises.map((p) => ['前提', p] as const),
    ['結論', seq.conclusion] as const,
  ];
  return `<table class="eval-table"><tbody>${rows
    .map(([kind, f]) => {
      const val = evaluate(f, v);
      return `<tr><th>${kind}</th><td class="formula">${fm(f)}</td><td class="${tf(val)}">${tf(val)}</td></tr>`;
    })
    .join('')}</tbody></table>`;
}

export function truthTableHtml(seq: Sequent): string {
  const atoms = sequentAtoms(seq);
  if (atoms.length > 4) return '';
  const head =
    atoms.map((a) => `<th>${esc(a)}</th>`).join('') +
    seq.premises.map((p, i) => `<th class="${i === 0 ? 'sep' : ''}">${fm(p)}</th>`).join('') +
    `<th class="sep">${fm(seq.conclusion)}</th>`;
  const rows = [...allValuations(atoms)]
    .map((v) => {
      const counter = isCountermodel(seq, v);
      const cells =
        atoms.map((a) => `<td>${tf(v[a])}</td>`).join('') +
        seq.premises.map((p, i) => `<td class="${i === 0 ? 'sep' : ''}">${tf(evaluate(p, v))}</td>`).join('') +
        `<td class="sep">${tf(evaluate(seq.conclusion, v))}</td>`;
      return `<tr class="${counter ? 'counter' : ''}">${cells}</tr>`;
    })
    .join('');
  return `<div class="tt-wrap"><table class="truth-table"><thead><tr>${head}</tr></thead><tbody>${rows}</tbody></table></div>`;
}

export function kripkeHtml(m: KripkeModel): string {
  const items = m.truth.map((ts, w) => {
    const parent = m.parent[w];
    const rel = w === 0 ? '根' : `w${parent} ≤ w${w}`;
    return `<li>w${w} (${rel}): 真な原子 { ${ts.map(esc).join(', ') || '—'} }</li>`;
  });
  return `<ul class="kripke">${items.join('')}</ul>`;
}

export function trapHtml(p: Problem): string {
  if (!p.trap) return '';
  const o = p.trap.original;
  return `<p>この問題は、正しい推論 <span class="chip">${esc(o.premises.map(show).join(', '))} ⊢ ${esc(show(o.conclusion))}</span> に「罠のパーツ」を当てはめて作りました: <b>${esc(MUTATION_NAMES[p.trap.mutation])}</b>。</p>`;
}
