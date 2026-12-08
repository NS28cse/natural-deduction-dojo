/**
 * 証明検査カーネル。
 *
 * フィッチ形式の証明を 1 行ずつ、推論規則の定義どおりに機械的に検査する。
 * 証明探索器や問題生成器とは独立しており、ここが「正しい証明」の唯一の基準になる。
 * (自動生成された模範解答もこのカーネルで検査してから表示する。)
 */
import { type Formula, Not, Or, equals, show } from './formula';
import {
  type Logic,
  type NumberedBox,
  type NumberedLine,
  type Proof,
  type Ref,
  RULES,
  numberProof,
  showRef,
} from './proof';

export interface Sequent {
  readonly premises: readonly Formula[];
  readonly conclusion: Formula;
}

export interface LineVerdict {
  readonly n: number;
  readonly ok: boolean;
  readonly message?: string;
}

export interface CheckResult {
  /** すべての行が正しい */
  readonly valid: boolean;
  /** 正しく、かつ最外部の行で結論が導かれている */
  readonly complete: boolean;
  readonly lines: LineVerdict[];
  /** 証明全体に関するエラー (結論が未到達など) */
  readonly messages: string[];
}

class RuleError extends Error {}

function fail(msg: string): never {
  throw new RuleError(msg);
}

export function checkProof(proof: Proof, sequent: Sequent, logic: Logic): CheckResult {
  const { lines, boxes } = numberProof(proof);
  const verdicts: LineVerdict[] = [];
  const messages: string[] = [];

  for (const box of boxes) {
    if (box.empty) messages.push('空の箱 (サブ証明) があります');
  }

  for (const nl of lines) {
    try {
      checkLine(nl, lines, boxes, sequent, logic);
      verdicts.push({ n: nl.n, ok: true });
    } catch (e) {
      if (!(e instanceof RuleError)) throw e;
      verdicts.push({ n: nl.n, ok: false, message: e.message });
    }
  }

  const valid = verdicts.every((v) => v.ok) && messages.length === 0;
  const reached = lines.some((l) => l.path.length === 0 && equals(l.line.formula, sequent.conclusion));
  if (!reached) messages.push(`最も外側の行で結論 ${show(sequent.conclusion)} がまだ導かれていません`);
  return { valid, complete: valid && reached, lines: verdicts, messages };
}

function isPrefix(prefix: readonly number[], path: readonly number[]): boolean {
  return prefix.length <= path.length && prefix.every((x, i) => path[i] === x);
}

function checkLine(
  nl: NumberedLine,
  lines: readonly NumberedLine[],
  boxes: readonly NumberedBox[],
  sequent: Sequent,
  logic: Logic,
): void {
  const { line } = nl;
  const info = RULES[line.rule];
  if (!info) fail('未知の規則です');
  if (info.classical && logic !== 'NK') fail(`${info.label} (${info.name}) は古典論理 NK の規則です。直観主義論理 NJ では使えません`);

  // 仮定は箱の先頭にのみ、箱の先頭は仮定のみ
  if (line.rule === 'assume' && !nl.opensBox) fail('仮定は箱 (サブ証明) の最初の行にしか置けません');
  if (nl.opensBox && line.rule !== 'assume') fail('箱 (サブ証明) の最初の行は仮定でなければなりません');

  // 参照の個数と種類
  if (line.refs.length !== info.refs.length) {
    fail(`${info.label} には参照が ${info.refs.length} 個必要です (現在 ${line.refs.length} 個)`);
  }
  const resolvedLines: Formula[] = [];
  const resolvedBoxes: { assumption: Formula; last: Formula; ref: Ref }[] = [];
  // 参照の種類の並び (∨E は「行, 箱, 箱」だが、行と箱の順は問わない)
  const wantLines = info.refs.filter((r) => r === 'line').length;
  const wantBoxes = info.refs.length - wantLines;
  for (const ref of line.refs) {
    if (typeof ref === 'number') resolvedLines.push(resolveLine(ref, nl, lines));
    else resolvedBoxes.push({ ...resolveBox(ref, nl, lines, boxes), ref });
  }
  if (resolvedLines.length !== wantLines || resolvedBoxes.length !== wantBoxes) {
    const want = [wantLines ? `行 ${wantLines} 個` : '', wantBoxes ? `箱 ${wantBoxes} 個` : ''].filter(Boolean).join('と');
    fail(`${info.label} の参照は${want}です`);
  }

  const f = line.formula;
  const L = resolvedLines;
  const B = resolvedBoxes;

  switch (line.rule) {
    case 'premise':
      if (nl.path.length !== 0) fail('前提は箱の外 (最も外側) にしか書けません');
      if (!sequent.premises.some((p) => equals(p, f))) fail(`${show(f)} は問題の前提ではありません`);
      return;
    case 'assume':
      return;
    case 'reit':
      if (!equals(L[0], f)) fail(`参照した行の式 ${show(L[0])} と一致しません`);
      return;
    case 'andI':
      if (f.k !== 'and') fail('∧I の結論は A ∧ B の形でなければなりません');
      if (f.k === 'and' && !((equals(L[0], f.a) && equals(L[1], f.b)) || (equals(L[1], f.a) && equals(L[0], f.b)))) {
        fail(`参照した 2 行は ${show(f.a)} と ${show(f.b)} でなければなりません`);
      }
      return;
    case 'andE': {
      const c = L[0];
      if (c.k !== 'and') fail(`参照した行 ${show(c)} は連言 (A ∧ B) ではありません`);
      if (c.k === 'and' && !equals(c.a, f) && !equals(c.b, f)) fail(`${show(c)} の左右どちらとも一致しません`);
      return;
    }
    case 'orI':
      if (f.k !== 'or') fail('∨I の結論は A ∨ B の形でなければなりません');
      if (f.k === 'or' && !equals(f.a, L[0]) && !equals(f.b, L[0])) fail(`参照した行 ${show(L[0])} が結論の左右どちらにも現れません`);
      return;
    case 'orE': {
      const d = L[0];
      if (d.k !== 'or') fail(`参照した行 ${show(d)} は選言 (A ∨ B) ではありません`);
      if (d.k !== 'or') return;
      const [b1, b2] = B;
      const order1 = equals(b1.assumption, d.a) && equals(b2.assumption, d.b);
      const order2 = equals(b1.assumption, d.b) && equals(b2.assumption, d.a);
      if (!order1 && !order2) fail(`2 つの箱はそれぞれ ${show(d.a)} と ${show(d.b)} を仮定していなければなりません`);
      for (const b of B) {
        if (!equals(b.last, f)) fail(`箱 ${showRef(b.ref)} の最後の行 ${show(b.last)} が結論 ${show(f)} と一致しません`);
      }
      return;
    }
    case 'impI': {
      if (f.k !== 'imp') fail('→I の結論は A → B の形でなければなりません');
      if (f.k !== 'imp') return;
      const b = B[0];
      if (!equals(b.assumption, f.a)) fail(`箱の仮定 ${show(b.assumption)} が前件 ${show(f.a)} と一致しません`);
      if (!equals(b.last, f.b)) fail(`箱の最後の行 ${show(b.last)} が後件 ${show(f.b)} と一致しません`);
      return;
    }
    case 'impE': {
      const ok = (imp: Formula, ante: Formula) => imp.k === 'imp' && equals(imp.a, ante) && equals(imp.b, f);
      if (!ok(L[0], L[1]) && !ok(L[1], L[0])) fail(`参照した 2 行は「A → ${show(f)}」と「A」の組でなければなりません`);
      return;
    }
    case 'notI': {
      if (f.k !== 'not') fail('¬I の結論は ¬A の形でなければなりません');
      if (f.k !== 'not') return;
      const b = B[0];
      if (!equals(b.assumption, f.a)) fail(`箱の仮定 ${show(b.assumption)} が ${show(f.a)} と一致しません`);
      if (b.last.k !== 'bot') fail(`箱の最後の行が ⊥ ではありません (${show(b.last)})`);
      return;
    }
    case 'notE': {
      if (f.k !== 'bot') fail('¬E の結論は ⊥ です');
      const ok = (neg: Formula, pos: Formula) => neg.k === 'not' && equals(neg.a, pos);
      if (!ok(L[0], L[1]) && !ok(L[1], L[0])) fail('参照した 2 行は「A」と「¬A」の組でなければなりません');
      return;
    }
    case 'botE':
      if (L[0].k !== 'bot') fail(`参照した行 ${show(L[0])} は ⊥ ではありません`);
      return;
    case 'dne': {
      const c = L[0];
      if (!(c.k === 'not' && c.a.k === 'not' && equals(c.a.a, f))) fail(`参照した行は ¬¬${show(f)} でなければなりません`);
      return;
    }
    case 'raa': {
      const b = B[0];
      if (!equals(b.assumption, Not(f))) fail(`箱の仮定は ${show(Not(f))} でなければなりません`);
      if (b.last.k !== 'bot') fail(`箱の最後の行が ⊥ ではありません (${show(b.last)})`);
      return;
    }
    case 'lem':
      if (!(f.k === 'or' && f.b.k === 'not' && equals(f.a, f.b.a))) fail('排中律の式は A ∨ ¬A の形でなければなりません');
      return;
  }
}

function resolveLine(ref: number, nl: NumberedLine, lines: readonly NumberedLine[]): Formula {
  if (!Number.isInteger(ref) || ref < 1 || ref > lines.length) fail(`行 ${ref} は存在しません`);
  if (ref >= nl.n) fail(`行 ${ref} はまだ導かれていません (自分より前の行しか参照できません)`);
  const target = lines[ref - 1];
  if (!isPrefix(target.path, nl.path)) fail(`行 ${ref} は閉じた箱の中にあるので参照できません`);
  return target.line.formula;
}

function resolveBox(
  ref: readonly [number, number],
  nl: NumberedLine,
  lines: readonly NumberedLine[],
  boxes: readonly NumberedBox[],
): { assumption: Formula; last: Formula } {
  const [from, to] = ref;
  const box = boxes.find((b) => b.from === from && b.to === to && !b.empty);
  if (!box) fail(`${from}–${to} は箱 (サブ証明) の範囲ではありません`);
  const bx = box as NumberedBox;
  if (bx.to >= nl.n) fail(`箱 ${from}–${to} はまだ閉じていません`);
  if (nl.path.includes(bx.id)) fail(`箱 ${from}–${to} の内側からその箱自身は参照できません`);
  if (!isPrefix(bx.parentPath, nl.path)) fail(`箱 ${from}–${to} は閉じた箱の中にあるので参照できません`);
  return { assumption: lines[from - 1].line.formula, last: lines[to - 1].line.formula };
}

/** 排中律の具体例 A ∨ ¬A を作る (UI 用)。 */
export function lemInstance(a: Formula): Formula {
  return Or(a, Not(a));
}
