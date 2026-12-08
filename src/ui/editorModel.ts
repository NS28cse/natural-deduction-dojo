/**
 * 証明エディタのモデル (DOM に依存しない純粋な処理)。
 *
 * 証明は常に末尾に書き足していく。開いている箱は「最後の要素をたどった先」に連なるので、
 * 開いている箱の数 (open) だけを覚えておけばよい。
 */
import { type Formula, Not, Or, show, tryParse } from '../logic/formula';
import { type Sequent, checkProof } from '../logic/checker';
import { type Logic, type NumberedBox, type Proof, type ProofItem, type Ref, type RuleId, RULES, numberProof } from '../logic/proof';

export interface EditorState {
  readonly proof: Proof;
  /** 開いている箱の入れ子の深さ */
  readonly open: number;
}

export function initialState(seq: Sequent): EditorState {
  return {
    proof: seq.premises.map((p): ProofItem => ({ type: 'line', line: { formula: p, rule: 'premise', refs: [] } })),
    open: 0,
  };
}

/** 開いている一番内側の箱に item を追加する */
function appendAt(items: readonly ProofItem[], open: number, item: ProofItem): ProofItem[] {
  if (open === 0) return [...items, item];
  const last = items[items.length - 1];
  if (!last || last.type !== 'box') throw new Error('内部エラー: 開いている箱がありません');
  return [...items.slice(0, -1), { type: 'box', items: appendAt(last.items, open - 1, item) }];
}

export function withLine(st: EditorState, formula: Formula, rule: RuleId, refs: readonly Ref[]): EditorState {
  return { proof: appendAt(st.proof, st.open, { type: 'line', line: { formula, rule, refs } }), open: st.open };
}

export function withBox(st: EditorState, assumption: Formula): EditorState {
  const box: ProofItem = { type: 'box', items: [{ type: 'line', line: { formula: assumption, rule: 'assume', refs: [] } }] };
  return { proof: appendAt(st.proof, st.open, box), open: st.open + 1 };
}

export function closeBox(st: EditorState): EditorState {
  return st.open > 0 ? { ...st, open: st.open - 1 } : st;
}

/** 次に書く行の位置から見た、参照できる行と箱 */
export interface Accessibility {
  readonly lines: Set<number>;
  /** 参照できる (閉じた) 箱。キーは "from-to" */
  readonly boxes: Map<string, NumberedBox>;
  /** 今開いている一番内側の箱 */
  readonly openBox?: NumberedBox;
}

export function currentPath(st: EditorState): number[] {
  // 開いている箱は最後の行を囲む箱のうち外側から open 個
  const { lines } = numberProof(st.proof);
  if (st.open === 0 || lines.length === 0) return [];
  return lines[lines.length - 1].path.slice(0, st.open);
}

export function accessibility(st: EditorState): Accessibility {
  const { lines, boxes } = numberProof(st.proof);
  const path = currentPath(st);
  const isPrefix = (p: readonly number[]) => p.length <= path.length && p.every((x, i) => path[i] === x);
  const acc = new Set(lines.filter((l) => isPrefix(l.path)).map((l) => l.n));
  const bx = new Map<string, NumberedBox>();
  for (const b of boxes) if (!path.includes(b.id) && isPrefix(b.parentPath) && !b.empty) bx.set(`${b.from}-${b.to}`, b);
  const openBox = path.length ? boxes.find((b) => b.id === path[path.length - 1]) : undefined;
  return { lines: acc, boxes: bx, openBox };
}

export type Selection = readonly Ref[];

export function refKey(r: Ref): string {
  return typeof r === 'number' ? String(r) : `${r[0]}-${r[1]}`;
}

export function toggleRef(sel: Selection, r: Ref): Selection {
  const k = refKey(r);
  return sel.some((x) => refKey(x) === k) ? sel.filter((x) => refKey(x) !== k) : [...sel, r];
}

/** UI 上のボタン (同じ規則でも、推論の向きを決めるために複数のボタンがあるもの) */
export type Action =
  | { readonly kind: 'rule'; readonly rule: RuleId; readonly variant?: 'left' | 'right' }
  | { readonly kind: 'assume' }
  | { readonly kind: 'close' }
  /** 今の箱を閉じて、すぐ隣に新しい箱を開く (∨E の 2 つ目の場合など) */
  | { readonly kind: 'closeAndAssume' };

export type ApplyResult =
  | { readonly ok: true; readonly state: EditorState; readonly note?: string }
  | { readonly ok: false; readonly error: string };

/**
 * 規則を適用する。入力欄に式があればそれを結論として使い、なければ参照から結論を推定する。
 * 結果の行は必ず検査カーネルで確かめ、通らなければ追加しない。
 */
export function apply(
  st: EditorState,
  seq: Sequent,
  logic: Logic,
  action: Action,
  selection: Selection,
  input: string,
): ApplyResult {
  let typed: Formula | null = null;
  if (input.trim() !== '') {
    const r = tryParse(input);
    if (!r.ok) return { ok: false, error: `入力した式を読めません: ${r.error}` };
    typed = r.formula;
  }

  if (action.kind === 'close') {
    if (st.open === 0) return { ok: false, error: '開いている箱がありません' };
    return { ok: true, state: closeBox(st) };
  }
  if (action.kind === 'assume' || action.kind === 'closeAndAssume') {
    if (!typed) return { ok: false, error: '仮定する式を入力欄に書いてください' };
    if (action.kind === 'closeAndAssume') {
      if (st.open === 0) return { ok: false, error: '開いている箱がありません' };
      return { ok: true, state: withBox(closeBox(st), typed) };
    }
    return { ok: true, state: withBox(st, typed) };
  }

  const info = RULES[action.rule];
  if (info.classical && logic !== 'NK') return { ok: false, error: `${info.label} は古典論理 (NK) の規則です` };

  // 箱を使う規則で、今開いている箱を使うつもりなら自動で閉じる
  let state = st;
  let refs: Ref[] = [...selection];
  let note: string | undefined;
  const wantBoxes = info.refs.filter((k) => k === 'box').length;
  const selectedBoxes = refs.filter((r) => typeof r !== 'number').length;
  if (wantBoxes > 0 && selectedBoxes < wantBoxes && st.open > 0) {
    const ob = accessibility(st).openBox!;
    state = closeBox(st);
    refs = [...refs, [ob.from, ob.to] as const];
    note = `開いていた箱 ${ob.from}–${ob.to} を閉じて使いました`;
  }

  const { lines } = numberProof(state.proof);
  const lineF = (n: number): Formula | undefined => lines[n - 1]?.line.formula;
  const boxRange = (r: Ref) => (typeof r === 'number' ? null : r);
  const lineRefs = refs.filter((r): r is number => typeof r === 'number');
  const boxRefs = refs.map(boxRange).filter((r): r is readonly [number, number] => r !== null);

  let formula: Formula | null = typed;
  if (!formula) {
    const inferred = infer(action, lineRefs.map(lineF), boxRefs.map(([a, b]) => [lineF(a), lineF(b)] as const));
    if (typeof inferred === 'string') return { ok: false, error: inferred };
    formula = inferred;
  } else if (action.rule === 'lem' && !(formula.k === 'or' && formula.b.k === 'not')) {
    formula = Or(formula, Not(formula));
  }

  // 参照の並び: 行を先、箱を後 (∨E は 行, 箱, 箱)
  const ordered: Ref[] = [...lineRefs, ...boxRefs];
  const next = withLine(state, formula, action.rule, ordered);
  const check = checkProof(next.proof, seq, logic);
  const n = numberProof(next.proof).lines.length;
  const v = check.lines[n - 1];
  if (!v.ok) return { ok: false, error: v.message ?? '規則に合いません' };
  return { ok: true, state: next, note };
}

type MaybeF = Formula | undefined;

/** 参照から結論を推定する。推定できなければエラーメッセージ (文字列) を返す。 */
function infer(action: Extract<Action, { kind: 'rule' }>, ls: MaybeF[], bs: (readonly [MaybeF, MaybeF])[]): Formula | string {
  const info = RULES[action.rule];
  const needLines = info.refs.filter((k) => k === 'line').length;
  const needBoxes = info.refs.length - needLines;
  if (ls.length !== needLines || bs.length !== needBoxes) {
    const parts = [needLines ? `行を ${needLines} つ` : '', needBoxes ? `箱を ${needBoxes} つ` : ''].filter(Boolean).join('と');
    return info.refs.length === 0 ? `${info.label} は参照を選ばずに使います` : `${info.label} を使うには、${parts}選んでください`;
  }
  if (ls.some((f) => !f) || bs.some(([a, b]) => !a || !b)) return '存在しない行を参照しています';
  const L = ls as Formula[];
  const B = bs as (readonly [Formula, Formula])[];
  switch (action.rule) {
    case 'reit':
      return L[0];
    case 'andI':
      return { k: 'and', a: L[0], b: L[1] };
    case 'andE': {
      const c = L[0];
      if (c.k !== 'and') return `${show(c)} は連言 (A ∧ B) ではありません`;
      return action.variant === 'right' ? c.b : c.a;
    }
    case 'orE':
      return B[0][1];
    case 'impI':
      return { k: 'imp', a: B[0][0], b: B[0][1] };
    case 'impE': {
      const [x, y] = L;
      if (x.k === 'imp') return x.b;
      if (y.k === 'imp') return y.b;
      return '→E には A → B の形の行が必要です';
    }
    case 'notI':
      return Not(B[0][0]);
    case 'notE':
      return { k: 'bot' };
    case 'dne': {
      const c = L[0];
      if (c.k === 'not' && c.a.k === 'not') return c.a.a;
      return `${show(c)} は ¬¬A の形ではありません`;
    }
    case 'raa': {
      const a = B[0][0];
      if (a.k === 'not') return a.a;
      return `背理法の箱は ¬A を仮定していなければなりません (${show(a)})`;
    }
    case 'orI':
      return '∨I では、導きたい式 (A ∨ B の形) を入力欄に書いてください';
    case 'botE':
      return '⊥E では、導きたい式を入力欄に書いてください';
    case 'lem':
      return '排中律では、A (または A ∨ ¬A) を入力欄に書いてください';
    case 'premise':
      return '前提はすでに書いてあります';
    case 'assume':
      return '仮定は「仮定を置く」ボタンで書きます';
  }
}

export function undoableLines(st: EditorState, premiseCount: number): boolean {
  return numberProof(st.proof).lines.length > premiseCount || st.open > 0;
}
