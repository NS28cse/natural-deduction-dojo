/**
 * フィッチ形式 (箱書き) の自然演繹の証明のデータ構造。
 *
 * 証明は「行」と「箱 (サブ証明)」の列である。箱の最初の行は必ず仮定。
 * 行番号は先頭から通しで 1, 2, 3, ... と振られる (箱の中も含む)。
 * 参照は行番号 n か、箱の範囲 [仮定の行, 最後の行] で表す。
 */
import { type Formula, show } from './formula';

export type Logic = 'NJ' | 'NK';

export type RuleId =
  | 'premise'
  | 'assume'
  | 'reit'
  | 'andI'
  | 'andE'
  | 'orI'
  | 'orE'
  | 'impI'
  | 'impE'
  | 'notI'
  | 'notE'
  | 'botE'
  | 'dne'
  | 'raa'
  | 'lem';

export type Ref = number | readonly [number, number];

export interface ProofLine {
  readonly formula: Formula;
  readonly rule: RuleId;
  readonly refs: readonly Ref[];
}

export type ProofItem =
  | { readonly type: 'line'; readonly line: ProofLine }
  | { readonly type: 'box'; readonly items: readonly ProofItem[] };

export type Proof = readonly ProofItem[];

export type RefKind = 'line' | 'box';

export interface RuleInfo {
  readonly id: RuleId;
  /** 表示名 (正当化欄に書く記号) */
  readonly label: string;
  /** 日本語の名前 */
  readonly name: string;
  /** 参照の型 (順序は問わない規則もある) */
  readonly refs: readonly RefKind[];
  /** NK (古典論理) でのみ使える規則 */
  readonly classical?: boolean;
  readonly description: string;
}

export const RULES: Record<RuleId, RuleInfo> = {
  premise: { id: 'premise', label: '前提', name: '前提', refs: [], description: '問題で与えられた前提を書く' },
  assume: { id: 'assume', label: '仮定', name: '仮定', refs: [], description: '新しい箱 (サブ証明) を開いて任意の式を仮定する' },
  reit: { id: 'reit', label: '反復', name: '反復', refs: ['line'], description: '参照できる行の式をもう一度書く' },
  andI: { id: 'andI', label: '∧I', name: '連言導入', refs: ['line', 'line'], description: 'A と B から A ∧ B' },
  andE: { id: 'andE', label: '∧E', name: '連言除去', refs: ['line'], description: 'A ∧ B から A (または B)' },
  orI: { id: 'orI', label: '∨I', name: '選言導入', refs: ['line'], description: 'A から A ∨ B (または B ∨ A)' },
  orE: {
    id: 'orE',
    label: '∨E',
    name: '選言除去 (場合分け)',
    refs: ['line', 'box', 'box'],
    description: 'A ∨ B と、A を仮定して C を導く箱、B を仮定して C を導く箱から C',
  },
  impI: { id: 'impI', label: '→I', name: '含意導入', refs: ['box'], description: 'A を仮定して B を導く箱から A → B' },
  impE: { id: 'impE', label: '→E', name: '含意除去 (前件肯定)', refs: ['line', 'line'], description: 'A → B と A から B' },
  notI: { id: 'notI', label: '¬I', name: '否定導入', refs: ['box'], description: 'A を仮定して ⊥ を導く箱から ¬A' },
  notE: { id: 'notE', label: '¬E', name: '否定除去', refs: ['line', 'line'], description: 'A と ¬A から ⊥' },
  botE: { id: 'botE', label: '⊥E', name: '矛盾からの爆発', refs: ['line'], description: '⊥ から任意の式' },
  dne: { id: 'dne', label: '¬¬E', name: '二重否定除去', refs: ['line'], classical: true, description: '¬¬A から A' },
  raa: { id: 'raa', label: 'RAA', name: '背理法', refs: ['box'], classical: true, description: '¬A を仮定して ⊥ を導く箱から A' },
  lem: { id: 'lem', label: 'LEM', name: '排中律', refs: [], classical: true, description: '参照なしで A ∨ ¬A' },
};

export function rulesFor(logic: Logic): RuleInfo[] {
  return Object.values(RULES).filter((r) => logic === 'NK' || !r.classical);
}

export function showRef(r: Ref): string {
  return typeof r === 'number' ? String(r) : `${r[0]}–${r[1]}`;
}

export function showJustification(line: ProofLine): string {
  const label = RULES[line.rule].label;
  return line.refs.length === 0 ? label : `${label} ${line.refs.map(showRef).join(', ')}`;
}

/** 番号付きの行 (表示や検査のために平らにしたもの)。 */
export interface NumberedLine {
  readonly n: number;
  readonly line: ProofLine;
  /** 外側から順に並んだ、この行を含む箱の ID */
  readonly path: readonly number[];
  /** この行が箱の最初 (仮定) か */
  readonly opensBox: boolean;
}

export interface NumberedBox {
  readonly id: number;
  readonly from: number;
  readonly to: number;
  /** この箱を囲む箱の ID (外側から順) */
  readonly parentPath: readonly number[];
  readonly empty: boolean;
}

export interface Numbered {
  readonly lines: NumberedLine[];
  readonly boxes: NumberedBox[];
}

/** 証明に行番号を振り、各行の所属する箱を求める。 */
export function numberProof(proof: Proof): Numbered {
  const lines: NumberedLine[] = [];
  const boxes: NumberedBox[] = [];
  let nextBox = 0;
  const walk = (items: readonly ProofItem[], path: number[]) => {
    items.forEach((item, idx) => {
      if (item.type === 'line') {
        lines.push({ n: lines.length + 1, line: item.line, path, opensBox: idx === 0 && path.length > 0 });
      } else {
        const id = nextBox++;
        const from = lines.length + 1;
        walk(item.items, [...path, id]);
        const to = lines.length;
        boxes.push({ id, from, to, parentPath: path, empty: to < from });
      }
    });
  };
  walk(proof, []);
  return { lines, boxes };
}

/** 証明を等幅テキストにする (書き出し・テスト用)。 */
export function proofToText(proof: Proof): string {
  const { lines } = numberProof(proof);
  const width = String(lines.length).length;
  const body = lines.map((l) => {
    const bars = '│ '.repeat(l.path.length);
    return { left: `${String(l.n).padStart(width)} ${bars}${show(l.line.formula)}`, right: showJustification(l.line) };
  });
  const col = Math.max(...body.map((b) => [...b.left].length)) + 3;
  return body.map((b) => b.left + ' '.repeat(col - [...b.left].length) + b.right).join('\n');
}

export function countLines(proof: Proof): number {
  return numberProof(proof).lines.length;
}
