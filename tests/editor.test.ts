import { describe, expect, it } from 'vitest';
import { parse } from '../src/logic/formula';
import { checkProof } from '../src/logic/checker';
import { accessibility, apply, initialState } from '../src/ui/editorModel';
import type { EditorState } from '../src/ui/editorModel';

const seq = { premises: [parse('p ∨ q')], conclusion: parse('q ∨ p') };

function step(st: EditorState, ...args: Parameters<typeof apply> extends [unknown, unknown, unknown, ...infer R] ? R : never): EditorState {
  const r = apply(st, seq, 'NJ', ...args);
  if (!r.ok) throw new Error(r.error);
  return r.state;
}

describe('証明エディタ', () => {
  it('∨E の証明を組み立てられる (箱の自動クローズ・式の自動推定)', () => {
    let st = initialState(seq);
    st = step(st, { kind: 'assume' }, [], 'p'); // 2
    st = step(st, { kind: 'rule', rule: 'orI' }, [2], 'q | p'); // 3
    st = step(st, { kind: 'closeAndAssume' }, [], 'q'); // 4
    st = step(st, { kind: 'rule', rule: 'orI' }, [4], 'q ∨ p'); // 5
    st = step(st, { kind: 'rule', rule: 'orE' }, [1, [2, 3]], ''); // 6 (開いている箱 4–5 を自動で使う)
    expect(st.open).toBe(0);
    expect(checkProof(st.proof, seq, 'NJ').complete).toBe(true);
  });

  it('規則に合わない行は追加せず、理由を返す', () => {
    const st = initialState(seq);
    const r = apply(st, seq, 'NJ', { kind: 'rule', rule: 'andE', variant: 'left' }, [1], '');
    expect(r.ok).toBe(false);
    const r2 = apply(st, seq, 'NJ', { kind: 'rule', rule: 'lem' }, [], 'p');
    expect(r2.ok).toBe(false); // NJ では排中律は使えない
  });

  it('閉じた箱の中の行は参照候補にならない', () => {
    let st = initialState(seq);
    st = step(st, { kind: 'assume' }, [], 'p');
    st = step(st, { kind: 'close' }, [], '');
    const acc = accessibility(st);
    expect(acc.lines.has(1)).toBe(true);
    expect(acc.lines.has(2)).toBe(false);
    expect(acc.boxes.has('2-2')).toBe(true);
  });
});
