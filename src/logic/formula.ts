/**
 * 命題論理の論理式 (抽象構文木)・構文解析・表示。
 *
 * 結合子: ¬ ∧ ∨ ⇒ と定数 ⊥ (入力では → -> => も ⇒ として読む)。
 * 優先順位 (強い順): ¬ > ∧ > ∨ > ⇒。∧・∨ は左結合、⇒ は右結合。
 * 表示では ∧・∨ の直下にある二項結合子は常に括弧で囲むので、
 * 表示された式は優先順位の知識がなくても一意に読める。
 */

export type Formula =
  | { readonly k: 'atom'; readonly name: string }
  | { readonly k: 'bot' }
  | { readonly k: 'not'; readonly a: Formula }
  | { readonly k: 'and'; readonly a: Formula; readonly b: Formula }
  | { readonly k: 'or'; readonly a: Formula; readonly b: Formula }
  | { readonly k: 'imp'; readonly a: Formula; readonly b: Formula };

export type BinaryKind = 'and' | 'or' | 'imp';

export const Atom = (name: string): Formula => ({ k: 'atom', name });
export const Bot: Formula = { k: 'bot' };
export const Not = (a: Formula): Formula => ({ k: 'not', a });
export const And = (a: Formula, b: Formula): Formula => ({ k: 'and', a, b });
export const Or = (a: Formula, b: Formula): Formula => ({ k: 'or', a, b });
export const Imp = (a: Formula, b: Formula): Formula => ({ k: 'imp', a, b });
export const Bin = (k: BinaryKind, a: Formula, b: Formula): Formula => ({ k, a, b });

/** 構造的な同一性 (完全一致)。 */
export function equals(x: Formula, y: Formula): boolean {
  if (x === y) return true;
  if (x.k !== y.k) return false;
  switch (x.k) {
    case 'atom':
      return x.name === (y as typeof x).name;
    case 'bot':
      return true;
    case 'not':
      return equals(x.a, (y as typeof x).a);
    default: {
      const yy = y as typeof x;
      return equals(x.a, yy.a) && equals(x.b, yy.b);
    }
  }
}

export const SYMBOL: Record<BinaryKind, string> = { and: '∧', or: '∨', imp: '⇒' };

/** 正規の表示 (Unicode)。同じ構造の式は必ず同じ文字列になる。 */
export function show(f: Formula): string {
  switch (f.k) {
    case 'atom':
      return f.name;
    case 'bot':
      return '⊥';
    case 'not':
      return '¬' + showUnary(f.a);
    case 'and':
    case 'or':
      return `${showJunctArg(f.a)} ${SYMBOL[f.k]} ${showJunctArg(f.b)}`;
    case 'imp':
      return `${f.a.k === 'imp' ? `(${show(f.a)})` : show(f.a)} ⇒ ${show(f.b)}`;
  }
}

function showUnary(f: Formula): string {
  return f.k === 'and' || f.k === 'or' || f.k === 'imp' ? `(${show(f)})` : show(f);
}

function showJunctArg(f: Formula): string {
  return f.k === 'and' || f.k === 'or' || f.k === 'imp' ? `(${show(f)})` : show(f);
}

/** 内部用の一意なキー (表示と同じだが、意味を明示するため別名にしておく)。 */
export const key = show;

export function atomsOf(f: Formula, acc: Set<string> = new Set()): Set<string> {
  switch (f.k) {
    case 'atom':
      acc.add(f.name);
      break;
    case 'bot':
      break;
    case 'not':
      atomsOf(f.a, acc);
      break;
    default:
      atomsOf(f.a, acc);
      atomsOf(f.b, acc);
  }
  return acc;
}

/** 結合子と原子の個数 (式の大きさ)。 */
export function size(f: Formula): number {
  switch (f.k) {
    case 'atom':
    case 'bot':
      return 1;
    case 'not':
      return 1 + size(f.a);
    default:
      return 1 + size(f.a) + size(f.b);
  }
}

export function depth(f: Formula): number {
  switch (f.k) {
    case 'atom':
    case 'bot':
      return 0;
    case 'not':
      return 1 + depth(f.a);
    default:
      return 1 + Math.max(depth(f.a), depth(f.b));
  }
}

// ---------------------------------------------------------------------------
// 構文解析
// ---------------------------------------------------------------------------

export class ParseError extends Error {
  constructor(
    message: string,
    readonly position: number,
  ) {
    super(message);
  }
}

type Tok =
  | { t: 'atom'; name: string; pos: number }
  | { t: 'bot'; pos: number }
  | { t: 'not' | 'and' | 'or' | 'imp' | 'lp' | 'rp' | 'eof'; pos: number };

const OPERATORS: [string, Tok['t']][] = [
  // 長いものから順に照合する
  ['<->', 'eof'], // 未対応 (後で明示的にエラーにする)
  ['->', 'imp'],
  ['=>', 'imp'],
  ['/\\', 'and'],
  ['\\/', 'or'],
  ['_|_', 'bot'],
  ['→', 'imp'],
  ['⇒', 'imp'],
  ['⊃', 'imp'],
  ['∧', 'and'],
  ['&', 'and'],
  ['^', 'and'],
  ['∨', 'or'],
  ['|', 'or'],
  ['¬', 'not'],
  ['~', 'not'],
  ['!', 'not'],
  ['-', 'not'],
  ['⊥', 'bot'],
  ['(', 'lp'],
  [')', 'rp'],
];

const BOT_WORDS = new Set(['bot', 'false']);

function tokenize(src: string): Tok[] {
  const toks: Tok[] = [];
  let i = 0;
  outer: while (i < src.length) {
    const c = src[i];
    if (/\s/.test(c)) {
      i++;
      continue;
    }
    for (const [op, t] of OPERATORS) {
      if (src.startsWith(op, i)) {
        if (op === '<->') throw new ParseError('↔ (同値) はこのアプリでは使えません', i);
        toks.push({ t, pos: i } as Tok);
        i += op.length;
        continue outer;
      }
    }
    const m = /^[A-Za-z][A-Za-z0-9_']*/.exec(src.slice(i));
    if (m) {
      const name = m[0];
      if (BOT_WORDS.has(name)) toks.push({ t: 'bot', pos: i });
      else toks.push({ t: 'atom', name, pos: i });
      i += name.length;
      continue;
    }
    throw new ParseError(`使えない文字「${c}」があります`, i);
  }
  toks.push({ t: 'eof', pos: src.length });
  return toks;
}

/** 文字列を論理式に変換する。失敗時は ParseError を投げる。 */
export function parse(src: string): Formula {
  const toks = tokenize(src);
  let p = 0;
  const peek = () => toks[p];
  const next = () => toks[p++];
  const expect = (t: Tok['t'], what: string) => {
    const tok = next();
    if (tok.t !== t) throw new ParseError(`${what}が必要です`, tok.pos);
  };

  // imp := or ('→' imp)?
  const parseImp = (): Formula => {
    const left = parseOr();
    if (peek().t === 'imp') {
      next();
      return Imp(left, parseImp());
    }
    return left;
  };
  const parseOr = (): Formula => {
    let left = parseAnd();
    while (peek().t === 'or') {
      next();
      left = Or(left, parseAnd());
    }
    return left;
  };
  const parseAnd = (): Formula => {
    let left = parseUnary();
    while (peek().t === 'and') {
      next();
      left = And(left, parseUnary());
    }
    return left;
  };
  const parseUnary = (): Formula => {
    const tok = next();
    switch (tok.t) {
      case 'not':
        return Not(parseUnary());
      case 'atom':
        return Atom(tok.name);
      case 'bot':
        return Bot;
      case 'lp': {
        const f = parseImp();
        expect('rp', '閉じ括弧「)」');
        return f;
      }
      case 'eof':
        throw new ParseError('式が途中で終わっています', tok.pos);
      default:
        throw new ParseError('ここに式が必要です', tok.pos);
    }
  };

  if (peek().t === 'eof') throw new ParseError('式が空です', 0);
  const f = parseImp();
  if (peek().t !== 'eof') throw new ParseError('式の後に余分なものがあります', peek().pos);
  return f;
}

/** 失敗しても例外を投げない版。 */
export function tryParse(src: string): { ok: true; formula: Formula } | { ok: false; error: string } {
  try {
    return { ok: true, formula: parse(src) };
  } catch (e) {
    if (e instanceof ParseError) return { ok: false, error: `${e.message} (位置 ${e.position + 1})` };
    throw e;
  }
}

/**
 * 否定を「A → ⊥」として見たときの含意の形。
 * 証明探索では ¬A と A → ⊥ を同じ規則で扱うために使う。
 */
export function asImplication(f: Formula): { a: Formula; b: Formula } | null {
  if (f.k === 'imp') return { a: f.a, b: f.b };
  if (f.k === 'not') return { a: f.a, b: Bot };
  return null;
}

/** A → D を作る。ただし D が ⊥ なら ¬A にする。 */
export function mkImp(a: Formula, d: Formula): Formula {
  return d.k === 'bot' ? Not(a) : Imp(a, d);
}
