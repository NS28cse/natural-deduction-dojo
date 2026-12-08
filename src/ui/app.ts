import { tryParse } from '../logic/formula';
import { checkProof } from '../logic/checker';
import { type Level, type Mode, type GenOptions, type Problem, LEVELS, generate, parseProblemId, problemId } from '../logic/generator';
import { type Logic, type RuleId, RULES, countLines, numberProof, rulesFor } from '../logic/proof';
import { isCountermodel, sequentAtoms } from '../logic/semantics';
import { freshSeed } from '../logic/rng';
import {
  type Action,
  type EditorState,
  type Selection,
  accessibility,
  apply,
  currentPath,
  initialState,
  refKey,
  toggleRef,
} from './editorModel';
import { esc, evalTableHtml, fm, kripkeHtml, partsHtml, proofHtml, sequentHtml, trapHtml, truthTableHtml, valuationText } from './render';

type JudgePhase = 'ask' | 'counter' | 'prove' | 'done';

interface State {
  problem: Problem;
  editor: EditorState;
  history: EditorState[];
  selection: Selection;
  message: { kind: 'error' | 'info'; html: string } | null;
  lastAdded?: number;
  hint: number;
  showSolution: boolean;
  solved: boolean;
  judge: { phase: JudgePhase; answer?: boolean; correct?: boolean; valuation: Record<string, boolean>; counterResult?: boolean };
}

interface Stats {
  proved: number;
  judged: number;
  streak: number;
}

const $ = <T extends HTMLElement = HTMLElement>(sel: string) => document.querySelector<T>(sel)!;

/** localStorage が使えない環境 (サンドボックスなど) でも動くように */
function store(k: string, v: unknown): void {
  try {
    localStorage.setItem(k, JSON.stringify(v));
  } catch {
    /* 保存できなくても動作は続ける */
  }
}

const STATS_KEY = 'nd-dojo-stats-v1';
const PREFS_KEY = 'nd-dojo-prefs-v1';

function loadStats(): Stats {
  try {
    return { proved: 0, judged: 0, streak: 0, ...JSON.parse(localStorage.getItem(STATS_KEY) ?? '{}') };
  } catch {
    return { proved: 0, judged: 0, streak: 0 };
  }
}

function loadPrefs(): Omit<GenOptions, 'seed'> {
  try {
    const p = JSON.parse(localStorage.getItem(PREFS_KEY) ?? '{}');
    return {
      logic: p.logic === 'NK' ? 'NK' : 'NJ',
      level: [1, 2, 3].includes(p.level) ? p.level : 1,
      mode: p.mode === 'judge' ? 'judge' : 'prove',
    };
  } catch {
    return { logic: 'NJ', level: 1, mode: 'prove' };
  }
}

export class App {
  private st!: State;
  private stats = loadStats();

  start(): void {
    this.bindStatic();
    const fromHash = parseProblemId(decodeURIComponent(location.hash.slice(1)));
    this.load(fromHash ?? { ...loadPrefs(), seed: freshSeed() });
    window.addEventListener('hashchange', () => {
      const o = parseProblemId(decodeURIComponent(location.hash.slice(1)));
      if (o && problemId(o) !== problemId(this.st.problem.options)) this.load(o);
    });
  }

  // -------------------------------------------------------------------------
  // 問題の読み込み
  // -------------------------------------------------------------------------

  private load(opts: GenOptions): void {
    let problem: Problem;
    try {
      problem = generate(opts);
    } catch {
      problem = generate({ ...opts, seed: freshSeed() });
    }
    const id = problemId(problem.options);
    if (decodeURIComponent(location.hash.slice(1)) !== id) {
      try {
        history.replaceState(null, '', `#${id}`);
      } catch {
        location.hash = id;
      }
    }
    store(PREFS_KEY, { logic: opts.logic, level: opts.level, mode: opts.mode });
    const atoms = sequentAtoms(problem.sequent);
    this.st = {
      problem,
      editor: initialState(problem.sequent),
      history: [],
      selection: [],
      message: null,
      hint: 0,
      showSolution: false,
      solved: false,
      judge: { phase: 'ask', valuation: Object.fromEntries(atoms.map((a) => [a, true])) },
    };
    $<HTMLInputElement>('#formula').value = '';
    this.renderAll();
  }

  private newProblem(patch: Partial<GenOptions> = {}): void {
    const o = this.st.problem.options;
    this.load({ ...o, ...patch, seed: freshSeed() });
  }

  // -------------------------------------------------------------------------
  // 固定の要素へのイベント登録
  // -------------------------------------------------------------------------

  private bindStatic(): void {
    document.querySelectorAll<HTMLElement>('.seg').forEach((seg) => {
      seg.addEventListener('click', (e) => {
        const b = (e.target as HTMLElement).closest<HTMLButtonElement>('button[data-v]');
        if (!b) return;
        const v = b.dataset.v!;
        const group = seg.dataset.group;
        if (group === 'logic') this.newProblem({ logic: v as Logic });
        if (group === 'level') this.newProblem({ level: Number(v) as Level });
        if (group === 'mode') this.newProblem({ mode: v as Mode });
      });
    });
    $('#new-problem').addEventListener('click', () => this.newProblem());

    const input = $<HTMLInputElement>('#formula');
    input.addEventListener('input', () => this.renderPreview());
    input.addEventListener('keydown', (e) => {
      if (e.key === 'Enter') {
        e.preventDefault();
        this.act({ kind: 'assume' });
      }
    });
    $('#symbols').addEventListener('click', (e) => {
      const b = (e.target as HTMLElement).closest<HTMLButtonElement>('button[data-sym]');
      if (!b) return;
      const sym = b.dataset.sym!;
      const s = input.selectionStart ?? input.value.length;
      const t = input.selectionEnd ?? s;
      input.value = input.value.slice(0, s) + sym + input.value.slice(t);
      input.focus();
      input.setSelectionRange(s + sym.length, s + sym.length);
      this.renderPreview();
    });

    $('#assume').addEventListener('click', () => this.act({ kind: 'assume' }));
    $('#close').addEventListener('click', () => this.act({ kind: 'close' }));
    $('#close-assume').addEventListener('click', () => this.act({ kind: 'closeAndAssume' }));
    $('#rules').addEventListener('click', (e) => {
      const b = (e.target as HTMLElement).closest<HTMLButtonElement>('button[data-rule]');
      if (!b) return;
      this.act({ kind: 'rule', rule: b.dataset.rule as RuleId, variant: (b.dataset.variant as 'left' | 'right' | undefined) ?? undefined });
    });
    $('#undo').addEventListener('click', () => this.undo());
    $('#reset').addEventListener('click', () => {
      if (this.st.history.length === 0) return;
      this.st.history.push(this.st.editor);
      this.st.editor = initialState(this.st.problem.sequent);
      this.st.selection = [];
      this.st.message = { kind: 'info', html: '最初からやり直します (「1 手戻す」で元に戻せます)' };
      this.renderWork();
    });

    $('#proof').addEventListener('click', (e) => {
      const target = e.target as HTMLElement;
      const bar = target.closest<HTMLElement>('.bar.selectable');
      if (bar) {
        const [a, b] = bar.dataset.box!.split('-').map(Number);
        this.st.selection = toggleRef(this.st.selection, [a, b] as const);
        this.renderWork();
        return;
      }
      const row = target.closest<HTMLElement>('.row-line.selectable');
      if (row) {
        this.st.selection = toggleRef(this.st.selection, Number(row.dataset.line));
        this.renderWork();
      }
    });
    $('#refs').addEventListener('click', (e) => {
      const b = (e.target as HTMLElement).closest<HTMLButtonElement>('button[data-ref]');
      if (b) {
        this.st.selection = this.st.selection.filter((r) => refKey(r) !== b.dataset.ref);
        this.renderWork();
      } else if ((e.target as HTMLElement).closest('#clear-refs')) {
        this.st.selection = [];
        this.renderWork();
      }
    });

    // 動的に描画される部分のクリック
    document.body.addEventListener('click', (e) => {
      const el = (e.target as HTMLElement).closest<HTMLElement>('[data-act]');
      if (!el) return;
      const act = el.dataset.act!;
      if (act === 'hint') {
        this.st.hint = Math.min(this.st.hint + 1, 2);
        this.renderStatus();
      } else if (act === 'solution') {
        this.st.showSolution = !this.st.showSolution;
        this.renderSolution();
        this.renderStatus();
        if (this.st.showSolution) $('#solution').scrollIntoView({ behavior: 'smooth', block: 'start' });
      } else if (act === 'copy-link') {
        navigator.clipboard
          ?.writeText(location.href)
          .then(() => (el.textContent = 'コピーしました'))
          .catch(() => (el.textContent = 'コピーできませんでした'));
      } else if (act === 'judge-yes' || act === 'judge-no') {
        this.answerJudge(act === 'judge-yes');
      } else if (act === 'toggle-atom') {
        const a = el.dataset.atom!;
        this.st.judge.valuation[a] = !this.st.judge.valuation[a];
        this.st.judge.counterResult = undefined;
        this.renderJudge();
      } else if (act === 'check-counter') {
        this.checkCounter();
      } else if (act === 'start-proof') {
        this.st.judge.phase = 'prove';
        this.renderAll();
      } else if (act === 'next') {
        this.newProblem();
      }
    });

    $('#help').innerHTML = this.helpHtml();
  }

  // -------------------------------------------------------------------------
  // 証明の編集
  // -------------------------------------------------------------------------

  private act(action: Action): void {
    if (this.st.solved && this.isProving()) {
      this.st.message = { kind: 'info', html: '証明は完成しています。「新しい問題」で次へ進みましょう' };
      this.renderMessage();
      return;
    }
    const input = $<HTMLInputElement>('#formula');
    const { problem } = this.st;
    const res = apply(this.st.editor, problem.sequent, problem.options.logic, action, this.st.selection, input.value);
    if (!res.ok) {
      this.st.message = { kind: 'error', html: esc(res.error) };
      this.renderMessage();
      return;
    }
    const before = numberProof(this.st.editor.proof).lines.length;
    this.st.history.push(this.st.editor);
    this.st.editor = res.state;
    this.st.selection = [];
    const after = numberProof(res.state.proof).lines.length;
    this.st.lastAdded = after > before ? after : undefined;
    this.st.message = res.note ? { kind: 'info', html: esc(res.note) } : null;
    if (action.kind !== 'close') input.value = '';
    this.checkSolved();
    this.renderWork();
    this.renderPreview();
  }

  private undo(): void {
    const prev = this.st.history.pop();
    if (!prev) return;
    this.st.editor = prev;
    this.st.selection = [];
    this.st.lastAdded = undefined;
    this.st.message = null;
    this.st.solved = false;
    this.renderWork();
  }

  private checkSolved(): void {
    const { problem, editor } = this.st;
    const r = checkProof(editor.proof, problem.sequent, problem.options.logic);
    if (r.complete && editor.open === 0 && !this.st.solved) {
      this.st.solved = true;
      if (!this.st.showSolution && this.st.hint === 0) this.bump('proved', true);
      else this.bump('proved', false);
      if (problem.options.mode === 'judge') this.st.judge.phase = 'done';
    }
  }

  private bump(kind: 'proved' | 'judged', clean: boolean): void {
    this.stats[kind]++;
    this.stats.streak = clean ? this.stats.streak + 1 : 0;
    store(STATS_KEY, this.stats);
    this.renderStats();
  }

  private isProving(): boolean {
    const { problem, judge } = this.st;
    return problem.options.mode === 'prove' || judge.phase === 'prove' || (judge.phase === 'done' && problem.certificate.provable && judge.answer !== undefined);
  }

  // -------------------------------------------------------------------------
  // 判定モード
  // -------------------------------------------------------------------------

  private answerJudge(saysProvable: boolean): void {
    const { problem, judge } = this.st;
    if (judge.phase !== 'ask') return;
    const truth = problem.certificate.provable;
    judge.answer = saysProvable;
    judge.correct = saysProvable === truth;
    if (truth) {
      judge.phase = 'prove';
      if (judge.correct) this.st.message = { kind: 'info', html: '正解です。実際に証明を完成させましょう' };
    } else if (judge.correct && problem.certificate.countermodel) {
      judge.phase = 'counter';
    } else {
      judge.phase = 'done';
    }
    if (judge.correct && (truth || !problem.certificate.countermodel)) this.bump('judged', true);
    if (!judge.correct) this.bump('judged', false);
    this.renderAll();
  }

  private checkCounter(): void {
    const { problem, judge } = this.st;
    const ok = isCountermodel(problem.sequent, judge.valuation);
    judge.counterResult = ok;
    if (ok) {
      judge.phase = 'done';
      this.bump('judged', true);
    }
    this.renderAll();
  }

  // -------------------------------------------------------------------------
  // 描画
  // -------------------------------------------------------------------------

  private renderAll(): void {
    this.renderControls();
    this.renderStats();
    this.renderProblem();
    this.renderJudge();
    this.renderWork();
    this.renderSolution();
    this.renderCertificate();
    this.renderPreview();
  }

  private renderControls(): void {
    const o = this.st.problem.options;
    const cur: Record<string, string> = { logic: o.logic, level: String(o.level), mode: o.mode };
    document.querySelectorAll<HTMLElement>('.seg').forEach((seg) => {
      seg.querySelectorAll<HTMLButtonElement>('button').forEach((b) => b.setAttribute('aria-pressed', String(cur[seg.dataset.group!] === b.dataset.v)));
    });
  }

  private renderStats(): void {
    const s = this.stats;
    $('#stats').innerHTML = `<span>証明 <b>${s.proved}</b></span><span>判定 <b>${s.judged}</b></span><span>連続正解 <b>${s.streak}</b></span>`;
  }

  private renderProblem(): void {
    const p = this.st.problem;
    const o = p.options;
    const logicName = o.logic === 'NJ' ? 'NJ (直観主義)' : 'NK (古典)';
    const q =
      o.mode === 'prove'
        ? `${logicName} で、前提から結論を導く証明を完成させてください。`
        : `この推論は ${logicName} で証明できるでしょうか。`;
    const badges = [
      `<span class="badge">${esc(logicName)}</span>`,
      `<span class="badge">${LEVELS[o.level].name}</span>`,
      `<span class="badge">${o.mode === 'prove' ? '証明' : '成否の判定'}</span>`,
    ];
    if (o.mode === 'prove' && p.certificate.needsClassical) badges.push('<span class="badge accent" title="直観主義 (NJ) では証明できない">古典的な推論が必要</span>');
    if (p.sequent.premises.length === 0) badges.push('<span class="badge">前提なし (定理)</span>');
    $('#problem').innerHTML = `
      <div class="problem-top">
        <div class="badges">${badges.join('')}</div>
        <div class="problem-id">問題 ID: ${esc(problemId(o))}<button type="button" class="ghost" data-act="copy-link">リンクをコピー</button></div>
      </div>
      ${sequentHtml(p.sequent)}
      <p class="problem-q">${q}</p>
      ${partsHtml(p)}`;
  }

  private renderJudge(): void {
    const el = $('#judge');
    const { problem, judge } = this.st;
    if (problem.options.mode !== 'judge') {
      el.hidden = true;
      return;
    }
    el.hidden = false;
    const cert = problem.certificate;
    const logic = problem.options.logic;
    if (judge.phase === 'ask') {
      el.innerHTML = `<p class="judge-q">あなたの判定は？</p>
        <div class="judge-buttons">
          <button type="button" class="accent" data-act="judge-yes">証明できる</button>
          <button type="button" data-act="judge-no">証明できない</button>
        </div>`;
      return;
    }
    const parts: string[] = [];
    if (judge.correct) {
      parts.push(`<div class="verdict ok">正解: この推論は ${logic} で証明${cert.provable ? 'できます' : 'できません'}。</div>`);
    } else {
      parts.push(`<div class="verdict bad">不正解: 実はこの推論は ${logic} で証明${cert.provable ? 'できます' : 'できません'}。</div>`);
    }

    if (!cert.provable) {
      if (cert.countermodel) {
        if (judge.phase === 'counter') {
          const atoms = sequentAtoms(problem.sequent);
          parts.push(`<p>では、それを示す<b>反例</b> (前提がすべて真で、結論が偽になる真理値の割り当て) を作ってください。クリックで T/F を切り替えます。</p>
            <div class="valuation">${atoms
              .map((a) => {
                const v = judge.valuation[a];
                return `<button type="button" class="${v ? 't' : 'f'}" data-act="toggle-atom" data-atom="${esc(a)}">${esc(a)} = ${v ? 'T' : 'F'}</button>`;
              })
              .join('')}</div>
            ${evalTableHtml(problem.sequent, judge.valuation)}
            <div class="row"><button type="button" class="accent" data-act="check-counter">この割り当てで確かめる</button></div>`);
          if (judge.counterResult === false) parts.push('<div class="verdict bad">前提がすべて真で結論が偽、にはなっていません。割り当てを変えてみましょう。</div>');
        } else {
          if (judge.counterResult) {
            parts.push(`<div class="verdict ok">反例として正しい割り当てです。お見事！</div>
              <p>あなたの反例: <b>${valuationText(judge.valuation)}</b> のとき、前提はすべて真で結論は偽です。</p>${evalTableHtml(problem.sequent, judge.valuation)}`);
          } else {
            parts.push(`<p>反例の一つ: <b>${valuationText(cert.countermodel)}</b> のとき、前提はすべて真で結論は偽です。</p>${evalTableHtml(problem.sequent, cert.countermodel)}`);
          }
        }
      } else if (cert.kripke) {
        parts.push(`<p>この推論は<b>古典論理では正しい</b> (真理値表では反例がない) のですが、直観主義論理 NJ では証明できません。
          次のクリプキモデルの根 w0 では、前提はすべて成り立つのに結論は成り立ちません。</p>${kripkeHtml(cert.kripke)}`);
      }
      parts.push(trapHtml(problem));
    } else if (judge.phase === 'prove' || judge.phase === 'done') {
      parts.push('<p>下のエディタで証明を完成させましょう (模範解答も見られます)。</p>');
    }
    if (judge.phase === 'done' && !cert.provable) parts.push('<div class="row"><button type="button" class="primary" data-act="next">次の問題へ</button></div>');
    el.innerHTML = parts.join('');
  }

  private renderWork(): void {
    const show = this.isProving();
    $('#work').hidden = !show;
    if (!show) return;
    const { editor, problem, selection } = this.st;
    const access = accessibility(editor);
    $('#proof').innerHTML = proofHtml(editor.proof, {
      interactive: this.st.solved ? undefined : { selection, access, openPath: currentPath(editor) },
      goal: problem.sequent.conclusion,
      highlight: this.st.lastAdded,
    });
    // 参照
    const refs = selection.length
      ? selection
          .map((r) => {
            const k = refKey(r);
            const label = typeof r === 'number' ? `行 ${r}` : `箱 ${r[0]}–${r[1]}`;
            return `<span class="ref-chip">${label}<button type="button" data-ref="${k}" aria-label="${label} を外す">×</button></span>`;
          })
          .join('') + '<button type="button" class="ghost" id="clear-refs">すべて外す</button>'
      : '<span class="muted">左の証明の行や箱をクリックして選びます</span>';
    $('#refs').innerHTML = refs;
    // 規則ボタン
    const buttons: string[] = [];
    for (const r of rulesFor(problem.options.logic)) {
      if (r.id === 'premise' || r.id === 'assume') continue;
      const mk = (variant: string | null, sym: string, name: string) =>
        `<button type="button" data-rule="${r.id}" ${variant ? `data-variant="${variant}"` : ''} class="${r.classical ? 'classical' : ''}" title="${esc(r.name)}: ${esc(r.description)}"><span class="sym">${esc(sym)}</span><span class="nm">${esc(name)}</span></button>`;
      if (r.id === 'andE') {
        buttons.push(mk('left', '∧E 左', 'A∧B ⇒ A'), mk('right', '∧E 右', 'A∧B ⇒ B'));
      } else buttons.push(mk(null, r.label, r.name.replace(/ \(.*\)$/, '')));
    }
    $('#rules').innerHTML = buttons.join('');
    $<HTMLButtonElement>('#close').disabled = editor.open === 0;
    $<HTMLButtonElement>('#close-assume').disabled = editor.open === 0;
    $<HTMLButtonElement>('#undo').disabled = this.st.history.length === 0;
    $<HTMLButtonElement>('#reset').disabled = this.st.history.length === 0;
    $('#editor').toggleAttribute('inert', this.st.solved);
    $('#editor').style.opacity = this.st.solved ? '0.5' : '';
    this.renderMessage();
    this.renderStatus();
  }

  private renderMessage(): void {
    const m = this.st.message;
    $('#message').innerHTML = m ? `<div class="${m.kind}">${m.html}</div>` : '';
  }

  private renderPreview(): void {
    const v = $<HTMLInputElement>('#formula').value;
    const el = $('#preview');
    if (!v.trim()) {
      el.innerHTML = '記号は ~ & | -> でも入力できます。Enter で「仮定を置く」';
      return;
    }
    const r = tryParse(v);
    el.innerHTML = r.ok ? `読み取り: <span class="ok">${fm(r.formula)}</span>` : `<span class="err">${esc(r.error)}</span>`;
  }

  private renderStatus(): void {
    const { problem, editor, solved, hint } = this.st;
    const el = $('#status');
    const proof = problem.certificate.proof!;
    const parts: string[] = [];
    if (solved) {
      const n = numberProof(editor.proof).lines.length;
      parts.push(`<div class="done">🎉 証明完成！ 検査カーネルがすべての行 (${n} 行) を確認しました。模範解答は ${countLines(proof)} 行です。</div>`);
      parts.push(`<div class="status-actions"><button type="button" class="primary" data-act="next">次の問題へ</button>
        <button type="button" data-act="solution">${this.st.showSolution ? '模範解答を隠す' : '模範解答と比べる'}</button></div>`);
    } else {
      const open = editor.open > 0 ? ` (開いている箱が ${editor.open} 個あります)` : '';
      parts.push(`<div class="goal-line">目標: 最も外側の行で <b>${fm(problem.sequent.conclusion)}</b> を導く${open}</div>`);
      parts.push(`<div class="status-actions">
        <button type="button" data-act="hint" ${hint >= 2 ? 'disabled' : ''}>ヒント${hint ? ` (${hint}/2)` : ''}</button>
        <button type="button" class="ghost" data-act="solution">${this.st.showSolution ? '模範解答を隠す' : '模範解答を見る'}</button></div>`);
      if (hint >= 1) parts.push(`<div class="hint-box">${this.hintText()}</div>`);
      if (hint >= 2)
        parts.push(`<div class="hint-box">模範解答の<b>最も外側の行だけ</b> (箱の中身は省略):<div class="proof static">${proofHtml(proof, { onlyTopLevel: true })}</div></div>`);
    }
    el.innerHTML = parts.join('');
  }

  private hintText(): string {
    const { problem } = this.st;
    const c = problem.sequent.conclusion;
    const proof = problem.certificate.proof!;
    const { lines } = numberProof(proof);
    const last = lines[lines.length - 1].line;
    const shape: Record<string, string> = {
      imp: `結論は「${fm(c)}」という含意です。→I を使うなら、前件を仮定する箱を開き、その中で後件を導きます。`,
      not: `結論は否定「${fm(c)}」です。¬I を使うなら、否定の中身を仮定して ⊥ (矛盾) を導きます。`,
      and: `結論は連言です。左右をそれぞれ導いてから ∧I でまとめられます。`,
      or: `結論は選言です。どちらか片方を導いて ∨I を使うか、前提の選言で場合分け (∨E) します。`,
      atom: `結論は原子式です。前提を除去規則 (→E・∧E・∨E など) で分解して取り出しましょう。`,
      bot: `結論は ⊥ です。ある式 A と ¬A の両方を導いて ¬E を使います。`,
    };
    const rule = RULES[last.rule];
    let s = shape[c.k] ?? '';
    s += ` 模範解答では、最後に <b>${esc(rule.label)} (${esc(rule.name)})</b> を使っています。`;
    if (problem.certificate.needsClassical) s += ' この問題は直観主義では証明できないので、背理法 (RAA) などの古典的な規則がどこかで必要です。';
    return s;
  }

  private renderSolution(): void {
    const el = $('#solution');
    const { problem, showSolution } = this.st;
    const proof = problem.certificate.proof;
    if (!showSolution || !proof) {
      el.hidden = true;
      return;
    }
    el.hidden = false;
    el.innerHTML = `<div class="card-head"><h2>模範解答 (${countLines(proof)} 行)</h2><span class="badge ok">検査カーネルで検査済み</span></div>
      <p class="proof-help">自動証明器が見つけた証明です。別の正しい証明も同じように受理されます。</p>
      <div class="proof static">${proofHtml(proof, { goal: problem.sequent.conclusion })}</div>`;
  }

  private renderCertificate(): void {
    const el = $('#certificate');
    const { problem, judge } = this.st;
    const c = problem.certificate;
    const logic = problem.options.logic;
    if (problem.options.mode === 'judge' && judge.phase === 'ask') {
      el.innerHTML = `<h2>判定の根拠</h2><p class="cert-hidden">この問題の成否はすでに決定手続きで確定しています。回答すると根拠を表示します。</p>`;
      return;
    }
    const items: string[] = [];
    const tt = c.truthTable;
    const atoms = sequentAtoms(problem.sequent);
    items.push(
      `<li><span class="mark">✓</span><div><b>真理値表 (古典論理の意味論)</b>: 原子 ${atoms.length} 個 → ${2 ** atoms.length} 通りの割り当てを全数検査。${
        tt.valid ? '前提がすべて真になる行では、結論も必ず真 (恒真的帰結)。' : `反例あり: ${valuationText(c.countermodel!)}。`
      }<div class="desc">有限個の行を調べるだけなので必ず終わり、結果は一つに定まります。</div></div></li>`,
    );
    items.push(
      `<li><span class="mark">✓</span><div><b>証明探索 G4ip (直観主義)</b>: NJ で証明${c.provableNJ ? 'できる' : 'できない'}。探索 ${c.searchCalls} ステップで終了。
      <div class="desc">Dyckhoff の縮約なしシーケント計算 G4ip は、各規則で式の重みが必ず減るので停止が保証されています。探索が失敗した場合、それは「証明が存在しない」ことの証明になります。</div></div></li>`,
    );
    items.push(
      `<li><span class="mark">✓</span><div><b>古典論理 NK</b>: 証明${c.provableNK ? 'できる' : 'できない'}。
      <div class="desc">Glivenko の定理 (Γ ⊢<sub>NK</sub> φ ⇔ Γ, ¬φ ⊢<sub>NJ</sub> ⊥) で G4ip に帰着。真理値表の結果と一致することを、健全性・完全性定理にもとづいて照合済み。</div></div></li>`,
    );
    if (c.proof) {
      items.push(
        `<li><span class="mark">✓</span><div><b>模範解答の検査</b>: 自動構成した ${countLines(c.proof)} 行の証明を、証明探索とは独立した検査カーネルで 1 行ずつ検査して合格。</div></li>`,
      );
    }
    if (c.kripke) {
      items.push(`<li><span class="mark">✓</span><div><b>クリプキ反例</b>: 根 w0 で前提がすべて成り立ち、結論が成り立たないモデルを構成して検査済み。${kripkeHtml(c.kripke)}</div></li>`);
    }
    const verdict = c.provable ? `${logic} で証明できる` : `${logic} で証明できない`;
    el.innerHTML = `<h2>判定の根拠: この問題は「${verdict}」と確定しています</h2>
      <ul class="cert-list">${items.join('')}</ul>
      <details class="parts"><summary>真理値表を見る</summary>${truthTableHtml(problem.sequent) || '<p>原子が多いため省略します。</p>'}</details>`;
  }

  private helpHtml(): string {
    const rows = rulesFor('NK')
      .map((r) => `<span class="sym ${r.classical ? 'classical' : ''}">${esc(r.label)}</span><span>${esc(r.name)}${r.classical ? ' (NK のみ)' : ''}</span><span>${esc(r.description)}</span>`)
      .join('');
    return `
      <ol>
        <li>前提はあらかじめ証明の先頭に書かれています。</li>
        <li>使いたい行 (または箱) をクリックして参照に選び、規則のボタンを押すと、新しい行が追加されます。結論の式はふつう自動で求まります。∨I・⊥E・排中律では入力欄に導きたい式を書いてください。</li>
        <li>→I・¬I・背理法のために仮定を置くときは、入力欄に式を書いて「仮定を置く」を押します (Enter でも可)。新しい箱 (サブ証明) が開きます。</li>
        <li>箱を使う規則 (→I・¬I・RAA・∨E) を押すと、開いている箱は自動で閉じられて参照されます。∨E の 2 つ目の場合を始めるときは「閉じて次の仮定」が便利です。</li>
        <li>追加しようとした行が規則に合わないときは、検査カーネルが理由を表示し、行は追加されません。</li>
        <li>最も外側 (どの箱にも入っていない位置) で結論が導かれたら完成です。</li>
      </ol>
      <p>入力できる記号: ¬ (~, !)、∧ (&, /\\)、∨ (|, \\/)、→ (->, =>)、⊥ (bot, _|_)。∧ は ∨ より強く結合し、→ は右結合です。</p>
      <div class="help-grid">${rows}</div>`;
  }
}


