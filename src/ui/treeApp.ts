import { type Formula, equals, key, show, tryParse } from '../logic/formula';
import { type GenOptions, type Level, type Problem, LEVELS, generate, parseProblemId, problemId } from '../logic/generator';
import type { Logic } from '../logic/proof';
import { sequentAtoms } from '../logic/semantics';
import { freshSeed } from '../logic/rng';
import {
  type Judgment,
  type TreeNode,
  type TreeRule,
  HintBook,
  TREE_RULES,
  applyRule,
  checkTree,
  countNodes,
  decide,
  judgmentKey,
  openNode,
  preorder,
  sampleTree,
  treeRulesFor,
} from '../logic/tree';
import { esc, fm, judgmentHtml, partsHtml, schemaHtml, treeHtml, truthTableHtml } from './render';

type Path = readonly number[];

interface State {
  problem: Problem;
  root: Judgment;
  tree: TreeNode;
  history: TreeNode[];
  selected: Path | null;
  pending: TreeRule | null;
  message: { kind: 'error' | 'info' | 'hint'; html: string } | null;
  fresh: Set<string>;
  solved: boolean;
  /** ヒントやお手本を使ったか (連続正解の判定用) */
  helped: boolean;
  sample: { tree: TreeNode; order: TreeNode[]; step: number; timer?: number; fit?: number } | null;
}

interface Stats {
  solved: number;
  streak: number;
  best: number;
}

const $ = <T extends HTMLElement = HTMLElement>(sel: string) => document.querySelector<T>(sel)!;

function store(k: string, v: unknown): void {
  try {
    localStorage.setItem(k, JSON.stringify(v));
  } catch {
    /* 保存できなくても動作は続ける */
  }
}
function load<T>(k: string, fallback: T): T {
  try {
    return { ...fallback, ...JSON.parse(localStorage.getItem(k) ?? '{}') };
  } catch {
    return fallback;
  }
}

const STATS_KEY = 'nd-dojo-tree-stats-v1';
const PREFS_KEY = 'nd-dojo-tree-prefs-v1';

// ---- 木の操作 (不変) --------------------------------------------------------

function nodeAt(t: TreeNode, p: Path): TreeNode {
  return p.reduce((n, i) => n.children[i], t);
}

function replaceAt(t: TreeNode, p: Path, n: TreeNode): TreeNode {
  if (p.length === 0) return n;
  const [i, ...rest] = p;
  return { ...t, children: t.children.map((c, k) => (k === i ? replaceAt(c, rest, n) : c)) };
}

function openPaths(t: TreeNode, p: number[] = [], acc: number[][] = []): number[][] {
  if (!t.rule) acc.push(p);
  t.children.forEach((c, i) => openPaths(c, [...p, i], acc));
  return acc;
}

const pkey = (p: Path) => p.join('.');

/** 式の部分式をすべて集める */
function subformulas(f: Formula, acc: Map<string, Formula>): Map<string, Formula> {
  acc.set(key(f), f);
  if (f.k === 'not') subformulas(f.a, acc);
  else if (f.k === 'and' || f.k === 'or' || f.k === 'imp') {
    subformulas(f.a, acc);
    subformulas(f.b, acc);
  }
  return acc;
}

/** 規則に必要な式の候補 (Γ と目標の部分式から) */
function candidates(j: Judgment, rule: TreeRule): Formula[] {
  const subs = new Map<string, Formula>();
  j.ctx.forEach((f) => subformulas(f, subs));
  subformulas(j.goal, subs);
  const all = [...subs.values()];
  const g = j.goal;
  // 重複を除く (Γ に直接ある式に関係するものが先に来るよう、呼び出し側で並べてある)
  const pick = (fs: Formula[]) => [...new Map(fs.map((f) => [key(f), f] as const)).values()];
  switch (rule) {
    case 'andE1':
      return pick(all.flatMap((f) => (f.k === 'and' && equals(f.a, g) ? [f.b] : [])));
    case 'andE2':
      return pick(all.flatMap((f) => (f.k === 'and' && equals(f.b, g) ? [f.a] : [])));
    case 'orE':
      return pick([...j.ctx.filter((f) => f.k === 'or'), ...all.filter((f) => f.k === 'or')]);
    case 'impE':
      return pick([...j.ctx, ...all].flatMap((f) => (f.k === 'imp' && equals(f.b, g) ? [f.a] : [])));
    case 'notE':
      return pick([...j.ctx, ...all].flatMap((f) => (f.k === 'not' ? [f.a] : [])));
    default:
      return [];
  }
}

export class TreeApp {
  private st!: State;
  private stats = load<Stats>(STATS_KEY, { solved: 0, streak: 0, best: 0 });
  private scale = 1;
  /** 利用者が拡大縮小するまでは、木が枠からはみ出したら自動で縮める */
  private autoFit = true;
  private abbreviate = true;
  private decideCache = new Map<string, boolean>();
  private hints!: HintBook;

  start(): void {
    this.bind();
    const fromHash = parseProblemId(decodeURIComponent(location.hash.slice(1)));
    const prefs = load<{ logic: Logic; level: Level }>(PREFS_KEY, { logic: 'NK', level: 1 });
    this.loadProblem(fromHash ?? { logic: prefs.logic, level: prefs.level, mode: 'prove', seed: freshSeed() });
    window.addEventListener('hashchange', () => {
      const o = parseProblemId(decodeURIComponent(location.hash.slice(1)));
      if (o && problemId(o) !== problemId(this.st.problem.options)) this.loadProblem(o);
    });
  }

  // ---- 問題 -------------------------------------------------------------

  private loadProblem(o: GenOptions): void {
    const opts: GenOptions = { ...o, mode: 'prove' };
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
    store(PREFS_KEY, { logic: opts.logic, level: opts.level });
    if (this.st?.sample?.timer) clearInterval(this.st.sample.timer);
    const root: Judgment = { ctx: problem.sequent.premises, goal: problem.sequent.conclusion };
    this.decideCache.clear();
    this.hints = new HintBook(opts.logic);
    this.st = {
      problem,
      root,
      tree: openNode(root),
      history: [],
      selected: [],
      pending: null,
      message: null,
      fresh: new Set(),
      solved: false,
      helped: false,
      sample: null,
    };
    this.renderAll();
  }

  private next(patch: Partial<GenOptions> = {}): void {
    this.loadProblem({ ...this.st.problem.options, ...patch, seed: freshSeed() });
    $('#tree').scrollIntoView({ block: 'nearest' });
  }

  private get logic(): Logic {
    return this.st.problem.options.logic;
  }

  private provable(j: Judgment): boolean {
    const k = this.logic + '|' + judgmentKey(j);
    let v = this.decideCache.get(k);
    if (v === undefined) {
      v = decide(j, this.logic);
      this.decideCache.set(k, v);
    }
    return v;
  }

  // ---- イベント ---------------------------------------------------------

  private bind(): void {
    document.querySelectorAll<HTMLElement>('.seg').forEach((seg) =>
      seg.addEventListener('click', (e) => {
        const b = (e.target as HTMLElement).closest<HTMLButtonElement>('button[data-v]');
        if (!b) return;
        if (seg.dataset.group === 'logic') this.next({ logic: b.dataset.v as Logic });
        if (seg.dataset.group === 'level') this.next({ level: Number(b.dataset.v) as Level });
      }),
    );
    $('#next-problem').addEventListener('click', () => this.next());
    $('#undo').addEventListener('click', () => this.undo());
    $('#reset').addEventListener('click', () => {
      if (!this.st.tree.rule) return;
      this.commit(openNode(this.st.root), [], '最初からやり直します (「1 手戻す」で戻せます)');
    });
    $('#zoom-in').addEventListener('click', () => this.zoom(1.12));
    $('#zoom-out').addEventListener('click', () => this.zoom(1 / 1.12));
    $('#zoom-fit').addEventListener('click', () => {
      this.autoFit = true;
      this.fitMain();
    });
    $<HTMLInputElement>('#abbrev').addEventListener('change', (e) => {
      this.abbreviate = (e.target as HTMLInputElement).checked;
      if (this.st.sample) this.st.sample.fit = undefined;
      this.renderTree();
      this.renderPanel();
      this.renderSample();
    });

    $('#tree').addEventListener('click', (e) => {
      const el = (e.target as HTMLElement).closest<HTMLElement>('[data-path]');
      if (el) this.select(el.dataset.path!);
    });
    $('#tree').addEventListener('keydown', (e) => {
      const el = (e.target as HTMLElement).closest<HTMLElement>('[data-path]');
      if (el && (e.key === 'Enter' || e.key === ' ')) {
        e.preventDefault();
        this.select(el.dataset.path!);
      }
    });
    $('#rules').addEventListener('click', (e) => {
      const b = (e.target as HTMLElement).closest<HTMLButtonElement>('button[data-rule]');
      if (b) this.chooseRule(b.dataset.rule as TreeRule);
    });
    $('#arg-box').addEventListener('click', (e) => {
      const c = (e.target as HTMLElement).closest<HTMLButtonElement>('button[data-cand]');
      if (c) {
        const r = tryParse(c.dataset.cand!);
        if (r.ok) this.applySelected(this.st.pending!, r.formula);
        return;
      }
      if ((e.target as HTMLElement).closest('#arg-ok')) this.submitArg();
      if ((e.target as HTMLElement).closest('#arg-cancel')) {
        this.st.pending = null;
        this.renderPanel();
      }
    });
    $('#arg-box').addEventListener('keydown', (e) => {
      if ((e.target as HTMLElement).id === 'arg-input' && e.key === 'Enter') {
        e.preventDefault();
        this.submitArg();
      }
    });
    $('#arg-box').addEventListener('input', (e) => {
      if ((e.target as HTMLElement).id !== 'arg-input') return;
      const v = (e.target as HTMLInputElement).value;
      const r = tryParse(v);
      $('#arg-preview').innerHTML = !v.trim() ? '' : r.ok ? `読み取り: <span class="ok">${fm(r.formula)}</span>` : `<span class="err">${esc(r.error)}</span>`;
    });
    $('#goal-box').addEventListener('click', (e) => {
      if ((e.target as HTMLElement).closest('#retract')) this.retract();
    });
    $('#hint').addEventListener('click', () => this.hint());
    $('#show-sample').addEventListener('click', () => this.openSample());
    $('#sample').addEventListener('click', (e) => {
      const b = (e.target as HTMLElement).closest<HTMLButtonElement>('button[data-sample]');
      if (b) this.sampleControl(b.dataset.sample!);
    });
    document.body.addEventListener('click', (e) => {
      const el = (e.target as HTMLElement).closest<HTMLElement>('[data-act]');
      if (!el) return;
      if (el.dataset.act === 'next') this.next();
      if (el.dataset.act === 'copy-link') {
        navigator.clipboard
          ?.writeText(location.href)
          .then(() => (el.textContent = 'コピーしました'))
          .catch(() => (el.textContent = 'コピーできませんでした'));
      }
    });
    document.addEventListener('keydown', (e) => {
      const t = e.target as HTMLElement;
      if (t.tagName === 'INPUT' || e.metaKey || e.ctrlKey || e.altKey) return;
      if (e.key === 'n' || e.key === 'N') this.next();
      if (e.key === 'z' || e.key === 'Z') this.undo();
    });
    $('#help').innerHTML = `<p>どの規則も、下の判断 (結論) を示すために、上の判断を示せばよい、という形をしています。木は下から上へ伸ばします。</p>
      <div class="schemas">${treeRulesFor('NK').map(schemaHtml).join('')}</div>
      <p class="muted">記号は ⇒ (-> や → でも可)、∧ (&)、∨ (|)、¬ (~)、⊥ (bot) で入力できます。∧ は ∨ より強く結合し、⇒ は右結合です。</p>`;
  }

  /** 木が枠に収まるように縮小率を決める (等倍より大きくはしない) */
  private fitScale(scroller: HTMLElement): number {
    const tree = scroller.querySelector<HTMLElement>('.tree');
    if (!tree) return 1;
    scroller.style.setProperty('--tree-scale', '1');
    const natural = tree.scrollWidth;
    const avail = scroller.clientWidth - 24;
    return natural > avail ? Math.max(0.45, avail / natural) : 1;
  }

  private fitMain(): void {
    this.scale = this.fitScale($('#tree'));
    $('#tree').style.setProperty('--tree-scale', String(this.scale));
  }

  private zoom(f: number): void {
    this.autoFit = false;
    this.scale = Math.min(1.8, Math.max(0.45, this.scale * f));
    $('#tree').style.setProperty('--tree-scale', String(this.scale));
  }

  private select(pk: string): void {
    if (this.st.solved) return;
    this.st.selected = pk === '' ? [] : pk.split('.').map(Number);
    this.st.pending = null;
    this.st.message = null;
    this.renderTree();
    this.renderPanel();
  }

  private chooseRule(rule: TreeRule): void {
    const sel = this.st.selected;
    if (!sel || this.st.solved) return;
    const node = nodeAt(this.st.tree, sel);
    if (node.rule) {
      this.st.message = { kind: 'error', html: 'この判断にはもう規則を当ててあります。取り消すなら「この規則を取り消す」を押してください' };
      this.renderPanel();
      return;
    }
    if (TREE_RULES[rule].arg) {
      this.st.pending = rule;
      this.st.message = null;
      this.renderPanel();
      (($('#arg-box').querySelector('button[data-cand]') as HTMLElement | null) ?? $('#arg-input')).focus({ preventScroll: true });
      return;
    }
    this.applySelected(rule);
  }

  private submitArg(): void {
    const v = $<HTMLInputElement>('#arg-input').value;
    const r = tryParse(v);
    if (!r.ok) {
      this.st.message = { kind: 'error', html: v.trim() ? `式を読めません: ${esc(r.error)}` : '式を入力してください' };
      this.renderMessage();
      return;
    }
    this.applySelected(this.st.pending!, r.formula);
  }

  private applySelected(rule: TreeRule, arg?: Formula): void {
    const sel = this.st.selected!;
    const node = nodeAt(this.st.tree, sel);
    const above = applyRule(node.j, rule, this.logic, arg);
    if (typeof above === 'string') {
      this.st.message = { kind: 'error', html: esc(above) };
      this.renderPanel();
      return;
    }
    const replaced: TreeNode = { j: node.j, rule, arg, children: above.map(openNode) };
    const tree = replaceAt(this.st.tree, sel, replaced);
    // 新しい目標のうち、証明できないと確定したものがあれば知らせる
    const deadKids = above.filter((j) => !this.provable(j));
    let note: string | undefined;
    if (deadKids.length) {
      note = `注意: この規則で生まれた目標 ${deadKids.map((j) => `<b>${judgmentHtml(j, this.st.problem.sequent.premises, this.abbreviate)}</b>`).join('、')} は証明できません (G4ip で確定)。別の規則を試すなら「1 手戻す」。`;
    }
    this.commit(tree, sel, note, deadKids.length ? 'error' : 'info');
    this.st.fresh = new Set([pkey(sel), ...above.map((_, i) => pkey([...sel, i]))]);
    this.renderTree();
  }

  private commit(tree: TreeNode, around: Path, note?: string, kind: 'error' | 'info' = 'info'): void {
    this.st.history.push(this.st.tree);
    this.st.tree = tree;
    this.st.pending = null;
    this.st.message = note ? { kind, html: note } : null;
    this.st.fresh = new Set();
    // 次の目標: 今の節点より上の未定の目標を優先し、なければ全体で最初のもの
    const opens = openPaths(tree);
    const inside = opens.find((p) => pkey(p).startsWith(pkey(around)) && p.length >= around.length);
    this.st.selected = inside ?? opens[0] ?? null;
    this.checkSolved();
    this.renderAll();
  }

  private undo(): void {
    const prev = this.st.history.pop();
    if (!prev) return;
    this.st.tree = prev;
    this.st.solved = false;
    this.st.pending = null;
    this.st.message = null;
    this.st.fresh = new Set();
    this.st.selected = openPaths(prev)[0] ?? null;
    this.renderAll();
  }

  private retract(): void {
    const sel = this.st.selected;
    if (!sel) return;
    const node = nodeAt(this.st.tree, sel);
    if (!node.rule) return;
    this.commit(replaceAt(this.st.tree, sel, openNode(node.j)), sel, 'この判断から上を取り消しました');
  }

  private checkSolved(): void {
    const c = checkTree(this.st.tree, this.st.root, this.logic);
    if (c.complete && !this.st.solved) {
      this.st.solved = true;
      this.stats.solved++;
      this.stats.streak = this.st.helped ? 0 : this.stats.streak + 1;
      this.stats.best = Math.max(this.stats.best, this.stats.streak);
      store(STATS_KEY, this.stats);
    }
  }

  private hint(): void {
    const sel = this.st.selected;
    if (!sel || this.st.solved) return;
    const node = nodeAt(this.st.tree, sel);
    if (node.rule) {
      this.st.message = { kind: 'hint', html: '未定の目標 (?) を選んでからヒントを押してください' };
      this.renderMessage();
      return;
    }
    this.st.helped = true;
    const t = this.hints.for(node.j);
    if (!t) {
      this.st.message = {
        kind: 'error',
        html: 'この目標は証明できません (G4ip の探索が尽きたので確定)。下のほうの規則の選び方を変える必要があります。「1 手戻す」で戻りましょう。',
      };
    } else {
      const info = TREE_RULES[t.rule!];
      const arg = t.arg ? `。${esc(info.arg ?? '')}には <b>${fm(t.arg)}</b> を選びます` : '';
      const extra = t.rule === 'PbC' ? ' (結論の否定を仮定に加えて ⊥ を目指します)' : '';
      this.st.message = { kind: 'hint', html: `この目標には <b>(${esc(info.label)}) ${esc(info.name)}</b> が使えます${arg}${extra}。` };
    }
    this.renderMessage();
  }

  // ---- お手本の再生 -----------------------------------------------------

  private openSample(): void {
    if (this.st.sample) {
      this.sampleControl('close');
      return;
    }
    const tree = sampleTree(this.st.root, this.logic)!;
    this.st.helped = true;
    this.st.sample = { tree, order: preorder(tree).filter((n) => n.rule), step: 0 };
    this.renderSample();
    $('#sample').scrollIntoView({ behavior: 'smooth', block: 'start' });
  }

  private sampleControl(cmd: string): void {
    const s = this.st.sample;
    if (!s) return;
    const stop = () => {
      if (s.timer) clearInterval(s.timer);
      s.timer = undefined;
    };
    if (cmd === 'close') {
      stop();
      this.st.sample = null;
    } else if (cmd === 'first') s.step = 0;
    else if (cmd === 'prev') s.step = Math.max(0, s.step - 1);
    else if (cmd === 'next') s.step = Math.min(s.order.length, s.step + 1);
    else if (cmd === 'last') s.step = s.order.length;
    else if (cmd === 'play') {
      if (s.timer) stop();
      else {
        if (s.step >= s.order.length) s.step = 0;
        s.timer = window.setInterval(() => {
          s.step++;
          if (s.step >= s.order.length) stop();
          this.renderSample();
        }, 900);
      }
    }
    if (cmd !== 'play') stop();
    this.renderSample();
    $('#show-sample').textContent = this.st.sample ? 'お手本を閉じる' : 'お手本を再生';
  }

  // ---- 描画 -------------------------------------------------------------

  private renderAll(): void {
    this.renderControls();
    this.renderStats();
    this.renderProblem();
    this.renderTree();
    this.renderPanel();
    this.renderSample();
    this.renderCertificate();
  }

  private renderControls(): void {
    const o = this.st.problem.options;
    const cur: Record<string, string> = { logic: o.logic, level: String(o.level) };
    document.querySelectorAll<HTMLElement>('.seg').forEach((seg) =>
      seg.querySelectorAll<HTMLButtonElement>('button').forEach((b) => b.setAttribute('aria-pressed', String(cur[seg.dataset.group!] === b.dataset.v))),
    );
    $('#show-sample').textContent = this.st.sample ? 'お手本を閉じる' : 'お手本を再生';
  }

  private renderStats(): void {
    const s = this.stats;
    $('#stats').innerHTML = `<span>完成 <b>${s.solved}</b></span><span>連続 (ヒントなし) <b>${s.streak}</b></span><span>最高 <b>${s.best}</b></span>`;
  }

  private renderProblem(): void {
    const p = this.st.problem;
    const o = p.options;
    const prem = p.sequent.premises;
    const logicName = o.logic === 'NJ' ? 'NJ (直観主義)' : 'NK (古典)';
    const badges = [`<span class="badge">${esc(logicName)}</span>`, `<span class="badge">${LEVELS[o.level].name}</span>`];
    if (p.certificate.needsClassical) badges.push('<span class="badge accent" title="直観主義 (NJ) では証明できない">背理法が必要</span>');
    if (prem.length === 0) badges.push('<span class="badge">前提なし</span>');
    const gamma = prem.length ? `<p class="gamma-def"><span class="gamma">Γ</span> = ${prem.map(fm).join(', ')}</p>` : '';
    $('#problem').innerHTML = `
      <div class="problem-top">
        <div class="badges">${badges.join('')}</div>
        <div class="problem-id">問題 ID: ${esc(problemId(o))}<button type="button" class="ghost" data-act="copy-link">リンクをコピー</button></div>
      </div>
      <div class="sequent">${prem.map(fm).join('<span class="comma">,</span> ')} <span class="turnstile">⊢</span> ${fm(p.sequent.conclusion)} <span class="ask">を導出せよ</span></div>
      ${gamma}
      ${partsHtml(p)}`;
  }

  private deadSet(t: TreeNode): Set<string> {
    const dead = new Set<string>();
    for (const p of openPaths(t)) if (!this.provable(nodeAt(t, p).j)) dead.add(pkey(p));
    return dead;
  }

  private renderTree(): void {
    const { tree, selected, solved, fresh } = this.st;
    $('#tree').innerHTML = `<div class="tree">${treeHtml(tree, {
      premises: this.st.problem.sequent.premises,
      abbreviate: this.abbreviate,
      interactive: !solved,
      selected: selected ? pkey(selected) : undefined,
      dead: this.deadSet(tree),
      fresh,
    })}</div>`;
    const c = checkTree(tree, this.st.root, this.logic);
    const el = $('#status');
    if (solved) {
      el.innerHTML = `<div class="done">🎉 完成！ 検査カーネルが木のすべての節点 (${countNodes(tree)} 個) を確かめました。
        <div class="row"><button type="button" class="primary" data-act="next">次の問題 → <span class="kbd">N</span></button></div></div>`;
    } else {
      el.innerHTML = `<span class="muted">未定の目標: <b>${c.open}</b> 個 ／ 節点 ${countNodes(tree)} 個${this.st.history.length ? ` ／ ${this.st.history.length} 手` : ''}</span>`;
    }
    $<HTMLButtonElement>('#undo').disabled = this.st.history.length === 0;
    $<HTMLButtonElement>('#reset').disabled = !tree.rule;
    if (this.autoFit) this.fitMain();
  }

  private renderPanel(): void {
    const { selected, tree, solved, pending } = this.st;
    const box = $('#goal-box');
    const node = selected ? nodeAt(tree, selected) : null;
    const premises = this.st.problem.sequent.premises;
    if (solved) box.innerHTML = '<div class="panel-label">完成しました</div><p class="muted">「次の問題」で新しい木に進みましょう。</p>';
    else if (!node) box.innerHTML = '<div class="panel-label">目標</div><p class="muted">木の中の判断をクリックして選んでください。</p>';
    else {
      const hyps = node.j.ctx.length ? node.j.ctx.map((f) => `<span class="chip">${fm(f)}</span>`).join('') : '<span class="muted">(なし)</span>';
      box.innerHTML = `<div class="panel-label">${node.rule ? '選んだ判断' : '選んだ目標'}</div>
        <div class="goal-judg">${judgmentHtml(node.j, premises, false)}</div>
        <div class="ctx-list"><span class="muted">使える仮定:</span> ${hyps}</div>
        ${node.rule ? `<div class="row"><button type="button" id="retract">この規則 (${esc(TREE_RULES[node.rule].label)}) を取り消す</button></div>` : ''}`;
    }
    // 規則ボタン
    const j = node && !node.rule ? node.j : null;
    $('#rules').innerHTML = treeRulesFor(this.logic)
      .map((r) => {
        // 目標の形に合う規則を強調する (⊥E・PbC はいつでも使えるので強調しない)
        let fits = false;
        if (j && r.id !== 'botE' && r.id !== 'PbC') {
          fits = r.arg ? (r.id === 'notE' ? j.goal.k === 'bot' : candidates(j, r.id).length > 0) : typeof applyRule(j, r.id, this.logic) !== 'string';
        }
        const cls = [r.classical ? 'classical' : '', fits ? 'fits' : '', pending === r.id ? 'pending' : ''].join(' ');
        return `<button type="button" data-rule="${r.id}" class="${cls}" ${!j ? 'disabled' : ''} title="${esc(r.name)}"><span class="sym">(${esc(r.label)})</span><span class="nm">${esc(r.name.replace(/ \(.*\)$/, ''))}</span></button>`;
      })
      .join('');
    // 式を選ぶ欄
    const argBox = $('#arg-box');
    if (pending && j) {
      const info = TREE_RULES[pending];
      const cands = candidates(j, pending);
      const preview = (a: Formula) => {
        const above = applyRule(j, pending, this.logic, a);
        return typeof above === 'string' ? '' : above.map((x) => judgmentHtml(x, premises, this.abbreviate)).join('　　');
      };
      argBox.hidden = false;
      argBox.innerHTML = `<div class="panel-label">(${esc(info.label)}) の「${esc(info.arg!)}」を決める</div>
        ${cands.length ? `<div class="cands">${cands.map((c) => `<button type="button" data-cand="${esc(show(c))}"><span class="cand-f">${fm(c)}</span><span class="cand-above">上: ${preview(c)}</span></button>`).join('')}</div>` : '<p class="muted">候補が見つかりません。式を直接入力してください。</p>'}
        <div class="row arg-row"><input id="arg-input" class="formula-input" type="text" autocomplete="off" spellcheck="false" placeholder="式を入力 (例: P => Q)" />
        <button type="button" id="arg-ok" class="accent">決定</button><button type="button" id="arg-cancel" class="ghost">やめる</button></div>
        <div id="arg-preview" class="preview"></div>`;
    } else {
      argBox.hidden = true;
      argBox.innerHTML = '';
    }
    this.renderMessage();
  }

  private renderMessage(): void {
    const m = this.st.message;
    $('#message').innerHTML = m ? `<div class="${m.kind}">${m.html}</div>` : '';
  }

  private renderSample(): void {
    const el = $('#sample');
    const s = this.st.sample;
    if (!s) {
      el.hidden = true;
      return;
    }
    el.hidden = false;
    const revealedSet = new Set(s.order.slice(0, s.step));
    const cur = s.order[s.step - 1];
    let caption = '一番下の結論から始めます。「次へ」で 1 手ずつ規則を当てていきます。';
    if (cur) {
      const info = TREE_RULES[cur.rule!];
      caption = `${s.step} 手目: <b>${judgmentHtml(cur.j, this.st.problem.sequent.premises, this.abbreviate)}</b> に <b>(${esc(info.label)}) ${esc(info.name)}</b>${cur.arg ? ` (${esc(info.arg ?? '')} = ${fm(cur.arg)})` : ''}`;
    }
    el.innerHTML = `<div class="card-head"><h2>お手本 (${s.order.length} 手)</h2><span class="badge ok">検査カーネルで検査済み</span></div>
      <p class="sample-caption">${caption}</p>
      <div class="row sample-controls">
        <button type="button" data-sample="first" aria-label="最初へ">⏮</button>
        <button type="button" data-sample="prev">◀ 前へ</button>
        <button type="button" data-sample="play" class="accent">${s.timer ? '一時停止' : '▶ 自動再生'}</button>
        <button type="button" data-sample="next">次へ ▶</button>
        <button type="button" data-sample="last" aria-label="最後へ">⏭</button>
        <span class="muted">${s.step} / ${s.order.length}</span>
        <button type="button" data-sample="close" class="ghost">閉じる</button>
      </div>
      <div class="tree-scroll" id="sample-tree"><div class="tree">${treeHtml(s.tree, {
        premises: this.st.problem.sequent.premises,
        abbreviate: this.abbreviate,
        revealed: (n) => revealedSet.has(n),
        fresh: undefined,
      })}</div></div>`;
    // 完成形の幅に合わせて縮小率を決める (再生中に大きさが変わらないように)
    const box = $('#sample-tree');
    if (s.fit === undefined) {
      const saved = box.innerHTML;
      box.innerHTML = `<div class="tree">${treeHtml(s.tree, { premises: this.st.problem.sequent.premises, abbreviate: this.abbreviate })}</div>`;
      s.fit = this.fitScale(box);
      box.innerHTML = saved;
    }
    box.style.setProperty('--tree-scale', String(s.fit));
  }

  private renderCertificate(): void {
    const p = this.st.problem;
    const c = p.certificate;
    const atoms = sequentAtoms(p.sequent);
    $('#certificate').innerHTML = `<details><summary><b>この問題が「${p.options.logic} で証明できる」と確定している根拠</b></summary>
      <ul class="cert-list">
        <li><span class="mark">✓</span><div><b>真理値表</b>: 原子 ${atoms.length} 個 → ${2 ** atoms.length} 通りを全数検査し、前提が真なら結論も必ず真。</div></li>
        <li><span class="mark">✓</span><div><b>G4ip 証明探索</b>: NJ で証明${c.provableNJ ? 'できる' : 'できない'} (${c.searchCalls} ステップで停止)。${p.options.logic === 'NK' ? 'NK は Glivenko の定理 Γ ⊢ φ ⇔ Γ, ¬φ ⊢<sub>NJ</sub> ⊥ で判定。' : ''}
          <div class="desc">G4ip は必ず停止する決定手続きなので、木の途中の目標が「証明不能」と出たら、それも確定した事実です。</div></div></li>
        <li><span class="mark">✓</span><div><b>お手本の木</b>: 自動証明器が作った証明を木に変換し、検査カーネルで全節点を検査済み。</div></li>
      </ul>
      <details class="parts"><summary>真理値表を見る</summary>${truthTableHtml(p.sequent) || '<p>原子が多いため省略します。</p>'}</details></details>`;
  }
}
