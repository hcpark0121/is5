// Interface texts and examples, English and Korean
const EXAMPLES = [
  { en: "From the thesis", ko: "논문의 예", items: [
    ["◇(◇A ⊃ B ∨ C) ⊃ A ⊃ ◇B ∨ ◇C", "Figure 6 of the thesis", "논문 그림 6"],
    ["¬(A ∧ B) ⊃ B", "The printed procedure does not terminate; see the search trace", "논문의 절차가 끝나지 않는 식. Search trace 참고"],
    ["¬¬□(◇A ∨ ¬◇A)", "Missed by the 2013 program", "2013년 프로그램이 놓친 증명"]] },
  { en: "Axioms", ko: "공리", items: [
    ["□(A ⊃ B) ⊃ □A ⊃ □B", "K", "K"],
    ["□A ⊃ A", "T", "T"],
    ["◇A ⊃ □◇A", "5", "5"],
    ["◇(A ∨ B) ⊃ ◇A ∨ ◇B", "Diamond distributes over disjunction", "다이아몬드와 선언의 분배"],
    ["(◇A ⊃ □B) ⊃ □(A ⊃ B)", "Interaction of diamond and box", "다이아몬드와 박스의 상호작용"]] },
  { en: "Not provable", ko: "증명할 수 없는 식", items: [
    ["A ∨ ¬A", "Excluded middle", "배중률"],
    ["◇A ∧ ◇B ⊃ ◇(A ∧ B)", "Diamond does not commute with conjunction", "다이아몬드는 연언과 교환되지 않는다"],
    ["¬□¬A ⊃ ◇A", "Duality of box and diamond, classical only", "박스와 다이아몬드의 쌍대성. 고전 논리에서만 성립"],
    ["¬¬A ⊃ A", "Double negation elimination", "이중부정 제거"]] },
  { en: "Distributed programs", ko: "분산 프로그램", items: [
    ["◇db ⊃ □(db ⊃ □num) ⊃ num", "The result is mobile", "결과를 옮길 수 있다"],
    ["◇db ⊃ □(db ⊃ num) ⊃ num", "The result is not mobile", "결과를 옮길 수 없다"]] }];
// Names of the inference rules; the anchors are those of rules.html
const RULES = { "Id": ["id", "identity", "항등 규칙"], "⊤R": ["top-r", "truth, right rule", "⊤ 오른쪽 규칙"], "⊥L": ["bot-l", "contradiction, left rule", "⊥ 왼쪽 규칙"],
  "∧R": ["and-r", "conjunction, right rule", "연언 오른쪽 규칙"], "∧L": ["and-l", "conjunction, left rule", "연언 왼쪽 규칙"],
  "∨R₁": ["or-r", "disjunction, right rule", "선언 오른쪽 규칙"], "∨R₂": ["or-r", "disjunction, right rule", "선언 오른쪽 규칙"], "∨L": ["or-l", "disjunction, left rule", "선언 왼쪽 규칙"],
  "⊃R": ["imp-r", "implication, right rule", "함의 오른쪽 규칙"], "⊃L": ["imp-l", "implication, left rule", "함의 왼쪽 규칙"],
  "□R": ["box-r", "box, right rule", "박스 오른쪽 규칙"], "□L": ["box-l", "box, left rule", "박스 왼쪽 규칙"], "◇R": ["dia-r", "diamond, right rule", "다이아몬드 오른쪽 규칙"], "◇L": ["dia-l", "diamond, left rule", "다이아몬드 왼쪽 규칙"] };
const T = {
en: { other: "한국어", title: "IS5 prover", list: "Examples", keys: "Shortcuts", docs: "Documentation", examples: "Examples", history: "History", noHistory: "Formulas you prove are listed here, on this device only.", clear: "Clear history", results: "Results", openFile: "Open results", badFile: "This is not a result file. Make one with the -j option of either prover.", unchecked: "Too large for this program to check.", noModelHere: "This result file has no countermodel. Prove the formula on the web page or with the Rust program to look for one.",
  input: "Formula", go: "Prove", stop: "Stop", only: "Prove subformula", bad: "Cannot read the formula: ", errs: { end: "it ends too early", paren: "a closing parenthesis is missing", extra: "this does not belong here", char: "unknown character" }, empty: "Type a formula, or choose an example.",
  running: "Searching…", calls: (c, ms) => `${c.toLocaleString("en")} sequents searched` + (ms == null ? "" : `, ${ms < 1 ? "under 1" : Math.round(ms)} ms`),
  notSure: "Its negation need not be provable either.", big: "The proof is too long to write out here. It was checked in its compact form.", why0: "The search did not finish, so this is not a “not provable”.",
  gaveMsg: "Reached this page’s limit of 2 million sequents.", deep: "The search went deeper than a browser allows.", late: "Reached this page’s limit of 30 seconds.", stopped: "Search stopped", stoppedMsg: "You stopped the search.", broken: "The prover could not be loaded. Reload the page.",
  moreTitle: "Try the full prover for this one", moreText: "This page is a demo that runs inside your browser, with no server behind it. The same prover is on GitHub as a Rust program, without the time and depth limits. Very hard formulas can still take minutes or more.", inst: "Install it once (needs Rust from rustup.rs)", cli: "Run it on this formula", copy: "Copy", copied: "Copied", tex: "Copy as TeX", link: "Copy link",
  fit: "Fit", from: n => `from line ${n}`, unfold: "Unfold all", fold: "Fold all",
  outlineHelp: "A @ w: A holds at world w. Δ: assumptions that hold at every world. Assumptions are named h1, h2, … where they are introduced.",
  prev: "Back", next: "Next", of: (i, n) => `${i} / ${n}`, 
  proofHelp: "G ⊢ Δ ⊢ Γ ⊢ M: other worlds, global assumptions, assumptions at the current world, goal. Underlined: introduced by the rule below.",
  modelText: "A finite Kripke model. Each box lists the atoms true at that point. The formula is not forced at the marked point (⊮).", stagesText: "k₁ ≤ k₂ is the intuitionistic order: what is forced at k₁ is forced at k₂.", noModel: "The search was exhaustive, but no countermodel with at most three states and three worlds was found.",
  derivedText: "Each assumption has derived rules, computed from the formula before the search. Twigs are premises with a new goal; trunks keep the goal and extend the assumptions.", derivedPaper: "G: other worlds. Δ: global assumptions. Γ: current world. M: goal. w′: a new world.", noRules: "No subformula can become an assumption, so there are no derived rules.",
  ledgerText: "All sequents visited, in order. A branch is cut when its sequent equals one that is still open above it (loop). The thesis recorded used rules instead of sequents, which is not sufficient.", noLedger: "The trace is too long to list, or this result has none.", 
  keysTitle: "Shortcuts", close: "Close", keyRows: [["Alt+B  Alt+D  Alt+N", "□, ◇, ¬. Applied to the selected subformula, if any"], ["Alt+I  Alt+A  Alt+O  Alt+E", "⊃, ∧, ∨, ↔. With a subformula selected, it becomes the left operand"], ["Alt+F", "⊥"], ["Alt+↑  Alt+↓", "Select the enclosing part, or go back inside"], ["Alt+←  Alt+→", "Select the part on the other side"], ["Shift+←  Shift+→", "Select the next part, then larger ones. Dragging also selects whole parts; double-click a symbol to take everything it joins"], ["(", "Put parentheses around the selection"], ["Enter", "Prove"], ["Alt+Enter", "Prove only the selected subformula"], ["Esc", "Stop the search"], ["↑ ↓", "In the outline: next or previous line"], ["← →", "In the outline and the search trace: fold, unfold"]], typeRow: "Typing these also works: -> & | ~ [] <> <-> _|_, box, dia, v, and TeX names such as \\Box or \\supset followed by a space." },
ko: { other: "English", title: "IS5 증명기", list: "예시", keys: "단축키", docs: "문서", examples: "예시", history: "기록", noHistory: "돌려 본 식이 여기 쌓입니다. 이 기기에만 저장됩니다.", clear: "기록 지우기", results: "결과", openFile: "결과 열기", badFile: "결과 파일이 아닙니다. 증명기를 -j 옵션으로 돌려 만드세요.", unchecked: "너무 커서 이 프로그램이 검사하지 못했습니다.", noModelHere: "이 결과 파일에는 반례 모형이 없습니다. 웹 증명기나 Rust 판으로 돌리면 찾아봅니다.",
  input: "식", go: "증명하기", stop: "멈추기", only: "부분식만 증명", bad: "식을 읽을 수 없습니다: ", errs: { end: "식이 끝나지 않았습니다", paren: "닫는 괄호가 없습니다", extra: "여기 올 수 없는 것입니다", char: "모르는 글자입니다" }, empty: "식을 쓰거나 예시를 고르세요.",
  running: "찾는 중…", calls: (c, ms) => `시퀀트 ${c.toLocaleString("ko")}개 탐색` + (ms == null ? "" : `, ${ms < 1 ? "1 미만" : Math.round(ms)} ms`),
  notSure: "부정이 증명된다는 뜻은 아닙니다.", big: "증명이 너무 길어 펼치지 않았습니다. 줄인 꼴로 검사했습니다.", why0: "탐색이 끝나지 않았으므로 Not provable이 아닙니다.",
  gaveMsg: "이 페이지의 한도인 시퀀트 200만 개에 닿았습니다.", deep: "브라우저가 허락하는 것보다 탐색이 깊어졌습니다.", late: "이 페이지의 한도인 30초를 넘겼습니다.", stopped: "탐색을 멈춤", stoppedMsg: "직접 멈추셨습니다.", broken: "증명기를 불러오지 못했습니다. 페이지를 새로 고쳐 주세요.",
  moreTitle: "이 식은 Rust 증명기로 풀어 보세요", moreText: "이 페이지는 서버 없이 브라우저 안에서만 도는 데모입니다. 같은 증명기의 Rust 판이 GitHub에 있고, 거기에는 시간과 깊이 제한이 없습니다. 아주 어려운 식은 그래도 몇 분 넘게 걸릴 수 있습니다.", inst: "한 번만 설치 (rustup.rs의 Rust 필요)", cli: "이 식으로 돌리기", copy: "복사", copied: "복사됨", tex: "TeX 복사", link: "링크 복사",
  fit: "맞춤", from: n => `${n}번 줄에서 생김`, unfold: "모두 펼치기", fold: "모두 접기",
  outlineHelp: "A @ w: 세계 w에서 A. Δ: 모든 세계에서 쓸 수 있는 가정. 가정은 처음 생긴 줄에서 h1, h2, …로 이름이 붙습니다.",
  prev: "이전", next: "다음", of: (i, n) => `${i} / ${n}`, 
  proofHelp: "G ⊢ Δ ⊢ Γ ⊢ M: 다른 세계들, 전역 가정, 현재 세계의 가정, goal. 밑줄은 바로 아래 규칙이 도입한 가정입니다.",
  modelText: "유한 크립키 모형입니다. 상자에는 그 점에서 참인 원자식이 있습니다. ⊮ 표시가 있는 점에서 식이 성립하지 않습니다.", stagesText: "k₁ ≤ k₂는 직관주의 순서입니다. k₁에서 성립하면 k₂에서도 성립합니다.", noModel: "탐색은 끝까지 했지만, 상태 3개와 세계 3개 이하의 반례 모형은 찾지 못했습니다.",
  derivedText: "가정마다 유도 규칙이 있고, 탐색 전에 식에서 바로 계산합니다. Twig은 goal이 새로 바뀌는 전제이고, trunk는 goal은 그대로 두고 가정을 늘리는 전제입니다.", derivedPaper: "G: 다른 세계들. Δ: 전역 가정. Γ: 현재 세계. M: goal. w′: 새 세계.", noRules: "가정이 될 수 있는 부분식이 없어 유도 규칙도 없습니다.",
  ledgerText: "방문한 시퀀트를 순서대로 적었습니다. 위쪽에 아직 열려 있는 시퀀트와 같아지면 그 가지를 끊습니다(loop). 석사논문은 시퀀트 대신 사용한 규칙을 기록했는데, 그것으로는 충분하지 않습니다.", noLedger: "Trace가 너무 길거나, 이 결과에 trace가 없습니다.", 
  keysTitle: "단축키", close: "닫기", keyRows: [["Alt+B  Alt+D  Alt+N", "□, ◇, ¬. 고른 부분식이 있으면 거기에 적용합니다"], ["Alt+I  Alt+A  Alt+O  Alt+E", "⊃, ∧, ∨, ↔. 고른 부분식이 있으면 왼쪽 피연산자가 됩니다"], ["Alt+F", "⊥"], ["Alt+↑  Alt+↓", "바깥 부분식으로 넓히기, 다시 안으로"], ["Alt+←  Alt+→", "반대쪽 부분식으로 옮기기"], ["Shift+←  Shift+→", "옆 부분식 고르기, 이어 누르면 더 큰 부분식. 끌어도 부분식 단위로 잡히고, 기호를 두 번 누르면 그 기호가 묶는 전체가 잡힙니다"], ["(", "고른 부분식을 괄호로 감싸기"], ["Enter", "증명하기"], ["Alt+Enter", "고른 부분식만 증명하기"], ["Esc", "탐색 멈추기"], ["↑ ↓", "Outline에서 다음 줄, 이전 줄"], ["← →", "Outline과 Search trace에서 접기, 펼치기"]], typeRow: "글자로 쳐도 기호로 바뀝니다: -> & | ~ [] <> <-> _|_, box, dia, v, 그리고 \\Box, \\supset 같은 TeX 이름 뒤에 빈칸." } };
// Technical terms are the same in both languages
const sub = n => String(n).replace(/\d/g, d => "₀₁₂₃₄₅₆₇₈₉"[d]);
const COMMON = {
  tabs: { proof: "Proof", model: "Countermodel", ledger: "Search trace", derived: "Derived rules", more: "Rust prover" },
  proved: "Provable", unprov: "Not provable", gave: "Unknown", steps: n => `${n} step${n == 1 ? "" : "s"}`,
  asOutline: "Outline", asTree: "Sequents", asTable: "Table", asF: "Formulas", asL: "Labels", known: "Contexts", struct: "Subformulas",
  goal: "Goal", assumptions: "Assumptions", rule: "Rule", subgoal: "Subgoal", caseN: i => `Case ${i}`, partN: i => `Subgoal ${i}`, used: "used", fresh: "new",
  world: w => "w" + sub(w), current: "current", global: "global", none: "·",
  state: (i, a) => "k" + sub(i + 1) + (a.length ? " ≤ " + a.map(x => "k" + sub(x + 1)).join(", ") : ""),
  twig: "twig", trunk: "trunk", ruleCols: ["Assumption", "Twigs", "Trunks"], newW: "w′",
  cols: ["", "Rule", "Sequent", "Result"], start: "root", loop: n => `loop to ${n}`,
  ends: { hand: "axiom", yes: "proved", no: "failed", seen_yes: "proved (cached)", seen_no: "failed (cached)" } };
Object.assign(T.en, COMMON); Object.assign(T.ko, COMMON);
// The rules as figures: premises and conclusion, each [other worlds, global, current world, goal]
const FIGURES = {
  "Id": [[[], ["G", "Δ", "Γ, A", "A"]]], "⊤R": [[[], ["G", "Δ", "Γ", "⊤"]]], "⊥L": [[[], ["G", "Δ", "Γ, ⊥", "M"]]],
  "∧R": [[[["G", "Δ", "Γ", "A"], ["G", "Δ", "Γ", "B"]], ["G", "Δ", "Γ", "A ∧ B"]]],
  "∧L": [[[["G", "Δ", "Γ, A ∧ B, A, B", "M"]], ["G", "Δ", "Γ, A ∧ B", "M"]]],
  "∨R₁": [[[["G", "Δ", "Γ", "A"]], ["G", "Δ", "Γ", "A ∨ B"]]], "∨R₂": [[[["G", "Δ", "Γ", "B"]], ["G", "Δ", "Γ", "A ∨ B"]]],
  "∨L": [[[["G", "Δ", "Γ, A ∨ B, A", "M"], ["G", "Δ", "Γ, A ∨ B, B", "M"]], ["G", "Δ", "Γ, A ∨ B", "M"]]],
  "⊃R": [[[["G", "Δ", "Γ, A", "B"]], ["G", "Δ", "Γ", "A ⊃ B"]]],
  "⊃L": [[[["G", "Δ", "Γ, A ⊃ B", "A"], ["G", "Δ", "Γ, A ⊃ B, B", "M"]], ["G", "Δ", "Γ, A ⊃ B", "M"]]],
  "□R": [[[["G; {Γ}", "Δ", "·", "A"]], ["G", "Δ", "Γ", "□A"]]],
  "□L": [[[["G", "Δ, A", "Γ, □A", "M"]], ["G", "Δ", "Γ, □A", "M"]]],
  "◇R": [[[["G", "Δ", "Γ", "A"]], ["G", "Δ", "Γ", "◇A"]], [[["G; {Γ}", "Δ", "Γ′", "A"]], ["G; {Γ′}", "Δ", "Γ", "◇A"]]],
  "◇L": [[[["G; {A}", "Δ", "Γ, ◇A", "M"]], ["G", "Δ", "Γ, ◇A", "M"]]] };
