import RoppoLean.Norm

/-!
# 資料・原文行・規範候補の読み込み

TSV の D 行で資料を開始し、L 行で原文を一行ずつ保持し、直前の L 行に
R 行の候補を付ける。本文中の位置は UTF-8 バイト数でなく Unicode 符号位置の
半開区間。原文行の空白は変更しない。原文の各行の末尾には LF を復元する。

評価時の事実の名前は候補一つの内部に限り有効。`"scope"` は、その候補を
この事案に適用できることを外部で確認した場合に限り真とする。見出し、列挙、
参照先、例外の漏れ等は自動で補えない。未解決の断片に判定は与えない。
-/

namespace RoppoLean.Corpus

open RoppoLean.Norm

inductive Kind where
  | article | main | supplement | appendix | preamble | other
  deriving Repr, DecidableEq

inductive Role where
  | blank | heading | caption | article | paragraph | item | table | deleted | text | «meta»
  deriving Repr, DecidableEq

structure Clause where
  mode : Option Mode
  start : Nat
  stop : Nat
  actor : String
  guard : Formula
  exceptWhen : Formula
  effect : String
  flags : String
  deriving Repr

structure Line where
  role : Role
  parent : Nat
  raw : String
  clauses : Array Clause := #[]
  deriving Repr

structure Document where
  lawId : String
  file : String
  oid : String
  kind : Kind
  lines : Array Line := #[]
  deriving Repr

/-- 原文の再構成。空行、行頭・行末空白を含め、各 L 行を一度ずつ出力する。 -/
def Document.source (d : Document) : String :=
  d.lines.foldl (fun s l => s ++ l.raw ++ "\n") ""

theorem Document.source_push (d : Document) (l : Line) :
    ({d with lines := d.lines.push l} : Document).source = d.source ++ l.raw ++ "\n" := by
  simp only [source, Array.foldl_push]

/-- 規範候補や親子関係を編集しても原文行を変えなければ、復元結果は同じ。 -/
theorem Document.source_congr {d e : Document} (h : d.lines.map Line.raw = e.lines.map Line.raw) :
    d.source = e.source := by
  have he := congrArg (fun xs : Array String => xs.foldl (fun s x => s ++ x ++ "\n") "") h
  simp only [Array.foldl_map] at he
  exact he

/-- 適用範囲の確認を候補ごとの独立した前提とする。 -/
def Clause.rule? (c : Clause) : Option Rule :=
  c.mode.map fun m =>
    ⟨.and (.atom "scope") c.guard, c.exceptWhen, m, c.actor, c.effect⟩

def Clause.active (c : Clause) (facts : String → Option Bool) : Option Bool :=
  c.rule?.bind fun r => r.active facts

def Clause.compliant (c : Clause) (facts : String → Option Bool)
    (performed : Option Bool) : Option Bool :=
  c.rule?.bind fun r => r.compliant facts performed

private theorem kAnd_true (x y : Option Bool) :
    kAnd x y = some true ↔ x = some true ∧ y = some true := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> decide

theorem Clause.active_iff (c : Clause) (facts : String → Option Bool) :
    c.active facts = some true ↔ c.mode.isSome = true ∧ facts "scope" = some true ∧
      c.guard.eval facts = some true ∧ c.exceptWhen.eval facts = some false := by
  cases h : c.mode <;>
    simp [active, rule?, h, Rule.active_iff, Formula.eval, kAnd_true, and_assoc]

theorem Clause.requires_scope (c : Clause) {facts : String → Option Bool}
    (h : c.active facts = some true) : facts "scope" = some true :=
  ((c.active_iff facts).mp h).2.1

theorem Clause.unresolved (c : Clause) (h : c.mode = none)
    (facts : String → Option Bool) (performed : Option Bool) :
    c.rule? = none ∧ c.active facts = none ∧ c.compliant facts performed = none := by
  simp [active, compliant, rule?, h]

/-- 違反との判定には、適用範囲の明示的な確認が必ず必要。 -/
theorem Clause.violation_requires_scope (c : Clause) {facts : String → Option Bool}
    {performed : Option Bool} (h : c.compliant facts performed = some false) :
    facts "scope" = some true := by
  apply c.requires_scope
  unfold compliant at h
  unfold active
  cases hr : c.rule? with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.bind_some] at h
    change r.active facts = some true
    by_cases hd : r.mode = .duty
    · exact ((r.duty_violation_iff facts performed hd).mp h).1
    by_cases hb : r.mode = .ban
    · exact ((r.ban_violation_iff facts performed hb).mp h).1
    rw [r.other_mode facts performed hd hb] at h
    contradiction

/-! ## TSV の検査と型付け -/

private def parseKind : String → Except String Kind
  | "article" => .ok .article
  | "main" => .ok .main
  | "supplement" => .ok .supplement
  | "appendix" => .ok .appendix
  | "preamble" => .ok .preamble
  | "other" => .ok .other
  | _ => .error "未知の資料種別"

private def parseRole : String → Except String Role
  | "blank" => .ok .blank
  | "heading" => .ok .heading
  | "caption" => .ok .caption
  | "article" => .ok .article
  | "paragraph" => .ok .paragraph
  | "item" => .ok .item
  | "table" => .ok .table
  | "deleted" => .ok .deleted
  | "text" => .ok .text
  | "meta" => .ok .meta
  | _ => .error "未知の原文行種別"

private def parseMode : String → Except String (Option Mode)
  | "opaque" => .ok none
  | "duty" => .ok (some .duty)
  | "ban" => .ok (some .ban)
  | "permission" => .ok (some .permission)
  | "power" => .ok (some .power)
  | "right" => .ok (some .right)
  | "effort" => .ok (some .effort)
  | "deem" => .ok (some .deem)
  | "definition" => .ok (some .definition)
  | "apply" => .ok (some .apply)
  | "exclusion" => .ok (some .exclusion)
  | "delegation" => .ok (some .delegation)
  | "sanction" => .ok (some .sanction)
  | "commencement" => .ok (some .commencement)
  | "repeal" => .ok (some .repeal)
  | "declaration" => .ok (some .declaration)
  | _ => .error "未知の規範種別"

/-- 外部の適用条件の予約語と衝突する文字列だけを区別する。 -/
def atomKey (s : String) : String :=
  if s == "scope" || s.startsWith ":" then ":" ++ s else s

private def atomOf (s : String) : Except String Formula :=
  if s.isEmpty then .error "条件に空の原子" else .ok (.atom (atomKey s))

private def parseConj (s : String) : Except String Formula := do
  let first :: rest := s.split (· == '∧') | throw "空の連言"
  let init ← atomOf first
  rest.foldlM (fun a x => do return .and a (← atomOf x)) init

/-- ∧ は ∥ より優先する。空文字列の解釈は条件と例外で異なる。 -/
def parseFormula (s : String) (onEmpty : Formula) : Except String Formula := do
  if s.isEmpty then return onEmpty
  let first :: rest := s.split (· == '∥') | throw "空の選言"
  let init ← parseConj first
  rest.foldlM (fun a x => do return .or a (← parseConj x)) init

private def header (lawId file oid kind : String) : Except String Document := do
  unless lawId.length == 15 && lawId.all (fun c => c.isUpper || c.isDigit) do
    throw "法令 ID が 15 桁の英大文字・数字ではない"
  if file.contains '\\' || file.contains ':' ||
      (file.split (· == '/')).any (fun part => part.isEmpty || part == "." || part == "..") then
    throw "不正な資料パス"
  unless oid.length == 40 && oid.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "不正な blob ID"
  return {lawId, file, oid, kind := ← parseKind kind}

private def clauseOf (rawLength : Nat) (mode left right actor guard exc effect flags : String) :
    Except String Clause := do
  let some start := left.toNat? | throw "開始位置が自然数ではない"
  let some stop := right.toNat? | throw "終了位置が自然数ではない"
  unless start < stop && stop ≤ rawLength do throw "原文の範囲外または空の区間"
  if effect.isEmpty then throw "効果が空"
  return { mode := ← parseMode mode, start, stop, actor, guard := ← parseFormula guard .top,
           exceptWhen := ← parseFormula exc (.neg .top), effect, flags }

/-- 直近の L 行は後続の R 行を受け取れるように分けて保持する。 -/
structure Reader where
  current : Option Document := none
  pending : Option Line := none

private def appendLine (d : Document) (p : Option Line) : Document :=
  match p with
  | none => d
  | some l => {d with lines := d.lines.push l}

/-- EOF または次の D 行を受け取ったときに、資料の末尾を確定する。 -/
def Reader.finish (s : Reader) : Except String Document := do
  let some d := s.current | throw "資料がない"
  if s.pending.isNone then throw "D に続く L がない"
  return appendLine d s.pending

/-- 改行を除いた TSV 一行を読み込む。次の資料に移ったら直前の完成資料を返す。 -/
def Reader.feed (s : Reader) (row : String) : Except String (Reader × Option Document) := do
  if row.any (fun c => c == '\r' || c == '\n' || c == '\x00') then throw "行内に改行文字または NUL"
  match row.split (· == '\t') with
  | ["D", lawId, file, oid, kind] =>
    let prior ← if s.current.isSome then some <$> s.finish else pure none
    let d ← header lawId file oid kind
    return (⟨some d, none⟩, prior)
  | ["L", role, parent, raw] =>
    let some d := s.current | throw "D より前に L がある"
    let d := appendLine d s.pending
    let some p := parent.toNat? | throw "親行が自然数ではない"
    if p > d.lines.size then throw "親行が先行行ではない"
    let l : Line := {role := ← parseRole role, parent := p, raw}
    return (⟨some d, some l⟩, none)
  | ["R", mode, left, right, actor, guard, exc, effect, flags] =>
    let some l := s.pending | throw "R に対応する L がない"
    let c ← clauseOf l.raw.length mode left right actor guard exc effect flags
    let l := {l with clauses := l.clauses.push c}
    return (⟨s.current, some l⟩, none)
  | _ => throw "未知のレコードまたは列数の不一致"

/-- 小さな入力を一括解析する。全件処理では Reader.feed と Reader.finish を使える。 -/
def parse (input : String) : Except String (Array Document) := do
  if input.isEmpty then throw "資料がない"
  let text := if input.endsWith "\n" then input.dropRight 1 else input
  let mut docs := #[]
  let mut reader : Reader := {}
  let mut n := 0
  for row in text.split (· == '\n') do
    n := n + 1
    let (next, done) ← (reader.feed row).mapError (fun m => s!"TSV {n}: {m}")
    reader := next
    if let some d := done then docs := docs.push d
  return docs.push (← reader.finish)

end RoppoLean.Corpus
