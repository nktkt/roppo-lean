import RoppoLean.Theory

/-!
民法第715条と労働基準法第16条から、資料の復元、候補の読み込み、三値評価を試す。
テスト入力は `python3 tools/provision.py 法令名 --article 条番号 --tsv` の出力。
TSV の読込みと原文復元は実行テストで確認し、型付けした候補の判定はカーネルで検証する。
事例の真偽はテスト用に与える仮定であり、具体的な法律判断を行うものではない。
-/

namespace RoppoLean.Tests.CorpusExamples
open RoppoLean.Corpus RoppoLean.Norm

private def civilInput : String :=
  "D\t129AC0000000089\tart-715.md\t74cdc4ae2b6621df48c68c519e4384788ce0e382\tarticle\n" ++
  "L\tcaption\t0\t（使用者等の責任）\n" ++
  "L\tblank\t0\t\n" ++
  "L\tarticle\t0\t第七百十五条　ある事業のために他人を使用する者は、被用者がその事業の執行について第三者に加えた損害を賠償する責任を負う。ただし、使用者が被用者の選任及びその事業の監督について相当の注意をしたとき、又は相当の注意をしても損害が生ずべきであったときは、この限りでない。\n" ++
  "R\tduty\t7\t60\tある事業のために他人を使用する者\t\t使用者が被用者の選任及びその事業の監督について相当の注意をしたとき∥相当の注意をしても損害が生ずべきであったとき\t被用者がその事業の執行について第三者に加えた損害を賠償する責任を負う\texception\n" ++
  "R\texclusion\t60\t132\t\t使用者が被用者の選任及びその事業の監督について相当の注意をしたとき∥相当の注意をしても損害が生ずべきであったとき\t\tこの限りでない\tproviso,previous\n" ++
  "L\tblank\t0\t\n" ++
  "L\tparagraph\t0\t２　使用者に代わって事業を監督する者も、前項の責任を負う。\n" ++
  "R\tduty\t2\t29\t使用者に代わって事業を監督する者\t\t\t前項の責任を負う\treference\n" ++
  "L\tblank\t0\t\n" ++
  "L\tparagraph\t0\t３　前二項の規定は、使用者又は監督者から被用者に対する求償権の行使を妨げない。\n" ++
  "R\tdeclaration\t2\t39\t前二項の規定\t\t\t使用者又は監督者から被用者に対する求償権の行使を妨げない\treference\n"

private def civilSource : String :=
  "（使用者等の責任）\n" ++
  "\n" ++
  "第七百十五条　ある事業のために他人を使用する者は、被用者がその事業の執行について第三者に加えた損害を賠償する責任を負う。ただし、使用者が被用者の選任及びその事業の監督について相当の注意をしたとき、又は相当の注意をしても損害が生ずべきであったときは、この限りでない。\n" ++
  "\n" ++
  "２　使用者に代わって事業を監督する者も、前項の責任を負う。\n" ++
  "\n" ++
  "３　前二項の規定は、使用者又は監督者から被用者に対する求償権の行使を妨げない。\n"

private def laborInput : String :=
  "D\t322AC0000000049\tart-016.md\tdd9a0cac4698a734be6f50d777244302530858e6\tarticle\n" ++
  "L\tcaption\t0\t（賠償予定の禁止）\n" ++
  "L\tblank\t0\t\n" ++
  "L\tarticle\t0\t第十六条　使用者は、労働契約の不履行について違約金を定め、又は損害賠償額を予定する契約をしてはならない。\n" ++
  "R\tban\t5\t52\t使用者\t\t\t労働契約の不履行について違約金を定め、又は損害賠償額を予定する契約をしてはならない\t\n"

private def laborSource : String :=
  "（賠償予定の禁止）\n" ++
  "\n" ++
  "第十六条　使用者は、労働契約の不履行について違約金を定め、又は損害賠償額を予定する契約をしてはならない。\n"

private def careful := "使用者が被用者の選任及びその事業の監督について相当の注意をしたとき"
private def inevitable := "相当の注意をしても損害が生ずべきであったとき"

private def duty : Clause :=
  ⟨some .duty, 7, 60, "ある事業のために他人を使用する者", .top,
   .or (.atom careful) (.atom inevitable),
   "被用者がその事業の執行について第三者に加えた損害を賠償する責任を負う", "exception"⟩

private def ban : Clause :=
  ⟨some .ban, 5, 52, "使用者", .top, .neg .top,
   "労働契約の不履行について違約金を定め、又は損害賠償額を予定する契約をしてはならない", ""⟩

private def facts (scope care unavoidable : Option Bool) (key : String) : Option Bool :=
  if key == "scope" then scope
  else if key == careful then care
  else if key == inevitable then unavoidable
  else none

private def applicable := facts (some true) (some false) (some false)

-- 生の TSV から取り出した一項目の全フィールドと、実際の判定結果を比較する。
private def checkDoc (d : Document) (source : String) (expected : Clause)
    (action : Bool) : Bool := Id.run do
  let some l := d.lines[2]? | return false
  let some c := l.clauses[0]? | return false
  return d.source == source && l.role == .article && c.mode == expected.mode &&
    c.start == expected.start && c.stop == expected.stop && c.actor == expected.actor &&
    c.guard == expected.guard && c.exceptWhen == expected.exceptWhen &&
    c.effect == expected.effect && c.flags == expected.flags &&
    c.active (fun _ => none) == none && c.active applicable == some true &&
    c.compliant applicable (some action) == some false

private def roundTrip : Bool := Id.run do
  let .ok docs := parse (civilInput ++ laborInput) | return false
  let some d := docs[0]? | return false
  let some b := docs[1]? | return false
  return docs.size == 2 && checkDoc d civilSource duty false && checkDoc b laborSource ban true

#guard roundTrip

-- 適用範囲が不明の場合と、二つの例外の一方が不明の場合。いずれも違反を断定できない。
example : duty.active (facts none (some false) (some false)) = none ∧
    duty.compliant (facts (some true) (some false) none) (some false) = none := by
  decide +kernel

-- 二つの例外のうち一方の成立だけでこの候補は不適用となる。
example : duty.active (facts (some true) (some true) none) = some false ∧
    duty.active (facts (some true) none (some true)) = some false := by
  decide +kernel

-- 適用条件が成り立つと仮定した場合。行為が不明なら履行の真偽も未確定。
example : duty.compliant applicable none = none ∧
    duty.compliant applicable (some false) = some false ∧
    duty.compliant applicable (some true) = some true := by
  decide +kernel

example : ban.compliant applicable none = none ∧
    ban.compliant applicable (some true) = some false ∧
    ban.compliant applicable (some false) = some true := by
  decide +kernel

example (c : Clause) (f : String → Option Bool) (p : Option Bool) (h : f "scope" = none) :
    c.compliant f p ≠ some false := by
  intro hv
  have hs := c.violation_requires_scope hv
  rw [h] at hs
  contradiction

open RoppoLean.Theory

-- 禁止条項と表を併置したテスト資料。表を未解釈のまま残す。
private def withTable : Document :=
  ⟨"322AC0000000049", "sample.md", "test", .article,
    #[⟨.article, 0, "第十六条　使用者は、労働契約の不履行について違約金を定め、又は損害賠償額を予定する契約をしてはならない。", #[ban]⟩, ⟨.table, 1, "| A | B |", #[]⟩]⟩

private def values (action : Bool) : Evidence := fun _ k =>
  if k == "scope" then some true
  else if k == ":performed" then some action
  else none

#guard (entries withTable).length == 2
#guard assess withTable (values false) == none
#guard assess withTable (values true) == some false
#guard assess {withTable with lines := #[]} (values false) == none
#guard (entries withTable).map (fun e => e.place.line) == [1, 2]
#guard (parseFormula ":performed" .top).toOption == some (.atom "::performed")

example (d : Document) (v : Evidence) (h : assess d v = some false) :
    ¬ ∃ m, Completes v m ∧ Satisfies (entries d) m := by
  rintro ⟨m, hc, hm⟩
  exact Bool.false_ne_true ((assess_sound h hc).mp hm)

end RoppoLean.Tests.CorpusExamples
