import RoppoLean

/-! README の実行例と分岐の前後。 -/

open RoppoLean

-- 労基法の原則を分単位に直して、境界の差を検査する。
#eval [360, 361, 480, 481].map Labor.minimumBreak
#check Labor.minimumBreak_spec
example : Labor.BreakDurationOK 480 45 ∧ ¬ Labor.BreakDurationOK 481 45 := by
  simp only [Labor.minimumBreak_spec]
  decide

-- 憲法改正発議の人数要件に関する反例。
#check Constitution.aggregate_insufficient
-- 資格を満たす配偶者と子二人。共通分母を4とすると、分子は順に2、1、1。
example : Inheritance.allocate ⟨true, 2, [], 0, 0⟩ = ⟨4, 2, 1, 0, 0, 0, 0⟩ := by decide
#check Inheritance.conservation

-- 最初の収録日より前は不明。履歴を暗黙に過去へ延長しない。
example : Timeline.select 19470502 Snapshot.dates_321CONSTITUTION = none := by decide
example : Timeline.select 19470503 Snapshot.dates_321CONSTITUTION = some 19470503 := by decide
#check Snapshot.latest_129AC0000000089
#check Snapshot.latest_424CO0000000016
-- 一つの単位に合わせた整数のみを考える。比較の取り違えを防ぐ。
example : ¬ Threshold.accepts .gt 6 6 ∧ Threshold.accepts .ge 6 6 := by decide
#check Bounds.gt_6
#check Calendar.proof_dates_0
