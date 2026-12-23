import RuleAnalysis.Results

/-! 着手ごとの結果の検算。各例の前に別の裁定が生じていないことも調べる。 -/
open ShogiRules
namespace RuleAnalysis

def clearBefore (oh : OffsetHistory) (t : Nat) : Bool :=
  (List.range t).all fun j => (eventAt oh j).judge.isNone

theorem clear_iff (oh : OffsetHistory) (t : Nat) :
    clearBefore oh t = true ↔ live oh t := by
  simp [clearBefore, List.all_eq_true, live, judge_none]

theorem at_decision {oh : OffsetHistory} {t : Nat} {r : Result}
    (early : clearBefore oh t = true) (hr : (eventAt oh t).judge = some r) :
    revised oh r ∧ (∀ x, original oh x ↔ (eventAt oh t).raw x) := by
  have lt := (clear_iff oh t).mp early
  refine ⟨(revised_iff oh r).mpr ⟨t, lt, hr⟩, fun x => ⟨?_, fun h => ⟨t, lt, h⟩⟩⟩
  rintro ⟨i, li, hi⟩
  obtain rfl := same_time li hi lt (judge_sound hr)
  exact hi

theorem certified {oh : OffsetHistory} {t : Nat} {r : Result}
    (early : clearBefore oh t = true) (hr : (eventAt oh t).judge = some r)
    (clash : (eventAt oh t).overlap) :
    ambiguous (original oh) ∧ revised oh r :=
  ⟨(original_iff oh).mpr ⟨t, (clear_iff oh t).mp early, clash⟩, (at_decision early hr).1⟩

-- 判定前の候補は2つ以上。
def exampleOK (oh : OffsetHistory) (t : Nat) (r : Result) : Prop :=
  clearBefore oh t = true ∧ (eventAt oh t).judge = some r ∧ (eventAt oh t).overlap

private instance (e : Event) : Decidable e.overlap := by
  cases e <;> simp only [Event.overlap, conflict, lost, ordinary, limit] <;> infer_instance

set_option maxHeartbeats 4000000
theorem all_examples :
    exampleOK ⟨0, warp⟩ 18 .senteWin ∧
    exampleOK ⟨0, dragon⟩ 26 .senteWin ∧
    exampleOK at500 12 .goteWin ∧
    exampleOK nifu500 1 .senteWin ∧
    exampleOK ⟨0, quietWarp⟩ 14 .senteWin := by
  unfold exampleOK
  repeat' first | apply And.intro | decide +kernel

theorem five_ambiguous :
    ambiguous (original ⟨0, warp⟩) ∧ ambiguous (original ⟨0, dragon⟩) ∧
    ambiguous (original at500) ∧ ambiguous (original nifu500) ∧
    ambiguous (original ⟨0, quietWarp⟩) := by
  have pass {o t r} (h : exampleOK o t r) := (certified h.1 h.2.1 h.2.2).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := all_examples
  exact ⟨pass a1, pass a2, pass a3, pass a4, pass a5⟩

theorem sole {oh : OffsetHistory} {t : Nat} {r : Result}
    (early : clearBefore oh t = true) (hr : (eventAt oh t).judge = some r)
    (clean : ¬(eventAt oh t).overlap) (x : Result) : original oh x ↔ x = r := by
  rw [(at_decision early hr).2 x]
  constructor
  · intro hx
    exact Classical.byContradiction fun ne => clean ((event_iff _).mp ⟨x,r,hx,judge_sound hr,ne⟩)
  · rintro rfl
    exact judge_sound hr

-- 500手での通常千日手。理由は2つだが、得られる結果は引き分けだけ。
theorem bonus_draw (r : Result) : original normal500 r ↔ r = .draw := by
  apply sole (t := 12) <;> decide +kernel

-- 通常の千日手×玉のワープも、優先順位規定により先手勝ち（後手の反則負け）に一意解決する。
theorem quiet_warp_resolved : revised ⟨0, quietWarp⟩ .senteWin :=
  (certified all_examples.2.2.2.2.1 all_examples.2.2.2.2.2.1 all_examples.2.2.2.2.2.2).2

end RuleAnalysis
