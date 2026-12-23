import RuleAnalysis.Examples
import RuleAnalysis.Classification

/-! 通常の千日手と反則の競合を含む、5つの競合ケースの確認。 -/
open ShogiRules
namespace RuleAnalysis

-- 両玉の往復を2回。最後だけ3一から5一に後手玉をワープさせる。
def quietWarp : History :=
  ⟨kings, rule500SennCycle ++ rule500SennCycle ++ [
    go .sente (sq 5 9) (sq 4 9), go .gote (sq 5 1) (sq 4 1),
    go .sente (sq 4 9) (sq 4 8), go .gote (sq 4 1) (sq 3 1),
    go .sente (sq 4 8) (sq 5 9), go .gote (sq 3 1) (sq 5 1)]⟩

theorem quiet_warp_conflict :
    quietWarp.allStepsBasicLegalInRange 0 13 = true ∧
    firstFoulTime defaultCfg quietWarp = some 14 ∧
    visits quietWarp kings = [0, 4, 8, 14] ∧
    rawOutcomesAt defaultCfg quietWarp 14 =
      [.foulLoss .gote .illegalMove, .draw "sennichite"] ∧
    isOrdinarySennichiteAt defaultCfg quietWarp 14 = true ∧
    conflict defaultCfg ⟨0, quietWarp⟩ 14 := by
  unfold conflict lost ordinary limit
  decide +kernel

-- 5つの競合ケースと、通常の千日手×500手持将棋（引き分け同士）の確認。
set_option maxHeartbeats 4000000 in
theorem witnesses :
    conflict defaultCfg ⟨0, warp⟩ 18 ∧
    conflict defaultCfg ⟨0, dragon⟩ 26 ∧
    conflict defaultCfg at500 12 ∧
    ¬ conflict defaultCfg normal500 12 ∧
    conflict defaultCfg nifu500 1 ∧
    conflict defaultCfg ⟨0, quietWarp⟩ 14 := by
  unfold conflict limit ordinary lost
  repeat' first | apply And.intro | decide

-- 5つの競合ケースと通常千日手×500手持将棋の実装の検算。
set_option maxHeartbeats 4000000 in
theorem selected_results :
    firstOutcomeWith500Rule defaultCfg ⟨0, warp⟩ =
      some (18, .foulLoss .gote .illegalMove) ∧
    firstOutcomeWith500Rule defaultCfg ⟨0, dragon⟩ =
      some (26, .foulLoss .gote .uchifuzume) ∧
    firstOutcomeWith500Rule defaultCfg at500 =
      some (500, .foulLoss .sente .perpetualCheck) ∧
    firstOutcomeWith500Rule defaultCfg normal500 = some (500, .draw "sennichite") ∧
    firstOutcomeWith500Rule defaultCfg nifu500 =
      some (500, .foulLoss .gote .illegalMove) ∧
    firstOutcomeWith500Rule defaultCfg ⟨0, quietWarp⟩ =
      some (14, .foulLoss .gote .illegalMove) := by
  repeat' first | apply And.intro | decide

end RuleAnalysis
