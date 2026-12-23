import RuleAnalysis.ResultChecks
import RuleAnalysis.Judgment

/-!
# 公理監査（RuleAnalysis）

`RuleAnalysis` 配下の主要定理が Lean 4 の標準公理のみで証明されていることを確認する。
-/

#print axioms RuleAnalysis.warp_check
#print axioms RuleAnalysis.two_loops
#print axioms RuleAnalysis.double_loss
#print axioms RuleAnalysis.at500_result
#print axioms RuleAnalysis.nifu500_result
#print axioms RuleAnalysis.quiet_warp_conflict
#print axioms RuleAnalysis.pawn_not_limit
#print axioms RuleAnalysis.pawn_not_ordinary
#print axioms RuleAnalysis.five_iff
#print axioms RuleAnalysis.move_causes
#print axioms RuleAnalysis.foul500_conflict
#print axioms RuleAnalysis.sennichite_foul_conflict
#print axioms RuleAnalysis.board_iff
#print axioms RuleAnalysis.game_five_iff
#print axioms RuleAnalysis.hirate_game_five_iff
#print axioms RuleAnalysis.no_conflict
#print axioms RuleAnalysis.final_result
#print axioms RuleAnalysis.five_ambiguous
#print axioms RuleAnalysis.quiet_warp_resolved
#print axioms RuleAnalysis.judgment_repetition
#print axioms RuleAnalysis.judgment_uchifuzume
#print axioms MutualCheck.MutualCheckCycle.no_mutual_check_cycle
#print axioms MutualCheck.no_mutual_check_repetition
#print axioms MutualCheck.no_mutual_perpetual_check
#print axioms MutualCheck.hirate_no_mutual_perpetual_check
#print axioms MutualCheck.hirate_no_double_perpetual_check_loss
