import ShogiRules.Rule500

/-!
# 公理監査（Proof Audit）

`sorryAx` や `Lean.ofReduceBool`（`native_decide`）などの信頼できない公理を使わず、
Lean 4 の標準基礎公理のみですべての主要定理が証明されていることを機械的に確認する。
-/

#print axioms ShogiRules.ymg_aq_double_loss
#print axioms ShogiRules.exists_double_loss_real_board
#print axioms ShogiRules.last_judgement_uchifuzume
#print axioms ShogiRules.pawn_drop_stalemate_gap
#print axioms ShogiRules.stalemate_vs_nyugyoku_win_collision
#print axioms ShogiRules.sennichite_vs_nyugyoku_win_collision
#print axioms ShogiRules.retroactive_observation_non_uniqueness
#print axioms ShogiRules.mutual_perpetual_check_double_loss
#print axioms ShogiRules.legal_moves_only_double_loss
#print axioms ShogiRules.pawn_check_no_2ply_circularity
#print axioms ShogiRules.nyugyoku_24_partition
#print axioms ShogiRules.nyugyoku_27_partition
#print axioms ShogiRules.fixedA_no_double_loss
#print axioms ShogiRules.fixedB_no_double_loss
#print axioms ShogiRules.position_trichotomy
#print axioms ShogiRules.nyugyoku_succeeds_even_in_stalemate
#print axioms ShogiRules.sennichite_terminates_before_nyugyoku_declare
#print axioms ShogiRules.rule500_499_stalemate_is_gote_loss
#print axioms ShogiRules.rule500_500_stalemate_is_jishogi
#print axioms ShogiRules.outOfTurn_no_conflict
#print axioms ShogiRules.foul_priority_over_checkmate
#print axioms ShogiRules.rule500_countercheck_502_is_jishogi
#print axioms ShogiRules.rule500_extension_with_prior_noncheck_is_normal_sennichite
#print axioms ShogiRules.rule500_perpetual_check_vs_jishogi_collision
#print axioms ShogiRules.rule500_normal_sennichite_vs_jishogi_collision
#print axioms ShogiRules.rule500_foul_vs_jishogi_collision
#print axioms ShogiRules.nyugyoku_deadline_asymmetry
