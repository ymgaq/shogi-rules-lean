import ShogiRules.Exceptions

namespace ShogiRules

/-!
# 対局規定の修正仕様と無矛盾性（一意性・完全性・進行性）の形式証明

`Exceptions.lean` で導出した8つの例外・矛盾に対し、
修正仕様の候補を定義して、全称命題（すべての局面・すべての履歴）で無矛盾性を証明する。
-/

/-! ## 1. 入玉宣言法（24点法・27点法）の境界完全性・排他性定理 -/

/-- 日本将棋連盟24点法の入玉宣言は、全局面で重複も漏れもなく「勝ち / 持将棋 / 反則負け」に分割される -/
theorem nyugyoku_24_partition (pos : Position) (pl : Player) :
    let cfg : RuleConfig := { use27PointRule := false }
    let ok := nyugyokuBaseCondition pos pl
    let pts := nyugyokuScore pos pl
    (evalNyugyoku cfg pos pl = .win ↔ ok = true ∧ pts ≥ 31) ∧
    (evalNyugyoku cfg pos pl = .draw ↔ ok = true ∧ 24 ≤ pts ∧ pts ≤ 30) ∧
    (evalNyugyoku cfg pos pl = .foulLoss ↔ ok = false ∨ pts ≤ 23) := by
  dsimp only
  unfold evalNyugyoku
  cases hok : nyugyokuBaseCondition pos pl with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and, Bool.true_eq_false, false_or]
    by_cases h31 : nyugyokuScore pos pl ≥ 31
    · simp only [h31, ↓reduceIte, reduceCtorEq, false_iff, true_and]
      exact ⟨by omega, by omega⟩
    · simp only [h31, ↓reduceIte]
      by_cases h24 : nyugyokuScore pos pl ≥ 24
      · simp [h24]; constructor <;> omega
      · simp [h24]; omega

/-- アマチュア大会等の27点法も、全局面で重複も漏れもなく「勝ち / 反則負け」に分割される -/
theorem nyugyoku_27_partition (pos : Position) (pl : Player) :
    let cfg : RuleConfig := { use27PointRule := true }
    let ok := nyugyokuBaseCondition pos pl
    let pts := nyugyokuScore pos pl
    (evalNyugyoku cfg pos pl = .win ↔ ok = true ∧ pts ≥ 27) ∧
    (evalNyugyoku cfg pos pl = .draw ↔ False) ∧
    (evalNyugyoku cfg pos pl = .foulLoss ↔ ok = false ∨ pts ≤ 26) := by
  dsimp only
  unfold evalNyugyoku
  cases hok : nyugyokuBaseCondition pos pl with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and, Bool.true_eq_false, false_or]
    by_cases h27 : nyugyokuScore pos pl ≥ 27
    · simp [h27]; omega
    · simp [h27]; omega


/-! ## 2. 修正案A：反則種別の優先順位 ＋ 連続王手の排他条件 -/

/-- 着手者側の反則（二手指し・基礎反則・打ち歩詰め・条件未達の入玉宣言）が時点 `t` に成立しているか -/
def hasActorFoulAt (cfg : RuleConfig) (h : History) (t : Nat) : Option Player :=
  match t with
  | 0 => none
  | k + 1 =>
    match h.stepAt (k + 1) with
    | none => none
    | some st =>
      let pl := st.actor
      if losesByFoulAt cfg h (k + 1) pl .outOfTurn ||
         losesByFoulAt cfg h (k + 1) pl .illegalMove ||
         losesByFoulAt cfg h (k + 1) pl .uchifuzume ||
         losesByFoulAt cfg h (k + 1) pl .invalidDeclare then
        some pl
      else none

/--
  修正案A：
  1. 着手側の反則（手番違反・駒の動かし方違反・二歩・打ち歩詰め・誤宣言）を最優先とする
  2. 着手側の反則がない場合に限り、**一方のみ**が連続王手の千日手に該当するときその側を反則負けとする
-/
def fixedLosersA (cfg : RuleConfig) (h : History) (t : Nat) : List Player :=
  match hasActorFoulAt cfg h t with
  | some actor => [actor]
  | none =>
    let sPerp := h.isPerpetualCheckByAt t .sente
    let gPerp := h.isPerpetualCheckByAt t .gote
    if sPerp && !gPerp then [.sente]
    else if gPerp && !sPerp then [.gote]
    else []

/-- 修正案Aのもとでは、あらゆる設定・履歴・時点において両者負けは絶対に発生しない -/
theorem fixedA_no_double_loss (cfg : RuleConfig) (h : History) (t : Nat) :
    (fixedLosersA cfg h t).length ≤ 1 := by
  unfold fixedLosersA
  cases hasActorFoulAt cfg h t with
  | some _ => simp
  | none =>
    cases h.isPerpetualCheckByAt t .sente <;> cases h.isPerpetualCheckByAt t .gote <;> simp

/-- 修正案Aは `@ymg_aq` の両者負け事例を「後手の反則負け」に一意解決する -/
theorem fixedA_resolves_ymg :
    fixedLosersA defaultCfg ymgHistory 18 = [.gote] := by
  decide

/-- 修正案Aは「基礎合法手のみによる両者負け（例外8）」も「後手の打ち歩詰め反則負け」に一意解決する -/
theorem fixedA_resolves_legal_double_loss :
    fixedLosersA defaultCfg legalDoubleLossHistory 30 = [.gote] := by
  decide


/-! ## 3. 修正案B：連続王手の千日手の成立条件厳密化（全手合法・打ち歩詰めなし・排他条件） -/

/--
  修正案Bにおける厳密な連続王手の千日手判定：
  - 同一局面が4回出現していること
  - 1回目〜4回目の区間がすべて手番どおりかつ基礎合法手であること
  - 4回目をもたらした着手自体に打ち歩詰め・誤宣言などの着手側反則がないこと
  - **一方のみ**が連続王手であること（双方連続王手を除外）
-/
def strictPerpetualCheckByAt (cfg : RuleConfig) (h : History) (t : Nat) (pl : Player) : Bool :=
  match h.posAt t with
  | none => false
  | some p =>
    if h.repetitionCountAt t p ≥ 4 then
      match h.firstOccurrenceAt t p with
      | some t0 =>
        h.allStepsBasicLegalInRange t0 t &&
        (hasActorFoulAt cfg h t).isNone &&
        h.isPerpetualCheckByAt t pl &&
        !h.isPerpetualCheckByAt t pl.opponent
      | none => false
    else false

def fixedLosersB (cfg : RuleConfig) (h : History) (t : Nat) : List Player :=
  match hasActorFoulAt cfg h t with
  | some actor => [actor]
  | none =>
    if strictPerpetualCheckByAt cfg h t .sente then [.sente]
    else if strictPerpetualCheckByAt cfg h t .gote then [.gote]
    else []

/-- 修正案Bのもとでも、あらゆる設定・履歴・時点において両者負けは絶対に発生しない -/
theorem fixedB_no_double_loss (cfg : RuleConfig) (h : History) (t : Nat) :
    (fixedLosersB cfg h t).length ≤ 1 := by
  unfold fixedLosersB
  cases hasActorFoulAt cfg h t with
  | some _ => simp
  | none =>
    by_cases hs : strictPerpetualCheckByAt cfg h t .sente
    · simp [hs]
    · by_cases hg : strictPerpetualCheckByAt cfg h t .gote <;> simp [hs, hg]

/-- 修正案Bでも `@ymg_aq` の事例は「後手の反則負け」に一意解決する -/
theorem fixedB_resolves_ymg :
    fixedLosersB defaultCfg ymgHistory 18 = [.gote] := by
  decide

/-- 修正案Bでは、例外8も「後手の打ち歩詰め反則負け」に一意解決する -/
theorem fixedB_resolves_legal_double_loss :
    fixedLosersB defaultCfg legalDoubleLossHistory 30 = [.gote] := by
  decide


/-! ## 4. 優先順位を完備した最終終局判定モデルの一意性と進行性（全域性） -/

/--
  優先順位を明示した終局裁定：
  1. 修正案Aの反則判定（着手反則 > 排他的連続王手の千日手）
  2. 投了・持将棋合意・入玉宣言（手番での宣言が有効なら勝ちまたは持将棋）
  3. 詰み・（設定により）ステイルメイト負け
  4. 通常千日手（同一局面4回、連続王手でない場合）
  ※ この順序を明示することで、ステイルメイト×入玉宣言、千日手×入玉宣言の競合を解消する。
-/
def finalOutcomeAt (cfg : RuleConfig) (h : History) (t : Nat) : Option Outcome :=
  match t with
  | 0 => none
  | k + 1 =>
    match h.posAt k, h.stepAt (k + 1), h.posAt (k + 1) with
    | some prevPos, some st, some curPos =>
      match fixedLosersA cfg h (k + 1) with
      | [loser] =>
        let cl :=
          if losesByFoulAt cfg h (k + 1) loser .outOfTurn then FoulClause.outOfTurn
          else if losesByFoulAt cfg h (k + 1) loser .illegalMove then FoulClause.illegalMove
          else if losesByFoulAt cfg h (k + 1) loser .uchifuzume then FoulClause.uchifuzume
          else if losesByFoulAt cfg h (k + 1) loser .invalidDeclare then FoulClause.invalidDeclare
          else FoulClause.perpetualCheck
        some (Outcome.foulLoss loser cl)
      | _ =>
        match st.action with
        | .resign => some (Outcome.win st.actor.opponent "resign")
        | .agreeJishogi => some (Outcome.draw "agreed_jishogi")
        | .declareNyugyoku =>
          match evalNyugyoku cfg prevPos st.actor with
          | .win => some (Outcome.win st.actor "nyugyoku_win")
          | .draw => some (Outcome.draw "nyugyoku_draw")
          | .foulLoss => some (Outcome.foulLoss st.actor .invalidDeclare)
        | .play _ =>
          -- 千日手4回目（通常千日手）を着手完了時点で即確定させるか、詰みを優先するか明示
          if isCheckmatePos curPos then
            some (Outcome.win curPos.turn.opponent "checkmate")
          else if cfg.stalemateIsLoss && isStalematePos curPos then
            some (Outcome.win curPos.turn.opponent "stalemate_loss")
          else if h.isFourfoldAt (k + 1) then
            some (Outcome.draw "sennichite")
          else
            none
    | _, _, _ => none

/-- 終局結果の一意性（決定性）：同じ履歴・時点に2つの異なる終局裁定は決して付かない -/
theorem finalOutcome_unique (cfg : RuleConfig) (h : History) (t : Nat)
    {o1 o2 : Outcome}
    (h1 : finalOutcomeAt cfg h t = some o1)
    (h2 : finalOutcomeAt cfg h t = some o2) :
    o1 = o2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/--
  進行性（全域性）定理：
  ステイルメイトを明示的に分類する限り、あらゆる 9×9 局面 `pos` は必ず
  (1) 基礎合法手が存在する、
  (2) 詰みである（王手かつ合法手なし）、
  (3) ステイルメイトである（非王手かつ合法手なし）
  のいずれか1つに排他的に分類され、宙ぶらりんの局面は存在しない。
-/
theorem position_trichotomy (pos : Position) :
    (∃ m : RawMove, isBasicLegal pos m = true) ∨
    isCheckmatePos pos = true ∨
    isStalematePos pos = true := by
  cases hhas : hasBasicLegalMove pos with
  | true =>
    left
    rw [hasBasicLegalMove_eq_any] at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨m, _, hm⟩
    exact ⟨m, hm⟩
  | false =>
    right
    unfold isCheckmatePos isStalematePos
    cases hchk : inCheck pos pos.turn with
    | true => left; simp [hhas]
    | false => right; simp [hhas]

/-- 3分類の排他性：合法手が存在する局面は詰みでもステイルメイトでもない -/
theorem legal_move_excludes_mate_and_stalemate {pos : Position} {m : RawMove}
    (hl : isBasicLegal pos m = true) :
    isCheckmatePos pos = false ∧ isStalematePos pos = false := by
  have hhas : hasBasicLegalMove pos = true := by
    rw [hasBasicLegalMove_eq_any, List.any_eq_true]
    exact ⟨m, isBasicLegal_mem_allCandidateMoves hl, hl⟩
  simp [isCheckmatePos, isStalematePos, hhas]

end ShogiRules
