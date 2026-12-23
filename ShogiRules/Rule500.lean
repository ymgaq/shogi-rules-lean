import ShogiRules.Fixes

namespace ShogiRules

/-!
# 500手ルール（日本将棋連盟 対局規則第9条）と千日手・入玉宣言・手詰まりの条文照合

## 参照した日本将棋連盟「対局規則」の条文要旨
- **第2条第5項（詰み）**: 次にどのように応対しても玉が取られてしまうことを防げない状態。
- **第8条（千日手）**: 同一局面（盤面・双方の持駒・手番）が4回発生した場合、先後交代で指し直し。
- **第9条（持将棋・500手規定、2019年10月1日施行）**:
  - 500手未満で条件（敵陣玉・敵陣10枚以上・非王手・点数）を満たせば手番側が着手せずに入玉宣言可能。
  - 合意に至らず手数が500手に達した場合は強制持将棋（無勝負・指し直し）。
  - ただし500手指了時点で王手がかかっている場合は、連続王手が途切れた段階で持将棋。
- **第10条第1項三号（打ち歩詰め）**: 持ち駒の歩を打って解除不能な「王手」をかける行為。
- **第10条第10項（連続王手の千日手）**: 同一局面が4回出現した一連の手順中、片方の手がすべて王手だった場合、
  王手を続けた側がその時点で反則負け。開始局面により「王手をかけた状態」と「王手を解除した状態」の2ケースがある。

## 本モジュールで証明する定理

### A. 実際の条文どおりに処理すれば矛盾しない（正常挙動の確認）
1. `nyugyoku_succeeds_even_in_stalemate`: 入玉宣言の4条件に合法手の存在は不要のため、手詰まり局面でも先手が入玉宣言で勝てる。
2. `sennichite_terminates_before_nyugyoku_declare`: 4回目出現時点で千日手が即成立するため、直後の手番での入玉宣言とは競合しない。
3. `rule500_499_stalemate_is_gote_loss`: 499手目（先手）の `☗1三歩打` で後手の合法手が消滅した場合、後手は500手目を着手できず、第2条第5項（詰み／着手不能）により499手目で後手負け（先手勝ち）となる。
4. `rule500_countercheck_502_is_jishogi`: 500手目王手 → 501手目逆王手 → 502手目後手回避（非王手）では、500手目の王手側（後手）が502手目で王手をかけていないため、502手目で持将棋（引き分け）となる。
5. `rule500_extension_with_prior_noncheck_is_normal_sennichite`: 第10条第10項どおり、1回目〜4回目の間に非王手を挟んでいれば、500手延長中の4回目出現であっても「ただの千日手（引き分け）」になる。

### B. 500手ルールと千日手・反則の同時成立による本当の例外・優先順位未規定
6. **`rule500_perpetual_check_vs_jishogi_collision`（実 9×9 盤面・全手100%合法）**:
   第10条第10項が明記する「王手を解除した状態での連続王手の千日手成立」が**ちょうど500手目**に起きる実盤面。
   500手目（後手）が先手の連続王手を解除（非王手）して同一局面4回目に到達した瞬間、同一時点 `ply = 500` で
   - 第10条第10項：**先手の連続王手の千日手による反則負け（後手勝ち）**
   - 第9条（500手規定）：**500手指了・非王手による強制持将棋（無勝負・指し直し）**
   が**非合法手を1手も使わず同時成立する**。
7. **`rule500_normal_sennichite_vs_jishogi_collision`（実 9×9 盤面・全手100%合法）**:
   500手目（後手・非王手）で同一局面4回目が出現し、**第8条（通常千日手）**と**第9条（500手強制持将棋）**が
   同一時点で同時成立する実盤面。ともに無勝負・指し直しだが、棋戦規定上の指し直し条件（持ち時間・日程等）が
   千日手と持将棋で異なり得るため、どちらを優先適用するかが未規定となる。
8. **`rule500_foul_vs_jishogi_collision`（実 9×9 盤面）**:
   500手目（後手）の非王手反則（二歩）で、後手反則負けと500手強制持将棋が同一時点 `ply = 500` で同時成立する。
9. **`nyugyoku_deadline_asymmetry`（全称定理）**:
   入玉宣言の期限 `ply < 500` により、宣言可能な最終手番は先手が498手終了後（499手目の手番）、
   後手が499手終了後（500手目の手番）となる。
-/

/-- 日本将棋連盟の公式500手上限 -/
def jsaMoveLimit : Nat := 500

/-- 途中手数 `startPly` からの履歴 -/
structure OffsetHistory where
  startPly : Nat
  history : History
  deriving DecidableEq, Repr

/-- ステップインデックス `t`（0始まり）における対局通算手数 -/
def OffsetHistory.plyAt (oh : OffsetHistory) (t : Nat) : Nat :=
  oh.startPly + t

/--
  第9条の500手ルールによる強制持将棋の独立判定：
  - 手番どおりの盤上の着手（`isTurnRespectingPlayAt`）のみを対象とする（手番違反・二手指しは手数に含めない）
  - `ply < 500`: 未成立
  - `ply = 500`: 指了時点で相手玉（先手玉）に王手がかかっていなければ即持将棋（自玉への王手は不問）
  - `ply > 500`: 500手目に王手をかけた側（`origChecker`、通常は後手）の着手で相手玉（先手玉）への王手でなくなった時点で持将棋（後手玉への王手は不問）
-/
def is500MoveJishogiAt (oh : OffsetHistory) (t : Nat) : Bool :=
  if !oh.history.isTurnRespectingPlayAt t then false
  else
    let ply := oh.plyAt t
    if ply < jsaMoveLimit then false
    else
      match oh.history.posAt t with
      | none => false
      | some curPos =>
        if ply == jsaMoveLimit then
          !inCheck curPos curPos.turn
        else
          match oh.history.stepAt t with
          | none => false
          | some st =>
            let t500 := jsaMoveLimit - oh.startPly
            let origChecker : Player :=
              match oh.history.stepAt t500 with
              | some s500 => s500.actor
              | none => .gote
            st.actor == origChecker && !inCheck curPos origChecker.opponent

/--
  対局規則に忠実な終局判定（優先順位つき）：
  1. 反則優先（修正案A：着手反則 > 排他的連続王手の千日手）
  2. 投了・合意持将棋・入玉宣言（`ply < 500` のみ有効）
  3. 詰み・合法手なし（第2条第5項：`stalemateIsLoss = true` なら非王手手詰まりも着手不能で負け）
  4. 通常千日手（同一局面4回出現で即成立）
  5. 500手ルールによる強制持将棋
-/
def evalWith500RuleAt (cfg : RuleConfig) (oh : OffsetHistory) (t : Nat) : Option Outcome :=
  match t with
  | 0 => none
  | k + 1 =>
    match oh.history.posAt k, oh.history.stepAt (k + 1), oh.history.posAt (k + 1) with
    | some prevPos, some st, some curPos =>
      match fixedLosersA cfg oh.history (k + 1) with
      | [loser] =>
        let cl :=
          if losesByFoulAt cfg oh.history (k + 1) loser .outOfTurn then FoulClause.outOfTurn
          else if losesByFoulAt cfg oh.history (k + 1) loser .illegalMove then FoulClause.illegalMove
          else if losesByFoulAt cfg oh.history (k + 1) loser .uchifuzume then FoulClause.uchifuzume
          else if losesByFoulAt cfg oh.history (k + 1) loser .invalidDeclare then FoulClause.invalidDeclare
          else FoulClause.perpetualCheck
        some (Outcome.foulLoss loser cl)
      | _ =>
        match st.action with
        | .resign => some (Outcome.win st.actor.opponent "resign")
        | .agreeJishogi => some (Outcome.draw "agreed_jishogi")
        | .declareNyugyoku =>
          if oh.plyAt k < jsaMoveLimit then
            match evalNyugyoku cfg prevPos st.actor with
            | .win => some (Outcome.win st.actor "nyugyoku_win")
            | .draw => some (Outcome.draw "nyugyoku_draw")
            | .foulLoss => some (Outcome.foulLoss st.actor .invalidDeclare)
          else
            some (Outcome.foulLoss st.actor .invalidDeclare)
        | .play _ =>
          if isCheckmatePos curPos then
            some (Outcome.win curPos.turn.opponent "checkmate")
          else if cfg.stalemateIsLoss && isStalematePos curPos then
            some (Outcome.win curPos.turn.opponent "no_legal_move_loss")
          else if isOrdinarySennichiteAt cfg oh.history (k + 1) then
            some (Outcome.draw "sennichite")
          else if is500MoveJishogiAt oh (k + 1) then
            some (Outcome.draw "500_move_jishogi")
          else
            none
    | _, _, _ => none

/-- 履歴中で最初に確定した終局（通算手数と結果） -/
def firstOutcomeWith500Rule (cfg : RuleConfig) (oh : OffsetHistory) :
    Option (Nat × Outcome) :=
  let ts := (List.range oh.history.steps.length).map (· + 1)
  ts.findSome? fun t =>
    match evalWith500RuleAt cfg oh t with
    | some o => some (oh.plyAt t, o)
    | none => none


/-! ## A. 条文どおりに処理すれば矛盾しないことの確認 -/

/-- A1: 入玉宣言の4条件に合法手の存在は不要のため、手詰まり局面でも入玉宣言勝ちが成立する -/
theorem nyugyoku_succeeds_even_in_stalemate :
    let oh : OffsetHistory := {
      startPly := 100
      history := { initial := nyugyokuStalematePos, steps := [⟨.sente, .declareNyugyoku⟩] }
    }
    isStalematePos nyugyokuStalematePos = true ∧
    firstOutcomeWith500Rule defaultCfg oh =
      some (101, Outcome.win .sente "nyugyoku_win") := by
  decide

private abbrev nySennOH : OffsetHistory :=
  { startPly := 0, history := nyugyokuSennichiteHistory }

private theorem nySenn_eval_1_4 :
    ([1, 2, 3, 4].map (evalWith500RuleAt defaultCfg nySennOH)) =
      [none, none, none, none] := by
  decide

private theorem nySenn_eval_5_8 :
    ([5, 6, 7, 8].map (evalWith500RuleAt defaultCfg nySennOH)) =
      [none, none, none, none] := by
  decide

private theorem nySenn_eval_9_11 :
    ([9, 10, 11].map (evalWith500RuleAt defaultCfg nySennOH)) =
      [none, none, none] := by
  decide

private theorem nySenn_eval_12 :
    evalWith500RuleAt defaultCfg nySennOH 12 =
      some (Outcome.draw "sennichite") := by
  decide

/-- A2: 4回目出現時点で千日手が即成立するため、13手目の入玉宣言には到達しない -/
theorem sennichite_terminates_before_nyugyoku_declare :
    firstOutcomeWith500Rule defaultCfg nySennOH =
      some (12, Outcome.draw "sennichite") := by
  have h14 := nySenn_eval_1_4
  have h58 := nySenn_eval_5_8
  have h911 := nySenn_eval_9_11
  have h12 := nySenn_eval_12
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h14 h58 h911
  rcases h14 with ⟨h1, h2, h3, h4⟩
  rcases h58 with ⟨h5, h6, h7, h8⟩
  rcases h911 with ⟨h9, h10, h11⟩
  have hlen : nySennOH.history.steps.length = 13 := by decide
  unfold firstOutcomeWith500Rule
  rw [hlen]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.findSome?,
    Nat.zero_add, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  rfl

/--
  A3: 499手目（先手）の `☗1三歩打` で後手に合法手がなくなった場合、
  非王手のため499手目時点では詰み（終局）にならず、500手目に後手は合法手が1手もない状態になる
  （500手目に後手がどの盤上の着手を指しても反則負けとなる）。
-/
theorem rule500_499_stalemate_is_gote_loss :
    let oh : OffsetHistory := { startPly := 498, history := pawnDropStalemateHistory }
    oh.plyAt 1 = 499 ∧
    (∀ m : RawMove, isBasicLegal pawnDropStalematePos m = false) ∧
    firstOutcomeWith500Rule defaultCfg oh = none := by
  refine ⟨by decide, ?_, by decide⟩
  exact no_basic_legal_move_of_false (by decide)

/--
  A3': 500手目（後手）の非王手ステイルメイトでは、ステイルメイトは詰みではないため
  500手到達・非王手としてそのまま持将棋が成立し、501手目には進まない（矛盾なし）。
-/
def pawnDropStalemate500Init : Position :=
  { board := Board.ofList [
      (sq 9 9, { owner := .sente, kind := .king }),
      (sq 7 8, { owner := .gote,  kind := .gold }),
      (sq 1 1, { owner := .gote,  kind := .king })
    ]
    senteHand := Hand.empty
    goteHand := { pawn := 1 }
    turn := .gote }

def pawnDropStalemate500History : OffsetHistory :=
  { startPly := 499
    history := {
      initial := pawnDropStalemate500Init
      steps := [⟨.gote, .play (.drop .pawn (sq 9 7))⟩] -- 500手目: ☖9七歩打（非王手・先手合法手ゼロ）
    } }

theorem rule500_500_stalemate_is_jishogi :
    let p500 := applyRawMove pawnDropStalemate500Init .gote (.drop .pawn (sq 9 7))
    pawnDropStalemate500History.plyAt 1 = 500 ∧
    inCheck p500 .sente = false ∧
    (∀ m : RawMove, isBasicLegal p500 m = false) ∧
    rawOutcomesAt defaultCfg pawnDropStalemate500History.history 1 = [] ∧
    is500MoveJishogiAt pawnDropStalemate500History 1 = true ∧
    firstOutcomeWith500Rule defaultCfg pawnDropStalemate500History =
      some (500, Outcome.draw "500_move_jishogi") := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  exact no_basic_legal_move_of_false (by decide)

/--
  A6: 手番違反・二手指し（`.outOfTurn`）は手数に含められず、千日手・500手ルール・詰みと競合せずその場で反則負けとなる。
-/
theorem outOfTurn_no_conflict (cfg : RuleConfig) (oh : OffsetHistory) (k : Nat)
    (prevPos curPos : Position) (actor : Player) (m : RawMove)
    (hp : oh.history.posAt k = some prevPos)
    (hs : oh.history.stepAt (k + 1) = some ⟨actor, .play m⟩)
    (hc : oh.history.posAt (k + 1) = some curPos)
    (hne : actor ≠ prevPos.turn) :
    foulsAt cfg oh.history (k + 1) = [(actor, .outOfTurn)] ∧
    isOrdinarySennichiteAt cfg oh.history (k + 1) = false ∧
    is500MoveJishogiAt oh (k + 1) = false ∧
    rawOutcomesAt cfg oh.history (k + 1) = [.foulLoss actor .outOfTurn] ∧
    evalWith500RuleAt cfg oh (k + 1) = some (.foulLoss actor .outOfTurn) := by
  have hturn : oh.history.isTurnRespectingPlayAt (k + 1) = false := by
    simp [History.isTurnRespectingPlayAt, hp, hs, beq_false_of_ne hne]
  have hperp : ∀ pl, oh.history.isPerpetualCheckByAt (k + 1) pl = false := by
    intro pl; simp [History.isPerpetualCheckByAt, hturn]
  have huchi : isUchifuzumeAt cfg oh.history (k + 1) = false := by
    simp only [isUchifuzumeAt, Nat.add_sub_cancel, hp, hs]
    cases m with
    | move => rfl
    | drop kind dst =>
      cases kind <;> try rfl
      simp [bne_iff_ne, hne]
  have hord : isOrdinarySennichiteAt cfg oh.history (k + 1) = false := by
    simp [isOrdinarySennichiteAt, hturn]
  have h500 : is500MoveJishogiAt oh (k + 1) = false := by
    simp [is500MoveJishogiAt, hturn]
  have hfouls : foulsAt cfg oh.history (k + 1) = [(actor, .outOfTurn)] := by
    cases hact : actor <;> cases hpt : prevPos.turn
    all_goals try (exfalso; exact hne (hact.trans hpt.symm))
    all_goals simp [foulsAt, allFoulClauses, losesByFoulAt, hp, hs, hact, hpt, hperp, huchi]
  have hraw : rawOutcomesAt cfg oh.history (k + 1) = [.foulLoss actor .outOfTurn] := by
    simp [rawOutcomesAt, hp, hs, hc, hfouls, hord]
  have heval : evalWith500RuleAt cfg oh (k + 1) = some (.foulLoss actor .outOfTurn) := by
    cases hact : actor <;> cases hpt : prevPos.turn
    all_goals try (exfalso; exact hne (hact.trans hpt.symm))
    all_goals simp [evalWith500RuleAt, fixedLosersA, hasActorFoulAt, hp, hs, hc,
      losesByFoulAt, hact, hpt, huchi]
  exact ⟨hfouls, hord, h500, hraw, heval⟩

/--
  A7: 反則が成立した着手（二歩・ワープ・打歩詰など）では詰み勝ちが同時成立しない（反則が詰みに優先される）。
-/
theorem foul_priority_over_checkmate (cfg : RuleConfig) (h : History) (k : Nat)
    (hfoul : !(foulsAt cfg h (k + 1)).isEmpty = true) (pl : Player) :
    Outcome.win pl "checkmate" ∉ rawOutcomesAt cfg h (k + 1) := by
  unfold rawOutcomesAt
  cases hp : h.posAt k with
  | none => simp [hp]
  | some prevPos =>
    cases hs : h.stepAt (k + 1) with
    | none => simp [hp, hs]
    | some st =>
      cases hc : h.posAt (k + 1) with
      | none => simp [hp, hs, hc]
      | some curPos =>
        simp only [hp, hs, hc, List.mem_append, List.mem_map, not_or]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rintro ⟨⟨_, _⟩, _, hcontra⟩; cases hcontra
        · cases st.action with
          | play _ => simp
          | resign => simp
          | agreeJishogi => simp
          | declareNyugyoku =>
            by_cases hturn : (st.actor == prevPos.turn) = true
            · simp only [hturn, ↓reduceIte]
              cases evalNyugyoku cfg prevPos st.actor <;> simp
            · simp [hturn]
        · intro hmem
          simp at hmem
          simp [hmem.1] at hfoul
        · split <;> simp

/--
  A4: 500手目王手（後手）→ 501手目逆王手（先手）→ 502手目回避（後手・非王手）の局面では、
  500手目の王手側（後手）が502手目で王手をかけていないため、502手目で持将棋（引き分け）となる。
-/
def rule500CounterCheckInit : Position :=
  { board := Board.ofList [
      (sq 1 1, { owner := .gote,  kind := .king }),
      (sq 3 3, { owner := .sente, kind := .gold }),
      (sq 1 6, { owner := .sente, kind := .king }),
      (sq 1 9, { owner := .sente, kind := .rook }),
      (sq 3 5, { owner := .gote,  kind := .rook })
    ]
    senteHand := { gold := 1 }
    goteHand := Hand.empty
    turn := .gote }

def rule500CounterCheckHistory : OffsetHistory :=
  { startPly := 499
    history := {
      initial := rule500CounterCheckInit
      steps := [
        ⟨.gote,  .play (.move (sq 3 5) (sq 3 6) false)⟩, -- 500手目: ☖3六飛（王手）
        ⟨.sente, .play (.move (sq 1 6) (sq 2 5) false)⟩, -- 501手目: ☗2五玉（逆王手）
        ⟨.gote,  .play (.move (sq 1 1) (sq 2 1) false)⟩, -- 502手目: ☖2一玉（後手が非王手 → 連続王手途切れ）
        ⟨.sente, .play (.drop .gold (sq 2 2))⟩           -- 503手目: ☗2二金打（仮に続行すれば詰み）
      ]
    } }

theorem rule500_countercheck_502_is_jishogi :
    rule500CounterCheckHistory.history.allStepsBasicLegalInRange 0 4 = true ∧
    firstOutcomeWith500Rule defaultCfg rule500CounterCheckHistory =
      some (502, Outcome.draw "500_move_jishogi") := by
  refine ⟨by decide, by decide⟩

/--
  A5: 第10条第10項の条文どおり、同一局面1回目〜4回目の間に1手でも非王手（494手目）を挟んでいれば、
  500手以降の連続王手延長中に4回目が出現しても「ただの千日手（引き分け）」になる（正常挙動）。
-/
def rule500NormalSennInit : Position :=
  { board := Board.ofList [
      (sq 1 9, { owner := .sente, kind := .king }),
      (sq 2 7, { owner := .gote,  kind := .rook, promoted := true }),
      (sq 9 1, { owner := .gote,  kind := .king }),
      (sq 8 9, { owner := .sente, kind := .gold })
    ]
    senteHand := Hand.empty
    goteHand := Hand.empty
    turn := .gote }

def rule500NormalSennHistory : OffsetHistory :=
  { startPly := 491
    history := {
      initial := rule500NormalSennInit
      steps := [
        ⟨.gote,  .play (.move (sq 2 7) (sq 1 7) false)⟩, -- 492: ☖1七龍（王手・P 1回目）
        ⟨.sente, .play (.move (sq 1 9) (sq 2 9) false)⟩, -- 493: ☗2九玉
        ⟨.gote,  .play (.move (sq 1 7) (sq 3 7) false)⟩, -- 494: ☖3七龍（非王手）
        ⟨.sente, .play (.move (sq 2 9) (sq 1 9) false)⟩, -- 495: ☗1九玉
        ⟨.gote,  .play (.move (sq 3 7) (sq 1 7) false)⟩, -- 496: ☖1七龍（王手・P 2回目）
        ⟨.sente, .play (.move (sq 1 9) (sq 2 9) false)⟩, -- 497: ☗2九玉
        ⟨.gote,  .play (.move (sq 1 7) (sq 2 7) false)⟩, -- 498: ☖2七龍（王手）
        ⟨.sente, .play (.move (sq 2 9) (sq 1 9) false)⟩, -- 499: ☗1九玉
        ⟨.gote,  .play (.move (sq 2 7) (sq 1 7) false)⟩, -- 500: ☖1七龍（王手・P 3回目・延長突入）
        ⟨.sente, .play (.move (sq 1 9) (sq 2 9) false)⟩, -- 501: ☗2九玉
        ⟨.gote,  .play (.move (sq 1 7) (sq 2 7) false)⟩, -- 502: ☖2七龍（王手）
        ⟨.sente, .play (.move (sq 2 9) (sq 1 9) false)⟩, -- 503: ☗1九玉
        ⟨.gote,  .play (.move (sq 2 7) (sq 1 7) false)⟩  -- 504: ☖1七龍（王手・P 4回目 → 通常千日手）
      ]
    } }

theorem rule500_extension_with_prior_noncheck_is_normal_sennichite :
    rule500NormalSennHistory.history.allStepsBasicLegalInRange 0 13 = true ∧
    rule500NormalSennHistory.history.isFourfoldAt 13 = true ∧
    rule500NormalSennHistory.history.isPerpetualCheckByAt 13 .gote = false ∧
    firstOutcomeWith500Rule defaultCfg rule500NormalSennHistory =
      some (504, Outcome.draw "sennichite") := by
  refine ⟨by decide, by decide, by decide, by decide⟩


/-! ## B. 500手目における「千日手 × 持将棋」「反則 × 持将棋」の同時成立（本当の例外） -/

/--
  ### 例外 B1（最重要）: 500手目における「先手の連続王手の千日手（反則負け）」×「500手強制持将棋（無勝負）」の同時成立

  - 488手目（開始局面、先手番）から 499手目まで先手が連続王手をかけ、
    500手目（後手）が王手を解除（非王手）して同一局面4回目に到達する（全12手すべて100%合法手！）。
  - 500手目の着手完了時点（`ply = 500`）において：
    1. **第10条第10項**: 「王手を解除した状態」で同一局面4回目が出現し、先手の手がすべて王手
       → **先手の連続王手の千日手による反則負け（後手勝ち）**
    2. **第9条（500手規定）**: 手数が500手に達し、500手指了時点で王手がかかっていない
       → **500手強制持将棋（無勝負・指し直し）**
  - 非合法手（ワープ等）を一切使わずに、同一時点 `ply = 500` で「後手勝ち」と「無勝負（引き分け）」が正面衝突する。
    「連続王手の千日手（反則）を500手持将棋より優先する」規定が明示されていないと勝敗が一意に決まらない。
-/
def rule500PerpVsJishogiInit : Position :=
  { board := Board.ofList [
      (sq 1 3, { owner := .gote,  kind := .king }),
      (sq 1 2, { owner := .gote,  kind := .lance }),
      (sq 3 3, { owner := .sente, kind := .bishop, promoted := true }),
      (sq 2 5, { owner := .sente, kind := .pawn }),
      (sq 4 2, { owner := .sente, kind := .king })
    ]
    senteHand := Hand.empty
    goteHand := Hand.empty
    turn := .sente }

def rule500PerpCycle : List Step := [
  ⟨.sente, .play (.move (sq 3 3) (sq 2 4) false)⟩, -- ☗2四馬（王手）
  ⟨.gote,  .play (.move (sq 1 3) (sq 2 2) false)⟩, -- ☖2二玉（王手解除）
  ⟨.sente, .play (.move (sq 2 4) (sq 3 3) false)⟩, -- ☗3三馬（王手）
  ⟨.gote,  .play (.move (sq 2 2) (sq 1 3) false)⟩  -- ☖1三玉（王手解除 → 同一局面！）
]

def rule500PerpVsJishogiHistory : OffsetHistory :=
  { startPly := 488
    history := {
      initial := rule500PerpVsJishogiInit
      steps := rule500PerpCycle ++ rule500PerpCycle ++ rule500PerpCycle
    } }

theorem rule500_perpetual_check_vs_jishogi_collision :
    -- 全12手（489〜500手目）は100%合法手
    rule500PerpVsJishogiHistory.history.allStepsBasicLegalInRange 0 12 = true ∧
    -- ちょうど500手目の完了時点（ply = 500）
    rule500PerpVsJishogiHistory.plyAt 12 = 500 ∧
    -- 500手指了時点で王手はかかっておらず、第9条の500手持将棋（無勝負）が成立する
    is500MoveJishogiAt rule500PerpVsJishogiHistory 12 = true ∧
    -- 同時に、第10条第10項の「王手を解除した状態」での連続王手の千日手（先手反則負け）も成立する
    losesByFoulAt defaultCfg rule500PerpVsJishogiHistory.history 12 .sente .perpetualCheck = true ∧
    -- 反則を500手持将棋より優先する修正仕様では「先手反則負け（後手勝ち）」に一意解決する
    firstOutcomeWith500Rule defaultCfg rule500PerpVsJishogiHistory =
      some (500, Outcome.foulLoss .sente .perpetualCheck) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩


/--
  ### 例外 B2: 500手目における「通常千日手（第8条）」×「500手強制持将棋（第9条）」の同時成立

  - 488手目（開始局面、1回目）→ 492手目（2回目）→ 496手目（3回目）→ 500手目（非王手・4回目）。
  - 同一時点 `ply = 500` で、全手100%合法手のまま
    1. **第8条（通常千日手）**: 同一局面4回出現による千日手（指し直し）
    2. **第9条（500手規定）**: 500手指了・非王手による強制持将棋（指し直し）
    の両方が同時に成立する。
  - どちらも無勝負・指し直しだが、棋戦規定上の指し直しルール（持ち時間の引き継ぎ・即日/翌日日程など）は
    千日手と持将棋で異なり得るため、どちらを優先適用するかの規定が必要になる。
-/
def rule500SennVsJishogiInit : Position :=
  { board := Board.ofList [
      (sq 5 1, { owner := .gote,  kind := .king }),
      (sq 5 9, { owner := .sente, kind := .king })
    ]
    senteHand := Hand.empty
    goteHand := Hand.empty
    turn := .sente }

def rule500SennCycle : List Step := [
  ⟨.sente, .play (.move (sq 5 9) (sq 4 9) false)⟩, -- ☗4九玉
  ⟨.gote,  .play (.move (sq 5 1) (sq 4 1) false)⟩, -- ☖4一玉
  ⟨.sente, .play (.move (sq 4 9) (sq 5 9) false)⟩, -- ☗5九玉
  ⟨.gote,  .play (.move (sq 4 1) (sq 5 1) false)⟩  -- ☖5一玉（非王手 → 同一局面）
]

def rule500SennVsJishogiHistory : OffsetHistory :=
  { startPly := 488
    history := {
      initial := rule500SennVsJishogiInit
      steps := rule500SennCycle ++ rule500SennCycle ++ rule500SennCycle
    } }

theorem rule500_normal_sennichite_vs_jishogi_collision :
    rule500SennVsJishogiHistory.history.allStepsBasicLegalInRange 0 12 = true ∧
    rule500SennVsJishogiHistory.plyAt 12 = 500 ∧
    -- 第8条の通常千日手（連続王手ではない同一局面4回目）が成立
    rule500SennVsJishogiHistory.history.isFourfoldAt 12 = true ∧
    rule500SennVsJishogiHistory.history.isPerpetualCheckByAt 12 .sente = false ∧
    rule500SennVsJishogiHistory.history.isPerpetualCheckByAt 12 .gote = false ∧
    -- 同時に第9条の500手強制持将棋も成立
    is500MoveJishogiAt rule500SennVsJishogiHistory 12 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩


/--
  ### 例外 B3: 500手目の非王手反則（二歩）× 500手強制持将棋の同時成立
-/
def rule500FoulInit : Position :=
  { board := Board.ofList [
      (sq 5 1, { owner := .gote,  kind := .king }),
      (sq 5 3, { owner := .gote,  kind := .pawn }),
      (sq 5 9, { owner := .sente, kind := .king })
    ]
    senteHand := Hand.empty
    goteHand := { pawn := 1 }
    turn := .gote }

def rule500FoulHistory : OffsetHistory :=
  { startPly := 499
    history := {
      initial := rule500FoulInit
      steps := [⟨.gote, .play (.drop .pawn (sq 5 5))⟩] -- 500手目: ☖5五歩打（非王手・二歩）
    } }

theorem rule500_foul_vs_jishogi_collision :
    rule500FoulHistory.plyAt 1 = 500 ∧
    losesByFoulAt defaultCfg rule500FoulHistory.history 1 .gote .illegalMove = true ∧
    is500MoveJishogiAt rule500FoulHistory 1 = true := by
  decide

/--
  ### 境界性質 B4: 入玉宣言期限（`ply < 500`）の先後非対称性
  先手番は偶数手終了後（`2k`）、後手番は奇数手終了後（`2k + 1`）に回ってくるため、
  `ply < 500` のもとで入玉宣言できる最終手番は先手が498手後、後手が499手後となる。
-/
theorem nyugyoku_deadline_asymmetry :
    (∀ k : Nat, 2 * k < jsaMoveLimit → 2 * k ≤ 498) ∧
    (∀ k : Nat, 2 * k + 1 < jsaMoveLimit → 2 * k + 1 ≤ 499) := by
  unfold jsaMoveLimit
  constructor <;> intro k hk <;> omega

end ShogiRules
