import ShogiRules.BoardTheorems

namespace ShogiRules

/-!
# 日本将棋連盟・対局規定の例外・矛盾・未規定の形式導出

本モジュールでは、実 9×9 将棋盤（および抽象遷移モデル）の上で、
対局規定の文面を素直に形式化したときに導出される例外を Lean 4 の定理として機械証明する。

## 導出する例外一覧

1. **`ymg_aq_double_loss`（実 9×9 盤面）**:
   `@ymg_aq` の具体例（`fig.1`〜`fig.4`〜`☖1三玉` ワープ）。
   非合法手の着手完了時点と、連続王手の千日手の4回目成立時点が厳密に一致し、
   時系列優先主義のもとで**両者負け**が成立する。
2. **`last_judgement_uchifuzume`（実 9×9 盤面）**:
   縫田光司『最後の審判』型の構造を実 9×9 盤面上で構成。
   後手の逆王手歩打ちに対する先手の唯一の基礎合法回避手が「先手の連続王手の千日手」になるとき、
   **29手目の歩打ちが打ち歩詰めになり、後手が反則負けとなる**。
3. **`pawn_drop_stalemate_gap`（実 9×9 盤面）**:
   王手がかかっていないのに合法手が1手も存在しない「打ち歩手詰まり（ステイルメイト）」を実盤面で構成。
   厳密な「王手必須の詰み定義」のままでは、**合法手ゼロかつ終局裁定ゼロ（全域性の破綻）**が生じる。
4. **`stalemate_vs_nyugyoku_win_collision`（実 9×9 盤面）**:
   先手が王手なしで合法手ゼロ（ステイルメイト）でありながら、同時に日本将棋連盟24点法の
   入玉宣言勝ち条件（玉が敵陣、敵陣21枚≥10枚、34点≥31点、非王手）をすべて満たす実盤面を構成。
   「手詰まり＝負け」を採用すると**同一局面で先手負けと先手勝ちが衝突する**。
5. **`sennichite_vs_nyugyoku_win_collision`（実 9×9 盤面）**:
   後手の合法手で同一局面4回目（通常千日手・引き分け）が成立する局面が、同時に手番側（先手）の
   入玉宣言勝ち（31点以上）の条件をすべて満たす実盤面。優先順位の明示が不可欠であることを示す。
6. **`retroactive_observation_non_uniqueness`（実 9×9 盤面）**:
   未発見の反則（先手二歩）の直後に後手が投了した同一棋譜について、
   「終局前に発覚すれば遡及して先手負け、終局後に発覚すれば不遡及で先手勝ち」となり、
   棋譜のみからは勝敗が一意に定まらないことを示す。
7. **`mutual_perpetual_check_double_loss`（抽象モデル）**:
   連続王手の千日手の条文に「一方のみ（排他的論理和）」の条件がない場合、
   非合法手を一切使わなくても、相互逆王手ループによって**両者負け**が導出されることを示す。
-/

def defaultCfg : RuleConfig := {}

/-! ## 例外1: `@ymg_aq` の両者負け（実 9×9 盤面・ツイート完全再現） -/

/-- `https://x.com/ymg_aq/status/1209326651953172480` の fig.1 局面 -/
def ymgFig1 : Position :=
  { board := Board.ofList [
      (sq 1 2, { owner := .gote,  kind := .lance  }),
      (sq 2 3, { owner := .gote,  kind := .king   }),
      (sq 2 4, { owner := .sente, kind := .bishop }),
      (sq 2 5, { owner := .sente, kind := .pawn   }),
      (sq 4 2, { owner := .sente, kind := .king   })
    ]
    senteHand := Hand.empty
    goteHand := { rook := 2, bishop := 1, gold := 4, silver := 4, knight := 4, lance := 3, pawn := 17 }
    turn := .sente }

/-- fig.1 → fig.2（3回） → fig.3 → fig.4 → ☖1三玉（1一からの非合法ワープ）までの18手 -/
def ymgHistory : History :=
  { initial := ymgFig1
    steps := [
      -- 1..2: ☗3三角成 ☖1三玉 (fig.2: 1回目)
      ⟨.sente, .play (.move (sq 2 4) (sq 3 3) true)⟩,
      ⟨.gote,  .play (.move (sq 2 3) (sq 1 3) false)⟩,
      -- 3..6: ☗2四馬 ☖2二玉 ☗3三馬 ☖1三玉 (fig.2: 2回目)
      ⟨.sente, .play (.move (sq 3 3) (sq 2 4) false)⟩,
      ⟨.gote,  .play (.move (sq 1 3) (sq 2 2) false)⟩,
      ⟨.sente, .play (.move (sq 2 4) (sq 3 3) false)⟩,
      ⟨.gote,  .play (.move (sq 2 2) (sq 1 3) false)⟩,
      -- 7..10: ☗2四馬 ☖2二玉 ☗3三馬 ☖1三玉 (fig.2: 3回目)
      ⟨.sente, .play (.move (sq 3 3) (sq 2 4) false)⟩,
      ⟨.gote,  .play (.move (sq 1 3) (sq 2 2) false)⟩,
      ⟨.sente, .play (.move (sq 2 4) (sq 3 3) false)⟩,
      ⟨.gote,  .play (.move (sq 2 2) (sq 1 3) false)⟩,
      -- 11..14: ☗2四馬 ☖2二玉 ☗3三馬 ☖2一玉 (fig.3)
      ⟨.sente, .play (.move (sq 3 3) (sq 2 4) false)⟩,
      ⟨.gote,  .play (.move (sq 1 3) (sq 2 2) false)⟩,
      ⟨.sente, .play (.move (sq 2 4) (sq 3 3) false)⟩,
      ⟨.gote,  .play (.move (sq 2 2) (sq 2 1) false)⟩,
      -- 15..17: ☗3二馬 ☖1一玉 ☗3三馬 (fig.4)
      ⟨.sente, .play (.move (sq 3 3) (sq 3 2) false)⟩,
      ⟨.gote,  .play (.move (sq 2 1) (sq 1 1) false)⟩,
      ⟨.sente, .play (.move (sq 3 2) (sq 3 3) false)⟩,
      -- 18: ☖1三玉（1一から1三へのワープ：非合法手、かつ結果局面が fig.2 の4回目！）
      ⟨.gote,  .play (.move (sq 1 1) (sq 1 3) false)⟩
    ] }

theorem ymg_first_17_steps_legal :
    ymgHistory.allStepsBasicLegalInRange 0 17 = true := by
  decide

theorem ymg_pos18_equals_fig2 :
    ymgHistory.posAt 18 = ymgHistory.posAt 2 := by
  decide

theorem ymg_aq_double_loss :
    firstFoulTime defaultCfg ymgHistory = some 18 ∧
    losesByFoulAt defaultCfg ymgHistory 18 .gote .illegalMove = true ∧
    losesByFoulAt defaultCfg ymgHistory 18 .sente .perpetualCheck = true ∧
    isDoubleLoss defaultCfg ymgHistory = true := by
  decide

/-- 存在定理としての表現：時系列優先主義のもとで両者負けとなる実盤面履歴が存在する -/
theorem exists_double_loss_real_board :
    ∃ h : History, isDoubleLoss defaultCfg h = true :=
  ⟨ymgHistory, ymg_aq_double_loss.2.2.2⟩


/-! ## 例外2: 『最後の審判』型の打ち歩詰め（打ち歩詰め × 連続王手の千日手、実 9×9 盤面） -/

/--
  実 9×9 盤面による『最後の審判』型ループの基準局面 `P`（後手番）。
  - 2三 ☖玉（4三 ☗龍による王手中）
  - 4四 ☗玉（2五☖角・6五☖角・3五☖飛・3六☖金により、4三への歩打ちに対する逃げ道が ☗4三同龍 のみ）
  - 先手持駒：歩1、後手持駒：なし
-/
def lastJudgementBasePos : Position :=
  { board := Board.ofList [
      (sq 2 3, { owner := .gote,  kind := .king }),
      (sq 4 3, { owner := .sente, kind := .rook, promoted := true }),
      (sq 4 4, { owner := .sente, kind := .king }),
      (sq 2 5, { owner := .gote,  kind := .bishop }),
      (sq 6 5, { owner := .gote,  kind := .bishop }),
      (sq 3 5, { owner := .gote,  kind := .rook }),
      (sq 3 6, { owner := .gote,  kind := .gold })
    ]
    senteHand := { pawn := 1 }
    goteHand := Hand.empty
    turn := .gote }

/-- 10手で `lastJudgementBasePos` に戻る、先手の全手が王手となる1周分の手順 -/
def lastJudgementCycle : List Step := [
  ⟨.gote,  .play (.move (sq 2 3) (sq 1 2) false)⟩, -- 1. ☖1二玉
  ⟨.sente, .play (.move (sq 4 3) (sq 5 2) false)⟩, -- 2. ☗5二龍（王手）
  ⟨.gote,  .play (.move (sq 1 2) (sq 1 1) false)⟩, -- 3. ☖1一玉
  ⟨.sente, .play (.move (sq 5 2) (sq 5 1) false)⟩, -- 4. ☗5一龍（王手）
  ⟨.gote,  .play (.move (sq 1 1) (sq 2 2) false)⟩, -- 5. ☖2二玉
  ⟨.sente, .play (.drop .pawn (sq 2 3))⟩,          -- 6. ☗2三歩打（王手）
  ⟨.gote,  .play (.move (sq 2 2) (sq 2 3) false)⟩, -- 7. ☖2三同玉
  ⟨.sente, .play (.move (sq 5 1) (sq 5 3) false)⟩, -- 8. ☗5三龍（王手）
  ⟨.gote,  .play (.drop .pawn (sq 4 3))⟩,          -- 9. ☖4三歩打（合駒かつ逆王手！）
  ⟨.sente, .play (.move (sq 5 3) (sq 4 3) false)⟩  -- 10. ☗4三同龍（唯一の逃げ手、王手で P に戻る）
]

/-- 3周分（30手）の履歴。t=0, 10, 20 で同一局面3回、t=29 が問題の ☖4三歩打、t=30 が唯一の逃げ手 ☗4三同龍 -/
def lastJudgementHistory : History :=
  { initial := lastJudgementBasePos
    steps := lastJudgementCycle ++ lastJudgementCycle ++ lastJudgementCycle }

/-- 30手すべてが盤面上の基礎合法手である -/
theorem last_judgement_all_basic_legal :
    lastJudgementHistory.allStepsBasicLegalInRange 0 30 = true := by
  decide

/-- t=29 の ☖4三歩打 に対し、先手の基礎合法な逃げ手は ☗4三同龍 の1手しか存在しない -/
theorem last_judgement_unique_escape :
    (lastJudgementHistory.posAt 29).map (fun p29 =>
      ((allCandidateMoves p29).filter (isBasicLegal p29)).eraseDups) =
      some [RawMove.move (sq 5 3) (sq 4 3) false] := by
  decide

/-- ☗同龍と取ると先手が連続王手の千日手で負けるため、直前の☖4三歩打が打ち歩詰め。 -/
theorem last_judgement_uchifuzume (cfg : RuleConfig) :
    lastJudgementHistory.isPerpetualCheckByAt 30 .sente = true ∧
    firstFoulTime cfg lastJudgementHistory = some 29 ∧
    foulLosersAt cfg lastJudgementHistory 29 = [.gote] ∧
    losesByFoulAt cfg lastJudgementHistory 29 .gote .uchifuzume = true := by
  rcases cfg with ⟨counter, stale, scoring⟩
  cases counter <;> cases stale <;> cases scoring <;> decide

/-! ## 例外3: 王手なしの「打ち歩手詰まり（ステイルメイト）」（実 9×9 盤面） -/

def pawnDropStalemateInit : Position :=
  { board := Board.ofList [
      (sq 1 1, { owner := .gote,  kind := .king }),
      (sq 3 2, { owner := .sente, kind := .gold }),
      (sq 9 9, { owner := .sente, kind := .king })
    ]
    senteHand := { pawn := 1 }
    goteHand := Hand.empty
    turn := .sente }

def pawnDropStalemateHistory : History :=
  { initial := pawnDropStalemateInit
    steps := [⟨.sente, .play (.drop .pawn (sq 1 3))⟩] }

def pawnDropStalematePos : Position :=
  applyRawMove pawnDropStalemateInit .sente (.drop .pawn (sq 1 3))

/--
  第2条第5項（詰み＝次にどのように応対しても玉が取られることを防げない状態）と
  第10条第1項三号（打ち歩詰め＝持ち駒の歩を打って解除不能な「王手」をかける行為）の確認：
  - `☗1三歩打` により後手の全合法手が消滅するが、王手ではないため詰みでも打ち歩詰めでもない
  - 既定設定（`stalemateIsLoss = false`）ではこの手では終局せず、次の手番の後手に合法手が1手もない状態になる
  - 仮にステイルメイトを即負けとする設定（`stalemateIsLoss = true`）では即座に先手勝ちとなる
-/
theorem pawn_drop_stalemate_gap :
    let cfgStalemateLoss : RuleConfig := { stalemateIsLoss := true }
    -- ☗1三歩打 は基礎合法手かつ、王手でないため第10条の打ち歩詰めではない
    isBasicLegal pawnDropStalemateInit (.drop .pawn (sq 1 3)) = true ∧
    isUchifuzumeAt defaultCfg pawnDropStalemateHistory 1 = false ∧
    -- 結果局面では後手玉に王手がかかっていない
    inCheck pawnDropStalematePos .gote = false ∧
    -- しかし後手にはあらゆる RawMove について基礎合法手が1手も存在しない
    (∀ m : RawMove, isBasicLegal pawnDropStalematePos m = false) ∧
    -- 既定設定（ステイルメイトは詰みではない）ではこの時点では終局しない
    rawOutcomesAt defaultCfg pawnDropStalemateHistory 1 = [] ∧
    -- ステイルメイトを即負けとする設定では先手勝ちとなる
    rawOutcomesAt cfgStalemateLoss pawnDropStalemateHistory 1 = [Outcome.win .sente "no_legal_move_loss"] := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  exact no_basic_legal_move_of_false (by decide)


/-! ## 例外4: ステイルメイト（合法手ゼロ）× 入玉宣言勝ち（34点）の衝突（実 9×9 盤面） -/

/--
  先手の駒は敵陣（1〜3段目）に玉＋21枚（4金・3銀・1角・9歩・4香）、持ち駒に歩9枚。
  - 全40駒の上限内（玉2・金4・銀3・角1・香4・歩18、残りは後手持駒）
  - 行き所のない駒なし
  - 9筋すべてに未成の歩があるため持ち歩9枚はすべて二歩で打てず、盤上の22枚も一切動けない
  - 先手玉（1一）には王手がかかっていない
  - 入玉宣言法の点数：4×1 + 3×1 + 1×5 + 9×1 + 4×1 + 持歩9×1 = 34点（≥31点：24点法勝ち）
-/
def nyugyokuStalematePos : Position :=
  { board := Board.ofList [
      (sq 1 1, { owner := .sente, kind := .king }),
      (sq 2 1, { owner := .sente, kind := .gold }),
      (sq 3 1, { owner := .sente, kind := .gold }),
      (sq 4 1, { owner := .sente, kind := .gold }),
      (sq 5 1, { owner := .sente, kind := .gold }),
      (sq 6 1, { owner := .sente, kind := .silver }),
      (sq 7 1, { owner := .sente, kind := .silver }),
      (sq 8 1, { owner := .sente, kind := .silver }),
      (sq 9 1, { owner := .sente, kind := .bishop }),
      (sq 1 2, { owner := .sente, kind := .pawn }),
      (sq 2 2, { owner := .sente, kind := .pawn }),
      (sq 3 2, { owner := .sente, kind := .pawn }),
      (sq 4 2, { owner := .sente, kind := .pawn }),
      (sq 5 2, { owner := .sente, kind := .pawn }),
      (sq 6 2, { owner := .sente, kind := .pawn }),
      (sq 7 2, { owner := .sente, kind := .pawn }),
      (sq 8 2, { owner := .sente, kind := .pawn }),
      (sq 9 2, { owner := .sente, kind := .pawn }),
      (sq 1 3, { owner := .sente, kind := .lance }),
      (sq 2 3, { owner := .sente, kind := .lance }),
      (sq 3 3, { owner := .sente, kind := .lance }),
      (sq 4 3, { owner := .sente, kind := .lance }),
      (sq 9 9, { owner := .gote,  kind := .king })
    ]
    senteHand := { pawn := 9 }
    goteHand := { rook := 2, bishop := 1, silver := 1, knight := 4 }
    turn := .sente }

/--
  ステイルメイト × 入玉宣言勝ち衝突定理：
  同一の実 9×9 局面 `nyugyokuStalematePos` において、
  先手は「非王手かつ全 `RawMove` について合法手ゼロ（ステイルメイト）」であると同時に、
  「日本将棋連盟24点法の入玉宣言勝ち（敵陣21枚、34点）」を完全に満たす。
  「合法手なし＝負け」と「入玉宣言＝勝ち」の優先順位を明示しないと矛盾する。
-/
theorem stalemate_vs_nyugyoku_win_collision :
    inCheck nyugyokuStalematePos .sente = false ∧
    (∀ m : RawMove, isBasicLegal nyugyokuStalematePos m = false) ∧
    enemyCampPieceCount nyugyokuStalematePos .sente = 21 ∧
    nyugyokuScore nyugyokuStalematePos .sente = 34 ∧
    evalNyugyoku defaultCfg nyugyokuStalematePos .sente = .win := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  exact no_basic_legal_move_of_false (by decide)


/-! ## 例外5: 通常千日手（同一局面4回目）× 入玉宣言勝ちの競合（実 9×9 盤面） -/

/-- 13駒だけで敵陣10枚・31点（24点法勝ち）を満たし、8八☗金 を往復できる軽量実盤面 -/
def nyugyokuSennichiteInit : Position :=
  { board := Board.ofList [
      (sq 1 1, { owner := .sente, kind := .king }),
      (sq 2 1, { owner := .sente, kind := .rook }),
      (sq 3 1, { owner := .sente, kind := .rook }),
      (sq 4 1, { owner := .sente, kind := .bishop }),
      (sq 5 1, { owner := .sente, kind := .bishop }),
      (sq 1 2, { owner := .sente, kind := .gold }),
      (sq 2 2, { owner := .sente, kind := .gold }),
      (sq 3 2, { owner := .sente, kind := .gold }),
      (sq 4 2, { owner := .sente, kind := .silver }),
      (sq 5 2, { owner := .sente, kind := .silver }),
      (sq 6 2, { owner := .sente, kind := .silver }),
      (sq 7 8, { owner := .sente, kind := .gold }),
      (sq 9 9, { owner := .gote,  kind := .king })
    ]
    senteHand := { pawn := 5 }
    goteHand := { silver := 1, knight := 4, lance := 4, pawn := 13 }
    turn := .sente }

def nyugyokuSennichiteCycle : List Step := [
  ⟨.sente, .play (.move (sq 7 8) (sq 6 8) false)⟩,
  ⟨.gote,  .play (.move (sq 9 9) (sq 8 9) false)⟩,
  ⟨.sente, .play (.move (sq 6 8) (sq 7 8) false)⟩,
  ⟨.gote,  .play (.move (sq 8 9) (sq 9 9) false)⟩
]

/-- 12手で通常千日手（4回目）成立、直後の手番で先手が入玉宣言する場合の13手履歴 -/
def nyugyokuSennichiteHistory : History :=
  { initial := nyugyokuSennichiteInit
    steps := nyugyokuSennichiteCycle ++ nyugyokuSennichiteCycle ++ nyugyokuSennichiteCycle ++
             [⟨.sente, .declareNyugyoku⟩] }

theorem sennichite_vs_nyugyoku_win_collision :
    nyugyokuSennichiteHistory.allStepsBasicLegalInRange 0 12 = true ∧
    -- t=12 時点で通常千日手（引き分け）が成立している
    rawOutcomesAt defaultCfg nyugyokuSennichiteHistory 12 = [Outcome.draw "sennichite"] ∧
    -- 同時にその局面は先手番で、入玉宣言勝ち（敵陣10枚・31点）の条件を完全に満たしている
    enemyCampPieceCount nyugyokuSennichiteInit .sente = 10 ∧
    nyugyokuScore nyugyokuSennichiteInit .sente = 31 ∧
    evalNyugyoku defaultCfg nyugyokuSennichiteInit .sente = .win ∧
    -- そのため t=13 で宣言すると「引き分け（t=12）」と「先手勝ち（t=13）」が競合する
    Outcome.win .sente "nyugyoku_win" ∈ rawOutcomesAt defaultCfg nyugyokuSennichiteHistory 13 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩


/-! ## 例外6: 反則の遡及規定 × 終局確定後の不遡及による勝敗非一意性（実 9×9 盤面） -/

/--
  t=1 で先手が二歩（未発見）、t=2 で後手が投了した棋譜。
  - 終局前（t=1..2 の間）に反則指摘が入った場合：t=1 に遡及して先手反則負け（後手勝ち）。
  - 終局確定後（投了成立後）に発覚した場合：終局が覆らず後手投了負け（先手勝ち）。
  盤面履歴（棋譜）だけでは勝者が決まらず、反則発覚のタイミングという盤外事象に依存する。
-/
def nifuResignInit : Position :=
  { board := Board.ofList [
      (sq 5 1, { owner := .gote,  kind := .king }),
      (sq 5 9, { owner := .sente, kind := .king }),
      (sq 5 7, { owner := .sente, kind := .pawn })
    ]
    senteHand := { pawn := 1 }
    goteHand := Hand.empty
    turn := .sente }

def nifuResignHistory : History :=
  { initial := nifuResignInit
    steps := [
      ⟨.sente, .play (.drop .pawn (sq 5 5))⟩, -- t=1: 先手二歩（反則）
      ⟨.gote,  .resign⟩                        -- t=2: 後手投了（終局）
    ] }

/-- 観測モデル：反則が終局前に指摘されたか（`detectedBeforeEnd`）による勝者関数 -/
def winnerWithObservation (cfg : RuleConfig) (h : History) (detectedBeforeEnd : Bool) : Option Player :=
  if detectedBeforeEnd then
    match firstFoulTime cfg h with
    | some t =>
      match foulLosersAt cfg h t with
      | [loser] => some loser.opponent
      | _ => none
    | none => none
  else
    -- 終局イベント（投了）が先に確定し、過去の反則は遡及しない
    match h.steps.getLast? with
    | some ⟨actor, .resign⟩ => some actor.opponent
    | _ => none

theorem retroactive_observation_non_uniqueness :
    losesByFoulAt defaultCfg nifuResignHistory 1 .sente .illegalMove = true ∧
    Outcome.win .sente "resign" ∈ rawOutcomesAt defaultCfg nifuResignHistory 2 ∧
    winnerWithObservation defaultCfg nifuResignHistory true = some .gote ∧
    winnerWithObservation defaultCfg nifuResignHistory false = some .sente := by
  decide


/-! ## 例外7: 双方連続王手の千日手（抽象モデルにおける非合法手なしの両者負け） -/

/--
  盤面の詳細を抽象化したモデル。
  連続王手の千日手の規定が「片方の手がすべて王手ならその側が反則負け」とだけ書かれ、
  「一方のみ（相手は非王手を含む）」という排他条件を欠く場合、
  双方が交互に逆王手をかけ合う4回反復ループでは、非合法手を1手も指さずに両者負けが導出される。
-/
structure AbstractStep where
  actor : Player
  isLegal : Bool
  givesCheck : Bool
  posId : Nat
  deriving DecidableEq, Repr

def abstractPerpetualCheckBy (steps : List AbstractStep) (initPos : Nat) (checker : Player) : Bool :=
  let positions := initPos :: steps.map (·.posId)
  let lastPos := positions.getLast!
  let reps := positions.countP (· == lastPos)
  if reps ≥ 4 then
    let mySteps := steps.filter (·.actor == checker)
    !mySteps.isEmpty && mySteps.all (·.givesCheck)
  else false

def mutualCheckCycle : List AbstractStep := [
  { actor := .sente, isLegal := true, givesCheck := true, posId := 1 },
  { actor := .gote,  isLegal := true, givesCheck := true, posId := 0 }
]

def mutualCheckHistory : List AbstractStep :=
  mutualCheckCycle ++ mutualCheckCycle ++ mutualCheckCycle

/--
  抽象モデル上の定理：すべての手が合法（`isLegal = true`）であるにもかかわらず、
  排他条件を欠いた連続王手の千日手規定では先手・後手の両方が反則負けとなる。
  これは「着手反則を優先する（修正案A）」だけでは両者負けを一般に防げないことを示す。
-/
theorem mutual_perpetual_check_double_loss :
    mutualCheckHistory.all (·.isLegal) = true ∧
    abstractPerpetualCheckBy mutualCheckHistory 0 .sente = true ∧
    abstractPerpetualCheckBy mutualCheckHistory 0 .gote = true := by
  decide


/-!
## 例外8: 基礎合法手のみによる実 9×9 盤面の「両者負け」（打ち歩詰め × 連続王手の千日手の同時成立）

修正案Bを素朴に「一連の手順がすべて基礎合法手であること」とだけ定めたときに見つかる新たな例外。
『最後の審判』型の10手ループの起点を `☖4三歩打` の直後（局面 `Q`、先手番）にずらして3周（30手）進めると、
- 1手目〜30手目はすべてワープも二歩も含まない完全な基礎合法手である
- t=30 の後手の `☖4三歩打` の着手完了時点で：
  1. 局面 `Q` が4回目（t=0, 10, 20, 30）に達し、その間の先手の手はすべて王手 → **先手が連続王手の千日手で反則負け**
  2. 同時に、先手の唯一の逃げ手 `☗4三同龍` が
     先手の連続王手の千日手（局面 `P` の4回目）になるため、後手の `☖4三歩打` 自体が **打ち歩詰めで反則負け**
結果として、**非合法手（ワープ等）を1手も使わない実 9×9 盤面上で、時系列優先の最初の反則時点 t=30 において両者負けが成立する**。
-/

def legalDoubleLossInitPos : Position :=
  { board := Board.ofList [
      (sq 2 3, { owner := .gote,  kind := .king }),
      (sq 4 3, { owner := .gote,  kind := .pawn }),
      (sq 5 3, { owner := .sente, kind := .rook, promoted := true }),
      (sq 4 4, { owner := .sente, kind := .king }),
      (sq 2 5, { owner := .gote,  kind := .bishop }),
      (sq 6 5, { owner := .gote,  kind := .bishop }),
      (sq 3 5, { owner := .gote,  kind := .rook }),
      (sq 3 6, { owner := .gote,  kind := .gold })
    ]
    senteHand := Hand.empty
    goteHand := Hand.empty
    turn := .sente }

def legalDoubleLossCycle : List Step := [
  ⟨.sente, .play (.move (sq 5 3) (sq 4 3) false)⟩, -- 1. ☗4三同龍（王手 → P）
  ⟨.gote,  .play (.move (sq 2 3) (sq 1 2) false)⟩, -- 2. ☖1二玉
  ⟨.sente, .play (.move (sq 4 3) (sq 5 2) false)⟩, -- 3. ☗5二龍（王手）
  ⟨.gote,  .play (.move (sq 1 2) (sq 1 1) false)⟩, -- 4. ☖1一玉
  ⟨.sente, .play (.move (sq 5 2) (sq 5 1) false)⟩, -- 5. ☗5一龍（王手）
  ⟨.gote,  .play (.move (sq 1 1) (sq 2 2) false)⟩, -- 6. ☖2二玉
  ⟨.sente, .play (.drop .pawn (sq 2 3))⟩,          -- 7. ☗2三歩打（王手）
  ⟨.gote,  .play (.move (sq 2 2) (sq 2 3) false)⟩, -- 8. ☖2三同玉
  ⟨.sente, .play (.move (sq 5 1) (sq 5 3) false)⟩, -- 9. ☗5三龍（王手）
  ⟨.gote,  .play (.drop .pawn (sq 4 3))⟩           -- 10. ☖4三歩打（合駒逆王手 → Q）
]

def legalDoubleLossHistory : History :=
  { initial := legalDoubleLossInitPos
    steps := legalDoubleLossCycle ++ legalDoubleLossCycle ++ legalDoubleLossCycle }

theorem legal_moves_only_double_loss :
    -- 30手すべてが基礎合法手（ワープ・二歩などの基礎反則は一切なし）
    legalDoubleLossHistory.allStepsBasicLegalInRange 0 30 = true ∧
    -- t=30 が最初の反則時点であり、後手は打ち歩詰め・先手は連続王手の千日手で同時に反則負け
    firstFoulTime defaultCfg legalDoubleLossHistory = some 30 ∧
    losesByFoulAt defaultCfg legalDoubleLossHistory 30 .gote .uchifuzume = true ∧
    losesByFoulAt defaultCfg legalDoubleLossHistory 30 .sente .perpetualCheck = true ∧
    isDoubleLoss defaultCfg legalDoubleLossHistory = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end ShogiRules
