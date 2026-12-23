import ShogiRules.Rule500

/-!
具体例の局面と棋譜。
-/
open ShogiRules
namespace RuleAnalysis

-- (1) 2019年の投稿の図1から、図2が4回目となるまでの18手。
def warp := ymgHistory
def horse := { rule500PerpVsJishogiInit with goteHand := ymgFig1.goteHand }

def go (pl : Player) (src dst : Square) : Step :=
  ⟨pl, .play (.move src dst false)⟩

def visits (h : History) (p : Position) : List Nat :=
  (List.range (h.steps.length + 1)).filter fun t => h.posAt t == some p

theorem warp_check :
    warp.allStepsBasicLegalInRange 0 17 = true ∧
    visits warp horse = [2, 6, 10, 18] ∧
    firstFoulTime defaultCfg warp = some 18 ∧
    foulsAt defaultCfg warp 18 =
      [(.sente, .perpetualCheck), (.gote, .illegalMove)] := by
  decide

-- （2）図5。初回だけ4一の歩を4二に動かす。残りはすべて後手持ち。
def dragonStart : Position :=
  { board := Board.ofList [
      (sq 2 2, ⟨.gote, .king, false⟩),
      (sq 3 4, ⟨.sente, .gold, false⟩),
      (sq 4 1, ⟨.gote, .pawn, false⟩),
      (sq 4 3, ⟨.sente, .king, false⟩),
      (sq 5 1, ⟨.sente, .rook, true⟩),
      (sq 5 3, ⟨.gote, .silver, false⟩),
      (sq 6 3, ⟨.gote, .pawn, true⟩)]
    goteHand := { rook := 1, bishop := 2, gold := 3, silver := 3,
                  knight := 4, lance := 4, pawn := 16 } }

def checkWithDragon := go .sente (sq 5 1) (sq 5 2)
def interpose := go .gote (sq 4 1) (sq 4 2)
def takePawn := go .sente (sq 5 2) (sq 4 2)
def dropPawn : Step := ⟨.gote, .play (.drop .pawn (sq 4 2))⟩

def a := applyStep (applyStep dragonStart checkWithDragon) interpose
def b := applyStep a takePawn

def cycle : List Step := [
  takePawn,
  go .gote (sq 2 2) (sq 2 1),
  ⟨.sente, .play (.drop .pawn (sq 2 2))⟩,
  go .gote (sq 2 1) (sq 1 1),
  go .sente (sq 4 2) (sq 5 1),
  go .gote (sq 1 1) (sq 2 2),
  checkWithDragon,
  dropPawn ]

def thrice (p : Position) (xs : List Step) : History :=
  ⟨p, xs ++ xs ++ xs⟩

def dragon : History :=
  ⟨dragonStart, [checkWithDragon, interpose] ++ cycle ++ cycle ++ cycle⟩

-- 龍の行き先の列挙には重複があるので、すべての候補が同じ手であることを確かめる。
theorem only_reply (m : RawMove) :
    isBasicLegal a m = true ↔ m = .move (sq 5 2) (sq 4 2) false := by
  constructor
  · intro h
    have hc : (allCandidateMoves a).all (fun r =>
      !isBasicLegal a r || r == RawMove.move (sq 5 2) (sq 4 2) false) = true := by decide
    have hm := List.all_eq_true.mp hc m (isBasicLegal_mem_allCandidateMoves h)
    simpa [h] using hm
  · rintro rfl
    decide

set_option maxHeartbeats 4000000

-- 4一歩があるため、初図と初手の局面は繰り返しに含まれない。
theorem entry_check :
    visits dragon dragonStart = [0] ∧
    visits dragon (applyStep dragonStart checkWithDragon) = [1] ∧
    (dragon.posAt 2) = some a ∧
    (dragon.posAt 3) = some b ∧
    (dragon.posAt 9) = (dragon.posAt 17) ∧
    (dragon.posAt 17) = (dragon.posAt 25) ∧
    isUchifuzumeAt defaultCfg dragon 2 = false ∧
    isUchifuzumeAt defaultCfg dragon 10 = false ∧
    isUchifuzumeAt defaultCfg dragon 18 = false ∧
    isUchifuzumeAt defaultCfg dragon 26 = true := by
  repeat' first | apply And.intro | decide

-- 27手目は応手として仮に追加するだけ。
theorem two_loops :
    visits dragon a = [2, 10, 18, 26] ∧
    visits (dragon.snoc takePawn) b = [3, 11, 19, 27] ∧
    dragon.isPerpetualCheckByAt 26 .sente = true ∧
    (dragon.snoc takePawn).isPerpetualCheckByAt 27 .sente = true := by
  decide

theorem double_loss :
    dragon.allStepsBasicLegalInRange 0 26 = true ∧
    firstFoulTime defaultCfg dragon = some 26 ∧
    foulsAt defaultCfg dragon 26 =
      [(.sente, .perpetualCheck), (.gote, .uchifuzume)] := by
  decide

-- 初回も歩を打つと、5二龍を指す前の初図が24手目の2二玉ですでに4回目。
def dropStart : Position :=
  { dragonStart with board := Board.set dragonStart.board (sq 4 1) none
                     goteHand := dragonStart.goteHand.add .pawn }

def withDrop : History :=
  ⟨dropStart, [checkWithDragon, dropPawn] ++ cycle ++ cycle ++ cycle⟩

theorem early_repetition :
    withDrop.posAt 2 = some a ∧
    visits withDrop dropStart = [0, 8, 16, 24] ∧
    visits withDrop (applyStep dropStart checkWithDragon) = [1, 9, 17, 25] ∧
    firstFoulTime defaultCfg withDrop = some 24 ∧
    foulsAt defaultCfg withDrop 24 = [(.sente, .perpetualCheck)] := by
  decide

-- (3) 488手目が図2。後手の持ち駒も図2と一致させる。
def at500 : OffsetHistory := ⟨488, thrice horse rule500PerpCycle⟩

theorem at500_result :
    at500.history.allStepsBasicLegalInRange 0 12 = true ∧
    visits at500.history horse = [0, 4, 8, 12] ∧
    at500.history.isPerpetualCheckByAt 12 .sente = true ∧
    is500MoveJishogiAt at500 12 = true ∧
    firstOutcomeWith500Rule defaultCfg at500 =
      some (500, .foulLoss .sente .perpetualCheck) := by
  decide

-- 500手での通常千日手×持将棋。盤上は玉2枚のみ。残りの駒は後手持ち。
def rest : Hand :=
  { rook := 2, bishop := 2, gold := 4, silver := 4, knight := 4, lance := 4, pawn := 18 }

def kings := { rule500SennVsJishogiInit with goteHand := rest }
def normal500 : OffsetHistory := ⟨488, thrice kings rule500SennCycle⟩

theorem normal500_result :
    normal500.history.allStepsBasicLegalInRange 0 12 = true ∧
    visits normal500.history kings = [0, 4, 8, 12] ∧
    rawOutcomesAt defaultCfg normal500.history 12 = [.draw "sennichite"] ∧
    is500MoveJishogiAt normal500 12 = true ∧
    firstOutcomeWith500Rule defaultCfg normal500 = some (500, .draw "sennichite") := by
  decide

-- （4）5三に後手の歩があるときに、500手目に5五にもう1枚打つ。
def nifu500 : OffsetHistory :=
  ⟨499, ⟨{ rule500FoulInit with goteHand := rest.sub .pawn }, rule500FoulHistory.history.steps⟩⟩

theorem nifu500_result :
    foulsAt defaultCfg nifu500.history 1 = [(.gote, .illegalMove)] ∧
    is500MoveJishogiAt nifu500 1 = true ∧
    firstOutcomeWith500Rule defaultCfg nifu500 = some (500, .foulLoss .gote .illegalMove) := by
  decide

end RuleAnalysis
