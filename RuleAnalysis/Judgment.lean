import RuleAnalysis.Examples

/-!
縫田光司作「最後の審判」『詰将棋パラダイス』1997年1月号特別出題。
盤上は https://nuida.github.io/html/tsume/syokei.htm の初形。
持駒は『Problem Paradise』97号の再録図 https://problem-paradise.com/wp-content/uploads/2023/05/PP97.pdf#page=70 と照合。
作者の https://nuida.github.io/html/tsume/sakui.htm 図1（初手5六角の直後）の持駒は歩。
以下で確かめるのは繰り返しの部分だけで、作品の詰・不詰ではない。
-/
open ShogiRules
namespace RuleAnalysis

def judgment : Position :=
  { board := Board.ofList [
      (sq 1 1, ⟨.sente, .rook, false⟩), (sq 1 7, ⟨.sente, .pawn, false⟩),
      (sq 1 9, ⟨.sente, .knight, false⟩), (sq 2 1, ⟨.sente, .pawn, true⟩),
      (sq 2 4, ⟨.sente, .silver, false⟩), (sq 2 9, ⟨.sente, .pawn, false⟩),
      (sq 4 2, ⟨.sente, .silver, false⟩), (sq 5 1, ⟨.sente, .silver, false⟩),
      (sq 5 7, ⟨.sente, .king, false⟩), (sq 5 9, ⟨.sente, .pawn, false⟩),
      (sq 6 6, ⟨.sente, .silver, false⟩), (sq 6 8, ⟨.sente, .pawn, false⟩),
      (sq 8 1, ⟨.sente, .pawn, true⟩), (sq 8 4, ⟨.sente, .gold, false⟩),
      (sq 9 5, ⟨.sente, .knight, false⟩), (sq 1 2, ⟨.gote, .gold, false⟩),
      (sq 1 8, ⟨.gote, .pawn, false⟩), (sq 2 2, ⟨.gote, .lance, false⟩),
      (sq 2 3, ⟨.gote, .pawn, false⟩), (sq 2 7, ⟨.gote, .gold, false⟩),
      (sq 3 4, ⟨.gote, .pawn, false⟩), (sq 3 6, ⟨.gote, .lance, false⟩),
      (sq 3 7, ⟨.gote, .lance, false⟩), (sq 4 3, ⟨.gote, .pawn, false⟩),
      (sq 4 5, ⟨.gote, .king, false⟩), (sq 4 8, ⟨.gote, .pawn, true⟩),
      (sq 4 9, ⟨.gote, .gold, false⟩), (sq 5 4, ⟨.gote, .knight, false⟩),
      (sq 6 1, ⟨.gote, .pawn, false⟩), (sq 7 2, ⟨.gote, .knight, false⟩),
      (sq 7 5, ⟨.gote, .pawn, false⟩), (sq 8 3, ⟨.gote, .lance, false⟩)]
    senteHand := { bishop := 1, pawn := 1 }
    goteHand := { rook := 1, bishop := 1, pawn := 4 } }

private def firstBishop : Step := ⟨.sente, .play (.drop .bishop (sq 5 6))⟩

theorem judgment_hand :
    judgment.senteHand = { bishop := 1, pawn := 1 } ∧
    (applyStep judgment firstBishop).senteHand = { pawn := 1 } := by
  decide

private def lap : List Step := [
  go .gote (sq 4 5) (sq 4 4), go .sente (sq 4 2) (sq 3 3),
  go .gote (sq 4 4) (sq 5 3), go .sente (sq 5 1) (sq 4 2),
  go .gote (sq 5 3) (sq 5 2), go .sente (sq 5 6) (sq 7 4),
  ⟨.gote, .play (.drop .bishop (sq 6 3))⟩,
  ⟨.sente, .play (.move (sq 7 4) (sq 6 3) true)⟩,
  go .gote (sq 5 2) (sq 6 3), ⟨.sente, .play (.drop .bishop (sq 8 5))⟩,
  go .gote (sq 6 3) (sq 6 2), go .sente (sq 4 2) (sq 5 1),
  go .gote (sq 6 2) (sq 5 3), go .sente (sq 3 3) (sq 4 2),
  go .gote (sq 5 3) (sq 4 4), ⟨.sente, .play (.drop .pawn (sq 4 5))⟩,
  go .gote (sq 4 4) (sq 4 5), go .sente (sq 8 5) (sq 6 7),
  ⟨.gote, .play (.drop .pawn (sq 5 6))⟩, go .sente (sq 6 7) (sq 5 6)]

-- 60手目に歩合を選び、61手目に取ったと仮定した手順。
def judgmentLine : History := ⟨judgment, firstBishop :: (lap ++ lap ++ lap)⟩

-- 20手目・40手目と違い、仮の60手目の歩合は打歩詰。
set_option maxHeartbeats 4000000 in
theorem judgment_repetition :
    judgmentLine.allStepsBasicLegalInRange 0 61 = true ∧
    visits judgmentLine (applyStep judgment firstBishop) = [1, 21, 41, 61] ∧
    judgmentLine.isPerpetualCheckByAt 61 .sente = true ∧
    isUchifuzumeAt defaultCfg judgmentLine 20 = false ∧
    isUchifuzumeAt defaultCfg judgmentLine 40 = false := by
  repeat' first | apply And.intro | decide +kernel

set_option maxHeartbeats 4000000 in
theorem judgment_uchifuzume (cfg : RuleConfig) :
    isUchifuzumeAt cfg judgmentLine 60 = true := by
  rcases cfg with ⟨counter, stale, scoring⟩
  cases counter <;> cases stale <;> cases scoring <;> decide +kernel

end RuleAnalysis
