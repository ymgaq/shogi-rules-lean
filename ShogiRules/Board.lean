import ShogiRules.Basic

namespace ShogiRules

/-- 敵陣3段目以内か -/
def inEnemyCamp (owner : Player) (s : Square) : Bool :=
  match owner with
  | .sente => s.rank.val ≤ 2
  | .gote  => s.rank.val ≥ 6

/-- 行き所のない駒になる段か -/
def isImmobileSquare (owner : Player) (kind : PieceKind) (promoted : Bool) (s : Square) : Bool :=
  if promoted then false
  else
    match owner, kind with
    | .sente, .pawn   => s.rank.val == 0
    | .sente, .lance  => s.rank.val == 0
    | .sente, .knight => s.rank.val ≤ 1
    | .gote,  .pawn   => s.rank.val == 8
    | .gote,  .lance  => s.rank.val == 8
    | .gote,  .knight => s.rank.val ≥ 7
    | _, _ => false

/-- 直線・斜めの経路上に駒がないか（始点と終点は含まない） -/
def pathClearAux (b : Board) (f r df dr : Int) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    let nf := f + df
    let nr := r + dr
    if h1 : 0 ≤ nf ∧ nf < 9 ∧ 0 ≤ nr ∧ nr < 9 then
      let s : Square := ⟨⟨nf.toNat, by omega⟩, ⟨nr.toNat, by omega⟩⟩
      match Board.get b s with
      | some _ => false
      | none => pathClearAux b nf nr df dr fuel
    else
      false

def signInt (x : Int) : Int :=
  if x > 0 then 1 else if x < 0 then -1 else 0

def pathClear (b : Board) (fromSq toSq : Square) : Bool :=
  let df : Int := (toSq.file.val : Int) - (fromSq.file.val : Int)
  let dr : Int := (toSq.rank.val : Int) - (fromSq.rank.val : Int)
  let steps := max df.natAbs dr.natAbs
  if steps ≤ 1 then true
  else
    pathClearAux b fromSq.file.val fromSq.rank.val (signInt df) (signInt dr) (steps - 1)

/-- 駒の利き（`fromSq` にある `piece` が `toSq` に利いているか） -/
def pieceAttacks (b : Board) (piece : Piece) (fromSq toSq : Square) : Bool :=
  let df : Int := (toSq.file.val : Int) - (fromSq.file.val : Int)
  let dr : Int := (toSq.rank.val : Int) - (fromSq.rank.val : Int)
  let fwd : Int := if piece.owner == .sente then -1 else 1
  let fdr : Int := dr * fwd
  let adf := df.natAbs
  let adr := dr.natAbs
  let kingStep := max adf adr == 1
  let goldStep := adf ≤ 1 && adr ≤ 1 && !(df == 0 && dr == 0) && !(fdr == -1 && adf == 1)
  let orthSlide := ((df == 0 && dr != 0) || (dr == 0 && df != 0)) && pathClear b fromSq toSq
  let diagSlide := (adf == adr && df != 0) && pathClear b fromSq toSq
  if piece.promoted then
    match piece.kind with
    | .rook   => orthSlide || kingStep
    | .bishop => diagSlide || kingStep
    | .silver | .knight | .lance | .pawn => goldStep
    | .king | .gold => false
  else
    match piece.kind with
    | .king   => kingStep
    | .gold   => goldStep
    | .silver => (fdr == 1 && adf ≤ 1) || (fdr == -1 && adf == 1)
    | .knight => fdr == 2 && adf == 1
    | .pawn   => fdr == 1 && df == 0
    | .lance  => df == 0 && fdr > 0 && pathClear b fromSq toSq
    | .rook   => orthSlide
    | .bishop => diagSlide

/-- プレイヤーの玉の位置を探す -/
def kingSquare (b : Board) (pl : Player) : Option Square :=
  match b.find? (fun (_, p) => p.owner == pl && p.kind == .king) with
  | some (s, _) => some s
  | none => none

/-- 盤面 `b` のマス `target` が `attacker` の駒に利かれているか -/
def isAttackedBy (b : Board) (attacker : Player) (target : Square) : Bool :=
  b.any (fun (s, p) => p.owner == attacker && pieceAttacks b p s target)

/-- `pl` の玉に王手がかかっているか -/
def inCheck (pos : Position) (pl : Player) : Bool :=
  match kingSquare pos.board pl with
  | some ks => isAttackedBy pos.board pl.opponent ks
  | none => false

/-- `pl` の未成の歩が筋 `f` に存在するか（二歩判定用） -/
def hasUnpromotedPawnOnFile (b : Board) (pl : Player) (f : Fin 9) : Bool :=
  b.any (fun (s, p) => s.file == f && p.owner == pl && p.kind == .pawn && !p.promoted)

/-- 物理的な着手 `RawMove` を局面へ適用する（非合法手でも盤面変化を実行し手番を進める） -/
def applyRawMove (pos : Position) (actor : Player) (m : RawMove) : Position :=
  match m with
  | .move fromSq toSq promote =>
    match Board.get pos.board fromSq with
    | none => { pos with turn := actor.opponent }
    | some movingPiece =>
      let b1 := Board.set pos.board fromSq none
      let newHand :=
        match Board.get pos.board toSq with
        | some cap =>
          if cap.owner != actor then (pos.handOf actor).add cap.kind
          else pos.handOf actor
        | none => pos.handOf actor
      let newPiece : Piece :=
        { movingPiece with promoted := if promote then true else movingPiece.promoted }
      let b2 := Board.set b1 toSq (some newPiece)
      let pos' := pos.setHand actor newHand
      { pos' with board := b2, turn := actor.opponent }
  | .drop kind toSq =>
    let b1 := Board.set pos.board toSq (some { owner := actor, kind := kind, promoted := false })
    let newHand := (pos.handOf actor).sub kind
    let pos' := pos.setHand actor newHand
    { pos' with board := b1, turn := actor.opponent }

/-- 基礎合法手判定（打ち歩詰めと千日手を除いた盤面ルール：駒の動き・成り・二歩・行き所のない駒・自玉安全） -/
def isBasicLegal (pos : Position) (m : RawMove) : Bool :=
  let pl := pos.turn
  match m with
  | .move fromSq toSq promote =>
    match Board.get pos.board fromSq with
    | none => false
    | some piece =>
      if piece.owner != pl then false
      else
        let destOk :=
          match Board.get pos.board toSq with
          | none => true
          | some target => target.owner != pl
        if !destOk then false
        else if !pieceAttacks pos.board piece fromSq toSq then false
        else
          let promoOk :=
            if promote then
              !piece.promoted && piece.kind.canPromote &&
              (inEnemyCamp pl fromSq || inEnemyCamp pl toSq)
            else true
          let finalPromoted := piece.promoted || promote
          if !promoOk then false
          else if isImmobileSquare pl piece.kind finalPromoted toSq then false
          else
            let nextPos := applyRawMove pos pl m
            !inCheck nextPos pl
  | .drop kind toSq =>
    if kind == .king then false
    else if (pos.handOf pl).count kind == 0 then false
    else if (Board.get pos.board toSq).isSome then false
    else if isImmobileSquare pl kind false toSq then false
    else if kind == .pawn && hasUnpromotedPawnOnFile pos.board pl toSq.file then false
    else
      let nextPos := applyRawMove pos pl m
      !inCheck nextPos pl

/-- 全81マスのリスト -/
def allSquares : List Square :=
  (List.finRange 9).flatMap fun f =>
    (List.finRange 9).map fun r => ⟨f, r⟩

/-- 持ち駒から打てる7種の駒 -/
def droppableKinds : List PieceKind :=
  [.rook, .bishop, .gold, .silver, .knight, .lance, .pawn]

/-- 任意のマスの近傍8マス（高速な候補生成用） -/
def kingNeighborSquares (s : Square) : List Square :=
  let deltas : List (Int × Int) :=
    [(-1,-1), (-1,0), (-1,1), (0,-1), (0,1), (1,-1), (1,0), (1,1)]
  deltas.filterMap fun (df, dr) =>
    let nf : Int := s.file.val + df
    let nr : Int := s.rank.val + dr
    if h : 0 ≤ nf ∧ nf < 9 ∧ 0 ≤ nr ∧ nr < 9 then
      some ⟨⟨nf.toNat, by omega⟩, ⟨nr.toNat, by omega⟩⟩
    else none

/-- 駒の移動先候補マス（`pieceAttacks` が真になり得るマスをすべて含む） -/
def lanceTargets (owner : Player) (s : Square) : List Square :=
  (List.finRange 9).filterMap fun r =>
    match owner with
    | .sente => if r.val < s.rank.val then some ⟨s.file, r⟩ else none
    | .gote  => if r.val > s.rank.val then some ⟨s.file, r⟩ else none

def bishopTargets (s : Square) : List Square :=
  let deltas : List (Int × Int) := [(-1,-1), (-1,1), (1,-1), (1,1)]
  let steps : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]
  deltas.flatMap fun (df, dr) =>
    steps.filterMap fun (k : Nat) =>
      let nf : Int := s.file.val + df * Int.ofNat k
      let nr : Int := s.rank.val + dr * Int.ofNat k
      if h : 0 ≤ nf ∧ nf < 9 ∧ 0 ≤ nr ∧ nr < 9 then
        some ⟨⟨nf.toNat, by omega⟩, ⟨nr.toNat, by omega⟩⟩
      else none

def rookTargets (s : Square) : List Square :=
  ((List.finRange 9).filterMap fun f =>
    if f != s.file then some ⟨f, s.rank⟩ else none) ++
  ((List.finRange 9).filterMap fun r =>
    if r != s.rank then some ⟨s.file, r⟩ else none)

def candidateTargets (piece : Piece) (s : Square) : List Square :=
  if piece.promoted then
    match piece.kind with
    | .rook   => rookTargets s ++ kingNeighborSquares s
    | .bishop => bishopTargets s ++ kingNeighborSquares s
    | _ => kingNeighborSquares s
  else
    match piece.kind with
    | .king | .gold | .silver | .pawn => kingNeighborSquares s
    | .knight =>
      let fwd : Int := if piece.owner == .sente then -1 else 1
      let deltas : List (Int × Int) := [(-1, 2 * fwd), (1, 2 * fwd)]
      deltas.filterMap fun (df, dr) =>
        let nf : Int := s.file.val + df
        let nr : Int := s.rank.val + dr
        if h : 0 ≤ nf ∧ nf < 9 ∧ 0 ≤ nr ∧ nr < 9 then
          some ⟨⟨nf.toNat, by omega⟩, ⟨nr.toNat, by omega⟩⟩
        else none
    | .lance  => lanceTargets piece.owner s
    | .rook   => rookTargets s
    | .bishop => bishopTargets s

/-- 盤面上の基礎合法手候補をすべて列挙する -/
def allCandidateMoves (pos : Position) : List RawMove :=
  let pl := pos.turn
  let moveCands :=
    pos.board.flatMap fun (fromSq, piece) =>
      if piece.owner == pl then
        (candidateTargets piece fromSq).flatMap fun toSq =>
          [RawMove.move fromSq toSq false, RawMove.move fromSq toSq true]
      else []
  let dropCands :=
    droppableKinds.flatMap fun k =>
      if (pos.handOf pl).count k > 0 then
        if k == .pawn && (List.finRange 9).all (hasUnpromotedPawnOnFile pos.board pl) then
          []
        else
          allSquares.map fun toSq => RawMove.drop k toSq
      else []
  moveCands ++ dropCands

/-- 基礎合法手が1手でも存在するか（ネストした `any` によるカーネル高速判定） -/
def hasBasicLegalMove (pos : Position) : Bool :=
  let pl := pos.turn
  let hasBoardMove :=
    pos.board.any fun (fromSq, piece) =>
      piece.owner == pl &&
      (candidateTargets piece fromSq).any fun toSq =>
        isBasicLegal pos (.move fromSq toSq false) ||
        isBasicLegal pos (.move fromSq toSq true)
  let hasDropMove :=
    droppableKinds.any fun k =>
      (pos.handOf pl).count k > 0 &&
      !(k == .pawn && (List.finRange 9).all (hasUnpromotedPawnOnFile pos.board pl)) &&
      allSquares.any fun toSq => isBasicLegal pos (.drop k toSq)
  hasBoardMove || hasDropMove

/-- 盤面上の敵陣3段目以内にある自分の駒数（玉を除く） -/
def enemyCampPieceCount (pos : Position) (pl : Player) : Nat :=
  pos.board.countP fun (s, p) =>
    p.owner == pl && p.kind != .king && inEnemyCamp pl s

/-- 入玉宣言法の点数（敵陣3段目以内の自駒＋持ち駒、玉を除く。大駒5点・小駒1点） -/
def nyugyokuScore (pos : Position) (pl : Player) : Nat :=
  let boardPts :=
    pos.board.foldl (fun acc (s, p) =>
      if p.owner == pl && p.kind != .king && inEnemyCamp pl s then
        acc + p.kind.nyugyokuPoints
      else acc) 0
  boardPts + (pos.handOf pl).points

/-- 入玉宣言法の局面条件（玉が敵陣・敵陣に玉以外の駒10枚以上・王手がかかっていない） -/
def nyugyokuBaseCondition (pos : Position) (pl : Player) : Bool :=
  let kingInCamp :=
    match kingSquare pos.board pl with
    | some ks => inEnemyCamp pl ks
    | none => false
  kingInCamp && (enemyCampPieceCount pos pl ≥ 10) && !inCheck pos pl

end ShogiRules
