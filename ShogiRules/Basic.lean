namespace ShogiRules

/-- 対局者（先手・後手） -/
inductive Player where
  | sente
  | gote
  deriving DecidableEq, Repr, Inhabited

def Player.opponent : Player → Player
  | .sente => .gote
  | .gote  => .sente

theorem Player.opponent_opponent (p : Player) : p.opponent.opponent = p := by
  cases p <;> rfl

theorem Player.opponent_ne (p : Player) : p.opponent ≠ p := by
  cases p <;> decide

/-- 9x9盤面のマス。file=0..8 が 1筋..9筋、rank=0..8 が 一段..九段 -/
structure Square where
  file : Fin 9
  rank : Fin 9
  deriving DecidableEq, Repr

def Square.toNat (s : Square) : Nat :=
  s.file.val * 9 + s.rank.val

/-- 1始まりの将棋表記（例: `sq 3 3` = 3三、`sq 1 3` = 1三）でマスを生成する -/
def sq (f r : Nat) (hf : 1 ≤ f ∧ f ≤ 9 := by omega) (hr : 1 ≤ r ∧ r ≤ 9 := by omega) : Square :=
  { file := ⟨f - 1, by omega⟩, rank := ⟨r - 1, by omega⟩ }

/-- 駒の種類（成り状態は `Piece.promoted` で表現） -/
inductive PieceKind where
  | king
  | rook
  | bishop
  | gold
  | silver
  | knight
  | lance
  | pawn
  deriving DecidableEq, Repr

def PieceKind.canPromote : PieceKind → Bool
  | .king | .gold => false
  | _ => true

/-- 入玉宣言法（24点法・27点法）における駒の点数（玉は0点） -/
def PieceKind.nyugyokuPoints : PieceKind → Nat
  | .king => 0
  | .rook | .bishop => 5
  | .gold | .silver | .knight | .lance | .pawn => 1

/-- 盤上の駒 -/
structure Piece where
  owner : Player
  kind : PieceKind
  promoted : Bool := false
  deriving DecidableEq, Repr

/-- 持ち駒（玉以外の7種の枚数） -/
structure Hand where
  rook   : Nat := 0
  bishop : Nat := 0
  gold   : Nat := 0
  silver : Nat := 0
  knight : Nat := 0
  lance  : Nat := 0
  pawn   : Nat := 0
  deriving DecidableEq, Repr

def Hand.empty : Hand := {}

def Hand.count (h : Hand) : PieceKind → Nat
  | .king   => 0
  | .rook   => h.rook
  | .bishop => h.bishop
  | .gold   => h.gold
  | .silver => h.silver
  | .knight => h.knight
  | .lance  => h.lance
  | .pawn   => h.pawn

def Hand.add (h : Hand) : PieceKind → Hand
  | .king   => h
  | .rook   => { h with rook := h.rook + 1 }
  | .bishop => { h with bishop := h.bishop + 1 }
  | .gold   => { h with gold := h.gold + 1 }
  | .silver => { h with silver := h.silver + 1 }
  | .knight => { h with knight := h.knight + 1 }
  | .lance  => { h with lance := h.lance + 1 }
  | .pawn   => { h with pawn := h.pawn + 1 }

def Hand.sub (h : Hand) : PieceKind → Hand
  | .king   => h
  | .rook   => { h with rook := h.rook - 1 }
  | .bishop => { h with bishop := h.bishop - 1 }
  | .gold   => { h with gold := h.gold - 1 }
  | .silver => { h with silver := h.silver - 1 }
  | .knight => { h with knight := h.knight - 1 }
  | .lance  => { h with lance := h.lance - 1 }
  | .pawn   => { h with pawn := h.pawn - 1 }

def Hand.points (h : Hand) : Nat :=
  5 * h.rook + 5 * h.bishop + h.gold + h.silver + h.knight + h.lance + h.pawn

/-- 盤面は `Square.toNat` 昇順の正規化リストとして保持する -/
abbrev Board := List (Square × Piece)

def Board.get (b : Board) (s : Square) : Option Piece :=
  match b with
  | [] => none
  | (s', p) :: rest =>
    if s == s' then some p
    else if s.toNat < s'.toNat then none
    else Board.get rest s

def Board.set (b : Board) (s : Square) (op : Option Piece) : Board :=
  match b with
  | [] =>
    match op with
    | none => []
    | some p => [(s, p)]
  | (s', p') :: rest =>
    if s == s' then
      match op with
      | none => rest
      | some p => (s, p) :: rest
    else if s.toNat < s'.toNat then
      match op with
      | none => (s', p') :: rest
      | some p => (s, p) :: (s', p') :: rest
    else
      (s', p') :: Board.set rest s op

def Board.ofList (entries : List (Square × Piece)) : Board :=
  entries.foldl (fun acc (s, p) => Board.set acc s (some p)) []

/-- 局面（盤面・双方の持ち駒・手番） -/
structure Position where
  board : Board
  senteHand : Hand := Hand.empty
  goteHand : Hand := Hand.empty
  turn : Player := .sente
  deriving DecidableEq, Repr

def Position.handOf (pos : Position) : Player → Hand
  | .sente => pos.senteHand
  | .gote  => pos.goteHand

def Position.setHand (pos : Position) (pl : Player) (h : Hand) : Position :=
  match pl with
  | .sente => { pos with senteHand := h }
  | .gote  => { pos with goteHand := h }

/-- 非合法手（ワープ、二歩、逆成り等）も含む物理的な盤面操作 -/
inductive RawMove where
  | move (fromSq toSq : Square) (promote : Bool := false)
  | drop (kind : PieceKind) (toSq : Square)
  deriving DecidableEq, Repr

/-- 対局者が行える行動（着手・入玉宣言・投了・持将棋合意） -/
inductive Action where
  | play (m : RawMove)
  | declareNyugyoku
  | resign
  | agreeJishogi
  deriving DecidableEq, Repr

/-- 1ステップの記録（誰が何をしたか） -/
structure Step where
  actor : Player
  action : Action
  deriving DecidableEq, Repr

end ShogiRules
