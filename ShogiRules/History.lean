import ShogiRules.Board

namespace ShogiRules

/-- 対局履歴：初期局面と、古い順に並んだステップ列 -/
structure History where
  initial : Position
  steps : List Step
  deriving DecidableEq, Repr

/-- 1ステップを局面へ進める（着手以外は局面をそのまま保持） -/
def applyStep (pos : Position) (st : Step) : Position :=
  match st.action with
  | .play m => applyRawMove pos st.actor m
  | .declareNyugyoku | .resign | .agreeJishogi => pos

/-- 時点 `t`（0 = 初期局面、1 = 1手目完了後、...）の局面一覧（長さ `steps.length + 1`） -/
def positionsAux (pos : Position) : List Step → List Position
  | [] => [pos]
  | st :: rest => pos :: positionsAux (applyStep pos st) rest

def History.positions (h : History) : List Position :=
  positionsAux h.initial h.steps

/-- 時点 `t` の局面（範囲外は `none`） -/
def History.posAt (h : History) (t : Nat) : Option Position :=
  h.positions[t]?

/-- 時点 `t`（1始まり）の直前に行われたステップ（`t = 0` は `none`） -/
def History.stepAt (h : History) (t : Nat) : Option Step :=
  match t with
  | 0 => none
  | k + 1 => h.steps[k]?

/-- 時点 `0..t` の範囲で局面 `target` が出現した回数 -/
def History.repetitionCountAt (h : History) (t : Nat) (target : Position) : Nat :=
  (h.positions.take (t + 1)).countP (fun p => p == target)

/-- 時点 `0..t` の範囲で局面 `target` が最初に出現した時点 -/
def firstOccurrenceAux (target : Position) (idx : Nat) : List Position → Option Nat
  | [] => none
  | p :: rest =>
    if p == target then some idx
    else firstOccurrenceAux target (idx + 1) rest

def History.firstOccurrenceAt (h : History) (t : Nat) (target : Position) : Option Nat :=
  firstOccurrenceAux target 0 (h.positions.take (t + 1))

/-- 時点 `t` で同一局面が4回以上出現したか -/
def History.isFourfoldAt (h : History) (t : Nat) : Bool :=
  match h.posAt t with
  | none => false
  | some p => h.repetitionCountAt t p ≥ 4

/-- 時点 `startT` から `endT` の区間において、`checker` の着手ステップがすべて相手玉への王手だったか -/
def History.allMovesAreChecksInRange (h : History) (startT endT : Nat) (checker : Player) : Bool :=
  let indices := (List.range (endT - startT)).map (fun i => startT + 1 + i)
  let checkerSteps := indices.filter fun k =>
    match h.stepAt k with
    | some st => st.actor == checker
    | none => false
  -- 実際に1手以上指しており、そのすべてが相手への王手であること
  !checkerSteps.isEmpty &&
    checkerSteps.all fun k =>
      match h.stepAt k, h.posAt k with
      | some st, some pk =>
        match st.action with
        | .play _ => inCheck pk checker.opponent
        | _ => false
      | _, _ => false

/-- 時点 `t` が手番どおりの盤上の着手（`.play`）であるか（手番違反・二手指し・宣言等を除外） -/
def History.isTurnRespectingPlayAt (h : History) (t : Nat) : Bool :=
  match t with
  | 0 => false
  | k + 1 =>
    match h.posAt k, h.stepAt (k + 1) with
    | some prevPos, some ⟨actor, .play _⟩ => actor == prevPos.turn
    | _, _ => false

/-- 時点 `t` で `checker` が連続王手の千日手（手番どおりの着手で同一局面4回、1回目〜4回目の自分の手がすべて王手）に該当するか -/
def History.isPerpetualCheckByAt (h : History) (t : Nat) (checker : Player) : Bool :=
  if !h.isTurnRespectingPlayAt t then false
  else
    match h.posAt t with
    | none => false
    | some p =>
      if h.repetitionCountAt t p ≥ 4 then
        match h.firstOccurrenceAt t p with
        | some t0 => h.allMovesAreChecksInRange t0 t checker
        | none => false
      else false

/-- 時点 `t` で、履歴上の `startT`〜`endT` のすべてのステップが手番どおりかつ基礎合法手だったか -/
def History.allStepsBasicLegalInRange (h : History) (startT endT : Nat) : Bool :=
  let indices := (List.range (endT - startT)).map (fun i => startT + 1 + i)
  indices.all fun k =>
    match h.posAt (k - 1), h.stepAt k with
    | some prevPos, some st =>
      match st.action with
      | .play m => st.actor == prevPos.turn && isBasicLegal prevPos m
      | _ => false
    | _, _ => false

/-- 履歴の末尾にステップを1つ追加した新しい履歴 -/
def History.snoc (h : History) (st : Step) : History :=
  { h with steps := h.steps ++ [st] }

end ShogiRules
