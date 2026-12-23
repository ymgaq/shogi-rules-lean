import ShogiRules.History

namespace ShogiRules

/-- 規則の解釈・方式を切り替える設定 -/
structure RuleConfig where
  /-- 打ち歩詰めの「詰み」判定において、相手の逃げ手が打ち歩詰めになる手を除外するか（2-ply再帰分岐） -/
  uchifuzumeExcludesCounterUchifuzume : Bool := false
  /-- 王手がかかっていない手詰まり（合法手ゼロ）を即座の詰み負けとみなすか。
      日本将棋連盟対局規則第2条第5項の「詰み」は王手解除不能を指し、ステイルメイトは詰みではないため既定は `false`
      （次の手番側が合法手ゼロとなり、反則・投了・時間切れとなる）。 -/
  stalemateIsLoss : Bool := false
  /-- 入玉宣言法で27点法を使うか（false = 日本将棋連盟24点法: 31点勝ち / 24-30点持将棋 / 23点以下負け） -/
  use27PointRule : Bool := false
  deriving DecidableEq, Repr

/-- 反則条文の種別 -/
inductive FoulClause where
  | outOfTurn        -- 二手指し・手番違反
  | illegalMove      -- 駒の動かし方違反・二歩・行き所のない駒・王手放置など基礎反則
  | uchifuzume       -- 打ち歩詰め
  | perpetualCheck   -- 連続王手の千日手
  | invalidDeclare   -- 条件未達の入玉宣言
  deriving DecidableEq, Repr

/-- 終局イベント（反則・詰み・通常千日手・入玉宣言・投了・合意持将棋） -/
inductive Outcome where
  | win (winner : Player) (reason : String)
  | draw (reason : String)
  | foulLoss (loser : Player) (clause : FoulClause)
  deriving DecidableEq, Repr

/-- 1-ply の打ち歩詰め判定（基礎合法手で王手を解除できない歩打ち） -/
def isUchifuzume1Ply (pos : Position) (m : RawMove) : Bool :=
  match m with
  | .drop .pawn _ =>
    if !isBasicLegal pos m then false
    else
      let nextPos := applyRawMove pos pos.turn m
      inCheck nextPos pos.turn.opponent && !hasBasicLegalMove nextPos
  | _ => false

/-- 2-ply の打ち歩詰め判定（相手の逃げ手がすべて基礎非合法または相手自身の打ち歩詰めになる歩打ち） -/
def hasNonUchifuzumeEscape (pos : Position) : Bool :=
  (allCandidateMoves pos).any fun m =>
    isBasicLegal pos m && !isUchifuzume1Ply pos m

def isUchifuzume2Ply (pos : Position) (m : RawMove) : Bool :=
  match m with
  | .drop .pawn _ =>
    if !isBasicLegal pos m then false
    else
      let nextPos := applyRawMove pos pos.turn m
      inCheck nextPos pos.turn.opponent && !hasNonUchifuzumeEscape nextPos
  | _ => false

/-- 応手を仮に指すと応手側が連続王手の千日手で負ける場合、その手で王手は解除できない。 -/
def isUchifuzumeAt (cfg : RuleConfig) (h : History) (t : Nat) : Bool :=
  match h.posAt (t - 1), h.stepAt t with
  | some prevPos, some st =>
    match st.action with
    | .play m =>
      match m with
      | .drop .pawn _ =>
        if st.actor != prevPos.turn || !isBasicLegal prevPos m then false
        else
          let nextPos := applyRawMove prevPos st.actor m
          if !inCheck nextPos st.actor.opponent then false
          else
            let hPrefix : History := { initial := h.initial, steps := h.steps.take t }
            let escapes := (allCandidateMoves nextPos).filter (isBasicLegal nextPos)
            let validEscapes := escapes.filter fun reply =>
              let hReply := hPrefix.snoc ⟨nextPos.turn, .play reply⟩
              let okPerp := !hReply.isPerpetualCheckByAt (t + 1) nextPos.turn
              let okCounterUchi :=
                if cfg.uchifuzumeExcludesCounterUchifuzume then
                  !isUchifuzume1Ply nextPos reply
                else true
              okPerp && okCounterUchi
            validEscapes.isEmpty
      | _ => false
    | _ => false
  | _, _ => false

/-- 入玉宣言の結果（24点法・27点法） -/
inductive NyugyokuResult where
  | win
  | draw
  | foulLoss
  deriving DecidableEq, Repr

def evalNyugyoku (cfg : RuleConfig) (pos : Position) (pl : Player) : NyugyokuResult :=
  if !nyugyokuBaseCondition pos pl then .foulLoss
  else
    let pts := nyugyokuScore pos pl
    if cfg.use27PointRule then
      if pts ≥ 27 then .win else .foulLoss
    else
      if pts ≥ 31 then .win
      else if pts ≥ 24 then .draw
      else .foulLoss

/--
  独立した反則条文述語（優先順位を付けない、条文の素直な形式化）。
  時点 `t`（1始まり）において、`pl` が `clause` によって反則負け条件を満たすか。
-/
def losesByFoulAt (cfg : RuleConfig) (h : History) (t : Nat) (pl : Player) (clause : FoulClause) : Bool :=
  match t with
  | 0 => false
  | k + 1 =>
    match h.posAt k, h.stepAt (k + 1) with
    | some prevPos, some st =>
      match clause with
      | .outOfTurn =>
        st.actor == pl && st.actor != prevPos.turn
      | .illegalMove =>
        match st.action with
        | .play m => st.actor == pl && st.actor == prevPos.turn && !isBasicLegal prevPos m
        | _ => false
      | .uchifuzume =>
        st.actor == pl && isUchifuzumeAt cfg h (k + 1)
      | .perpetualCheck =>
        -- 重要：着手者ではなく「王手を続けていた側（`pl`）」が反則負けとなる
        h.isPerpetualCheckByAt (k + 1) pl
      | .invalidDeclare =>
        match st.action with
        | .declareNyugyoku =>
          st.actor == pl && st.actor == prevPos.turn && evalNyugyoku cfg prevPos pl == .foulLoss
        | _ => false
    | _, _ => false

def allFoulClauses : List FoulClause :=
  [.outOfTurn, .illegalMove, .uchifuzume, .perpetualCheck, .invalidDeclare]

/-- 時点 `t` に成立するすべての（敗者, 条文）ペア -/
def foulsAt (cfg : RuleConfig) (h : History) (t : Nat) : List (Player × FoulClause) :=
  ([Player.sente, Player.gote]).flatMap fun pl =>
    allFoulClauses.filterMap fun cl =>
      if losesByFoulAt cfg h t pl cl then some (pl, cl) else none

/-- 時点 `t` における敗者一覧（重複除去） -/
def foulLosersAt (cfg : RuleConfig) (h : History) (t : Nat) : List Player :=
  ([Player.sente, Player.gote]).filter fun pl =>
    allFoulClauses.any fun cl => losesByFoulAt cfg h t pl cl

/-- 通常の千日手による指し直し（第8条第1項・第8項）：
    手番どおりの盤上の着手で同一局面が4回出現したうち、連続王手の千日手に該当しないもの。
    手番違反・二手指しは手数に含めずその場で反則負けとなるため除外する。
    他の基礎反則（ワープ等）との優先順位はここでは仮定しない。 -/
def isOrdinarySennichiteAt (_cfg : RuleConfig) (h : History) (t : Nat) : Bool :=
  h.isFourfoldAt t &&
    h.isTurnRespectingPlayAt t &&
    !h.isPerpetualCheckByAt t .sente &&
    !h.isPerpetualCheckByAt t .gote

theorem ordinary_no_perpetualCheck {cfg : RuleConfig} {h : History} {t : Nat}
    (hd : isOrdinarySennichiteAt cfg h t = true) (pl : Player) :
    h.isPerpetualCheckByAt t pl = false := by
  simp only [isOrdinarySennichiteAt, Bool.and_eq_true, Bool.not_eq_true'] at hd
  cases pl
  · exact hd.1.2
  · exact hd.2

/-- 対局規定の時系列優先主義：履歴中で最初に反則が発生した時点 `t` を返す -/
def firstFoulTime (cfg : RuleConfig) (h : History) : Option Nat :=
  let ts := (List.range h.steps.length).map (· + 1)
  ts.find? fun t => !(foulsAt cfg h t).isEmpty

/-- 時点 `t` において「両者負け」（先手・後手の両方が敗者集合に入る）が発生するか -/
def isDoubleLossAt (cfg : RuleConfig) (h : History) (t : Nat) : Bool :=
  foulLosersAt cfg h t == [.sente, .gote]

/-- 履歴 `h` において、時系列優先の最初の反則時点で両者負けになるか -/
def isDoubleLoss (cfg : RuleConfig) (h : History) : Bool :=
  match firstFoulTime cfg h with
  | some t => isDoubleLossAt cfg h t
  | none => false

/--
  優先順位を付けない「独立した終局条件」の列挙（衝突検出用）。
  時点 `t`（1始まり）の完了時点で該当するすべての終局裁定を返す。
-/
def rawOutcomesAt (cfg : RuleConfig) (h : History) (t : Nat) : List Outcome :=
  match t with
  | 0 => []
  | k + 1 =>
    match h.posAt k, h.stepAt (k + 1), h.posAt (k + 1) with
    | some prevPos, some st, some curPos =>
      let foulOutcomes := (foulsAt cfg h (k + 1)).map fun (pl, cl) => Outcome.foulLoss pl cl
      let actionOutcomes : List Outcome :=
        match st.action with
        | .resign => [Outcome.win st.actor.opponent "resign"]
        | .agreeJishogi => [Outcome.draw "agreed_jishogi"]
        | .declareNyugyoku =>
          if st.actor == prevPos.turn then
            match evalNyugyoku cfg prevPos st.actor with
            | .win => [Outcome.win st.actor "nyugyoku_win"]
            | .draw => [Outcome.draw "nyugyoku_draw"]
            | .foulLoss => [] -- foulOutcomes に含まれる
          else []
        | .play _ => []
      let checkmateOutcomes : List Outcome :=
        -- 打歩詰が詰みに優先されるのと同様、反則が成立した着手で詰み勝ちは成立しない
        if !foulOutcomes.isEmpty then []
        else
          match st.action with
          | .play _ =>
            let defender := curPos.turn
            if inCheck curPos defender && !hasBasicLegalMove curPos then
              [Outcome.win defender.opponent "checkmate"]
            else if cfg.stalemateIsLoss && !inCheck curPos defender && !hasBasicLegalMove curPos then
              [Outcome.win defender.opponent "no_legal_move_loss"]
            else []
          | _ => []
      let sennichiteOutcomes : List Outcome :=
        if isOrdinarySennichiteAt cfg h (k + 1) then
          [Outcome.draw "sennichite"]
        else []
      foulOutcomes ++ actionOutcomes ++ checkmateOutcomes ++ sennichiteOutcomes
    | _, _, _ => []

/--
  手番開始局面 `pos` における「手詰まり（合法手ゼロ）」と「入玉宣言勝ち」の独立判定（衝突検出用）
-/
def isCheckmatePos (pos : Position) : Bool :=
  inCheck pos pos.turn && !hasBasicLegalMove pos

def isStalematePos (pos : Position) : Bool :=
  !inCheck pos pos.turn && !hasBasicLegalMove pos

end ShogiRules
