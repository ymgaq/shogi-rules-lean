import RuleAnalysis.Scope

/-!
優先順位の規定案。反則負けは敗者ごとに数え、指し直しは理由を区別する。
着手前の判定と着手後の判定を混ぜず、同じ一手について適用する。
-/
open ShogiRules
namespace RuleAnalysis

inductive Ruling where
  | loss (player : Player)
  | sennichite
  | jishogi
  deriving DecidableEq, Repr

-- Classification.lean と同じ三つの述語を使う。ここには優先順位を入れない。
def applies (cfg : RuleConfig) (oh : OffsetHistory) (t : Nat) : Ruling → Prop
  | .loss p => lost cfg oh.history t p
  | .sennichite => ordinary cfg oh.history t
  | .jishogi => limit oh t

instance (cfg : RuleConfig) (oh : OffsetHistory) (t : Nat) :
    DecidablePred (applies cfg oh t) := fun r => by
  cases r <;> simp only [applies, lost, ordinary, limit] <;> infer_instance

def rank (mover : Player) : Ruling → Nat
  | .loss p => if p = mover then 0 else 1
  | .sennichite => 2
  | .jishogi => 3

def adopted (mover : Player) (c : Ruling → Prop) (x : Ruling) : Prop :=
  c x ∧ ∀ y, c y → rank mover x ≤ rank mover y

theorem rank_injective {mover : Player} {x y : Ruling}
    (h : rank mover x = rank mover y) : x = y := by
  cases x <;> cases y <;> simp [rank] at * <;> grind [Player]

theorem no_conflict {mover : Player} {c : Ruling → Prop} {x y : Ruling}
    (hx : adopted mover c x) (hy : adopted mover c y) : x = y := by
  exact rank_injective (Nat.le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

-- 一文の規定を上から順番に調べる実装。
def pick (mover : Player) (c : Ruling → Prop) [DecidablePred c] : Option Ruling :=
  if c (.loss mover) then some (.loss mover)
  else if c (.loss mover.opponent) then some (.loss mover.opponent)
  else if c .sennichite then some .sennichite
  else if c .jishogi then some .jishogi
  else none

private theorem four_cases (p : Player) (r : Ruling) :
    r = .loss p ∨ r = .loss p.opponent ∨ r = .sennichite ∨ r = .jishogi := by
  cases r with
  | loss q => cases p <;> cases q <;> decide
  | _ => simp

variable {mover : Player} {c : Ruling → Prop} {x : Ruling}

theorem pick_sound [DecidablePred c] (h : pick mover c = some x) :
    adopted mover c x := by
  unfold pick at h
  repeat' split at h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals try contradiction
  all_goals
    subst x
    refine ⟨by assumption, ?_⟩
    intro y hy
    rcases four_cases mover y with rfl | rfl | rfl | rfl <;>
      first | contradiction | simp [rank, Player.opponent_ne]

theorem pick_none_iff [DecidablePred c] : pick mover c = none ↔ ¬∃ x, c x := by
  constructor
  · rintro h ⟨y, hy⟩
    unfold pick at h
    rcases four_cases mover y with rfl | rfl | rfl | rfl <;> grind
  · intro h
    cases h₁ : pick mover c with
    | none => rfl
    | some y => exact (h ⟨y, (pick_sound h₁).1⟩).elim

theorem pick_iff [DecidablePred c] : pick mover c = some x ↔ adopted mover c x := by
  refine ⟨pick_sound, fun hx => ?_⟩
  cases h : pick mover c with
  | none => exact (pick_none_iff.mp h ⟨x, hx.1⟩).elim
  | some y => exact congrArg some (no_conflict (pick_sound h) hx)

-- 棋譜から着手者と候補を取り出して裁定する。
def resolve (cfg : RuleConfig) (oh : OffsetHistory) (t : Nat) : Option Ruling :=
  (oh.history.stepAt t).bind fun s => pick s.actor (applies cfg oh t)

variable {cfg : RuleConfig} {oh : OffsetHistory} {t : Nat} {s : Step}

theorem resolve_none (hs : oh.history.stepAt t = some s) :
    resolve cfg oh t = none ↔ ¬∃ r, applies cfg oh t r := by
  rw [resolve, hs]
  exact pick_none_iff

theorem resolve_iff (hs : oh.history.stepAt t = some s) :
    resolve cfg oh t = some x ↔ adopted s.actor (applies cfg oh t) x := by
  rw [resolve, hs]
  exact pick_iff

theorem exactly_one (hs : oh.history.stepAt t = some s)
    (h : ∃ r, applies cfg oh t r) :
    ∃ r, adopted s.actor (applies cfg oh t) r ∧
      ∀ u, adopted s.actor (applies cfg oh t) u → u = r := by
  cases e : resolve cfg oh t with
  | none => exact ((resolve_none hs).mp e h).elim
  | some r =>
    have hr := (resolve_iff hs).mp e
    exact ⟨r, hr, fun _ hu => no_conflict hu hr⟩

theorem unchanged (hs : oh.history.stepAt t = some s) (hx : applies cfg oh t x)
    (only : ∀ y, applies cfg oh t y → y = x) : resolve cfg oh t = some x := by
  apply (resolve_iff hs).mpr
  refine ⟨hx, fun y hy => ?_⟩
  rw [only y hy]
  exact Nat.le_refl _

-- 優先順位を適用した後の判定には、双方負けも反則負けと引き分け（千日手・持将棋）の競合もない。
def clashes (c : Ruling → Prop) : Prop :=
  (c (.loss .sente) ∧ c (.loss .gote)) ∨
  ((c (.loss .sente) ∨ c (.loss .gote)) ∧ (c .sennichite ∨ c .jishogi))

theorem before : clashes (applies cfg oh t) ↔ conflict cfg oh t := Iff.rfl

theorem after (mover : Player) (cfg : RuleConfig) (oh : OffsetHistory) (t : Nat) :
    ¬ clashes (adopted mover (applies cfg oh t)) := by
  rintro (⟨hx, hy⟩ | ⟨hx | hx, hy | hy⟩) <;> cases no_conflict hx hy

-- 5つの競合ケースと通常千日手×500手持将棋を図の初手から数えて確認。
set_option maxHeartbeats 4000000 in
theorem resolved_examples :
    resolve defaultCfg ⟨0, warp⟩ 18 = some (.loss .gote) ∧
    resolve defaultCfg ⟨0, dragon⟩ 26 = some (.loss .gote) ∧
    resolve defaultCfg at500 12 = some (.loss .sente) ∧
    resolve defaultCfg normal500 12 = some .sennichite ∧
    resolve defaultCfg nifu500 1 = some (.loss .gote) ∧
    resolve defaultCfg ⟨0, quietWarp⟩ 14 = some (.loss .gote) := by
  repeat' first | apply And.intro | decide

end RuleAnalysis
