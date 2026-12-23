import ShogiRules.Rule500
import MutualCheck

/-!
盤上の着手で結果が割れる5通りの必要十分条件。
初期局面が妥当（`MutualCheck.ValidPos` かつ非手番玉が王手されていない）で、直前まで基礎合法手で
進んでいる場合、`MutualCheck.no_mutual_perpetual_check` により双方の同時連続王手は自動的に排除される。
通常千日手と持将棋の組み合わせは両方とも引き分け。500手ルールは王手で延長した場合を含む。
-/
open ShogiRules
namespace RuleAnalysis

def lost (cfg : RuleConfig) (h : History) (t : Nat) (pl : Player) : Prop :=
  pl ∈ foulLosersAt cfg h t

def ordinary (cfg : RuleConfig) (h : History) (t : Nat) : Prop :=
  isOrdinarySennichiteAt cfg h t = true

def limit (oh : OffsetHistory) (t : Nat) : Prop :=
  is500MoveJishogiAt oh t = true

def conflict (cfg : RuleConfig) (oh : OffsetHistory) (t : Nat) : Prop :=
  let s := lost cfg oh.history t .sente
  let g := lost cfg oh.history t .gote
  (s ∧ g) ∨ ((s ∨ g) ∧ (ordinary cfg oh.history t ∨ limit oh t))

def five (cfg : RuleConfig) (oh : OffsetHistory) (t : Nat) (mover : Player) : Prop :=
  let h := oh.history
  let illegal := losesByFoulAt cfg h t mover .illegalMove = true
  let pawn := losesByFoulAt cfg h t mover .uchifuzume = true
  let checks := fun pl => h.isPerpetualCheckByAt t pl = true
  (illegal ∧ checks mover.opponent) ∨
  (pawn ∧ checks mover.opponent) ∨
  (limit oh t ∧ (checks .sente ∨ checks .gote)) ∨
  (limit oh t ∧ illegal) ∨
  (ordinary cfg h t ∧ illegal)

theorem next_in_list {p q : Position} {s : Step} {xs : List Step} {k : Nat}
    (start : (positionsAux p xs)[k]? = some q) (st : xs[k]? = some s) :
    (positionsAux p xs)[k+1]? = some (applyStep q s) := by
  induction k generalizing p xs with
  | zero =>
    cases xs with
    | nil => simp at st
    | cons x xs =>
      simp [positionsAux] at start st
      subst q; subst x
      cases xs <;> rfl
  | succ k ih =>
    cases xs with
    | nil => simp at st
    | cons x xs =>
      simp only [positionsAux, List.getElem?_cons_succ] at start st ⊢
      exact ih start st

-- 打歩詰なら着手後に必ず王手。500手目にも、延長後にも持将棋と重ならない。
theorem pawn_not_limit (cfg : RuleConfig) (oh : OffsetHistory) (k : Nat)
    (p : Position) (m : RawMove)
    (hp : oh.history.posAt k = some p)
    (hs : oh.history.stepAt (k+1) = some ⟨p.turn, .play m⟩)
    (hu : isUchifuzumeAt cfg oh.history (k+1) = true) :
    ¬limit oh (k+1) := by
  have next : oh.history.posAt (k+1) = some (applyRawMove p p.turn m) :=
    next_in_list (p := oh.history.initial) (q := p) (s := ⟨p.turn, .play m⟩)
      (xs := oh.history.steps) (k := k) hp hs
  have check : inCheck (applyRawMove p p.turn m) p.turn.opponent = true := by
    simp only [isUchifuzumeAt, Nat.add_sub_cancel, hp, hs] at hu
    cases m with
    | move => contradiction
    | drop kind dst =>
      cases kind <;> try contradiction
      cases hc : inCheck (applyRawMove p p.turn (.drop .pawn dst)) p.turn.opponent
      · simp [hc] at hu
      · rfl
  have defender : (applyRawMove p p.turn m).turn = p.turn.opponent := by
    unfold applyRawMove
    split <;> try rfl
    split <;> rfl
  intro hit
  simp only [limit, is500MoveJishogiAt, History.isTurnRespectingPlayAt, hp, hs, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, next, defender, check] at hit
  split at hit
  · contradiction
  split at hit
  · contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hit
  rw [← hit.1] at hit
  simp [check] at hit

private theorem positionsAux_length (p : Position) (xs : List Step) :
    (positionsAux p xs).length = xs.length + 1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [positionsAux, ih]

private theorem positionsAux_take (p : Position) (xs : List Step) (n : Nat) :
    (positionsAux p xs).take (n + 1) = positionsAux p (xs.take n) := by
  induction n generalizing p xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [positionsAux, ih]

private theorem positionsAux_append_getElem?_left {p : Position} {xs ys : List Step} {j : Nat}
    (hj : j ≤ xs.length) :
    (positionsAux p (xs ++ ys))[j]? = (positionsAux p xs)[j]? := by
  induction j generalizing p xs with
  | zero =>
    cases xs with
    | nil => cases ys <;> rfl
    | cons _ _ => rfl
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons x xs =>
      simp only [List.cons_append, positionsAux, List.getElem?_cons_succ]
      exact ih (by simpa using hj)

private theorem firstOccurrenceAux_of_countP_ge_two {target : Position} {idx : Nat}
    {ps : List Position} (hcnt : ps.countP (fun p => p == target) ≥ 2) :
    ∃ r, firstOccurrenceAux target idx ps = some r ∧
      idx ≤ r ∧ r < idx + ps.length - 1 ∧ ps[r - idx]? = some target := by
  induction ps generalizing idx with
  | nil => simp at hcnt
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.countP_cons, List.countP_nil] at hcnt
      split at hcnt <;> omega
    | cons b tail =>
      unfold firstOccurrenceAux
      cases ha : (a == target) with
      | true =>
        have hEq : a = target := eq_of_beq ha
        subst hEq
        refine ⟨idx, by simp, Nat.le_refl _, by simp only [List.length_cons]; omega, by simp⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcnt' : (b :: tail).countP (fun p => p == target) ≥ 2 := by
          simpa [List.countP_cons, ha] using hcnt
        obtain ⟨r, hr, hge, hlt, hget⟩ := ih (idx := idx + 1) hcnt'
        refine ⟨r, hr, by omega, by simp only [List.length_cons] at hlt ⊢; omega, ?_⟩
        have hsub : r - idx = (r - (idx + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget

private theorem firstOccurrenceAux_le_of_getElem? {target : Position} {idx i : Nat}
    {ps : List Position} (hget : ps[i]? = some target) :
    ∃ r, firstOccurrenceAux target idx ps = some r ∧ r ≤ idx + i := by
  induction ps generalizing idx i with
  | nil => simp at hget
  | cons a rest ih =>
    unfold firstOccurrenceAux
    cases ha : (a == target) with
    | true => exact ⟨idx, by simp, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases i with
      | zero =>
        simp at hget
        subst hget
        simp at ha
      | succ i =>
        obtain ⟨r, hr, hle⟩ := ih (idx := idx + 1) (i := i) (by simpa using hget)
        exact ⟨r, hr, by omega⟩

-- 1〜k手目がすべて基礎合法手であれば、打歩詰と通常の千日手は同時に成立しない。
-- 1回目の出現時に逃げた基礎合法手は、4回目時点で連続王手の千日手によって封じられるため、
-- 4回目時点で既に相手の連続王手の千日手が成立している（ケース2に帰着する）。
theorem pawn_not_ordinary (oh : OffsetHistory) (k : Nat)
    (p : Position) (m : RawMove)
    (hp : oh.history.posAt k = some p)
    (hs : oh.history.stepAt (k+1) = some ⟨p.turn, .play m⟩)
    (hlegal : oh.history.allStepsBasicLegalInRange 0 k = true)
    (hu : isUchifuzumeAt defaultCfg oh.history (k+1) = true) :
    ¬ordinary defaultCfg oh.history (k+1) := by
  intro hord
  have hklt : k < oh.history.steps.length := by
    have : oh.history.steps[k]? = some ⟨p.turn, .play m⟩ := hs
    exact (List.getElem?_eq_some_iff.mp this).1
  let nextPos := applyRawMove p p.turn m
  have hnext : oh.history.posAt (k+1) = some nextPos :=
    next_in_list (p := oh.history.initial) (q := p) (s := ⟨p.turn, .play m⟩)
      (xs := oh.history.steps) (k := k) hp hs
  have hturn : nextPos.turn = p.turn.opponent := by
    dsimp only [nextPos]; unfold applyRawMove
    split <;> try rfl
    split <;> rfl
  have hordFour : oh.history.isFourfoldAt (k+1) = true := by
    simp only [ordinary, isOrdinarySennichiteAt, Bool.and_eq_true] at hord
    exact hord.1.1.1
  have hnotPerp : oh.history.isPerpetualCheckByAt (k+1) nextPos.turn = false :=
    ordinary_no_perpetualCheck hord nextPos.turn
  have hrep : oh.history.repetitionCountAt (k+1) nextPos ≥ 4 := by
    simpa [History.isFourfoldAt, hnext] using hordFour
  have hcnt2 : (oh.history.positions.take (k + 1 + 1)).countP (fun q => q == nextPos) ≥ 2 := by
    unfold History.repetitionCountAt at hrep
    omega
  have htakeLen : (oh.history.positions.take (k + 1 + 1)).length = k + 2 := by
    rw [List.length_take, History.positions, positionsAux_length]
    omega
  obtain ⟨t0, ht0_first, _, ht0_lt, ht0_get⟩ :=
    firstOccurrenceAux_of_countP_ge_two (idx := 0) hcnt2
  have ht0_lt_k1 : t0 < k + 1 := by omega
  have ht0_pos : oh.history.posAt t0 = some nextPos := by
    have : (oh.history.positions.take (k + 1 + 1))[t0]? = oh.history.positions[t0]? := by
      rw [List.getElem?_take_of_lt (by omega)]
    simpa [History.posAt] using this.symm.trans ht0_get
  have ht0_ne_k : t0 ≠ k := by
    intro heq
    subst heq
    rw [hp] at ht0_pos
    have hpeq : p = nextPos := Option.some.inj ht0_pos
    have : p.turn = nextPos.turn := congrArg Position.turn hpeq
    rw [hturn] at this
    exact (Player.opponent_ne p.turn) this.symm
  have ht0_lt_k : t0 < k := by omega
  -- t0+1手目が基礎合法手 m0 であることを取り出す
  have hstep_t0 : ∃ m0, oh.history.stepAt (t0 + 1) = some ⟨nextPos.turn, .play m0⟩ ∧
      isBasicLegal nextPos m0 = true := by
    simp only [History.allStepsBasicLegalInRange, Nat.sub_zero, List.all_eq_true, List.mem_map,
      List.mem_range] at hlegal
    have hok := hlegal (t0 + 1) ⟨t0, ht0_lt_k, by omega⟩
    simp only [Nat.add_sub_cancel, ht0_pos] at hok
    cases hst : oh.history.stepAt (t0 + 1) with
    | none => simp [hst] at hok
    | some st =>
      simp only [hst] at hok
      cases hact : st.action with
      | play m0 =>
        simp only [hact, Bool.and_eq_true, beq_iff_eq] at hok
        rcases st with ⟨actor, _⟩
        dsimp only at hact hok
        subst hact
        exact ⟨m0, by rw [hok.1], hok.2⟩
      | _ => simp [hact] at hok
  obtain ⟨m0, hm0_step, hm0_legal⟩ := hstep_t0
  -- 打歩詰の定義から、m0 を応手として加えた履歴で nextPos.turn の連続王手の千日手が成立する
  let hPrefix : History := { initial := oh.history.initial, steps := oh.history.steps.take (k + 1) }
  let hReply : History := hPrefix.snoc ⟨nextPos.turn, .play m0⟩
  have hreply_perp : hReply.isPerpetualCheckByAt (k + 2) nextPos.turn = true := by
    simp only [isUchifuzumeAt, Nat.add_sub_cancel, hp, hs] at hu
    cases m with
    | move => contradiction
    | drop kind dst =>
      cases kind <;> try contradiction
      simp only [defaultCfg, bne_self_eq_false, Bool.false_or, Bool.not_eq_true',
        Bool.false_eq_true, ↓reduceIte, Bool.and_true] at hu
      split at hu
      · contradiction
      split at hu
      · contradiction
      rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hu
      have hfilt := hu m0 (List.mem_filter.mpr ⟨isBasicLegal_mem_allCandidateMoves hm0_legal, hm0_legal⟩)
      simpa [hReply, hPrefix, nextPos] using hfilt
  -- hReply と oh.history の対応関係を整理
  have hpref_len : (oh.history.steps.take (k + 1)).length = k + 1 := by
    rw [List.length_take]; omega
  have hReply_pos_le : ∀ j, j ≤ k + 1 → hReply.posAt j = oh.history.posAt j := by
    intro j hj
    dsimp only [hReply, History.snoc, hPrefix, History.posAt, History.positions]
    rw [positionsAux_append_getElem?_left (by omega)]
    rw [← positionsAux_take]
    exact List.getElem?_take_of_lt (by omega)
  have hReply_step_le : ∀ j, 1 ≤ j → j ≤ k + 1 → hReply.stepAt j = oh.history.stepAt j := by
    intro j hj1 hj2
    cases j with
    | zero => omega
    | succ j =>
      dsimp only [hReply, History.snoc, hPrefix, History.stepAt]
      rw [List.getElem?_append_left (by omega)]
      exact List.getElem?_take_of_lt (by omega)
  have hReply_step_end : hReply.stepAt (k + 2) = some ⟨nextPos.turn, .play m0⟩ := by
    dsimp only [hReply, History.snoc, hPrefix, History.stepAt]
    rw [List.getElem?_append_right (by omega)]
    simp [hpref_len]
  let Q := applyRawMove nextPos nextPos.turn m0
  have h_pos_t01 : oh.history.posAt (t0 + 1) = some Q :=
    next_in_list (p := oh.history.initial) (q := nextPos) (s := ⟨nextPos.turn, .play m0⟩)
      (xs := oh.history.steps) (k := t0) ht0_pos hm0_step
  have hReply_pos_end : hReply.posAt (k + 2) = some Q := by
    have hpk1 : hReply.posAt (k + 1) = some nextPos := by
      rw [hReply_pos_le (k + 1) (Nat.le_refl _)]; exact hnext
    exact next_in_list (p := hReply.initial) (q := nextPos) (s := ⟨nextPos.turn, .play m0⟩)
      (xs := hReply.steps) (k := k + 1) hpk1 hReply_step_end
  -- hReply.isPerpetualCheckByAt (k+2) nextPos.turn から u0 ≤ t0+1 と全王手を取り出す
  have hReply_t01_take : (hReply.positions.take (k + 3))[t0 + 1]? = some Q := by
    rw [List.getElem?_take_of_lt (by omega)]
    exact (hReply_pos_le (t0 + 1) (by omega)).trans h_pos_t01
  obtain ⟨u0, hu0_first, hu0_le⟩ :=
    firstOccurrenceAux_le_of_getElem? (idx := 0) hReply_t01_take
  have hReply_turn_end : hReply.isTurnRespectingPlayAt (k + 2) = true := by
    have hpk1 : hReply.posAt (k + 1) = some nextPos := by
      rw [hReply_pos_le (k + 1) (Nat.le_refl _)]; exact hnext
    simp [History.isTurnRespectingPlayAt, hpk1, hReply_step_end]
  have hu0_checks : hReply.allMovesAreChecksInRange u0 (k + 2) nextPos.turn = true := by
    simp only [History.isPerpetualCheckByAt, hReply_turn_end, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hReply_pos_end, History.firstOccurrenceAt, hu0_first] at hreply_perp
    split at hreply_perp
    · exact hreply_perp
    · contradiction
  -- oh.history の t0..k+1 における nextPos.turn の手がすべて王手であることを示す
  have hall_h : oh.history.allMovesAreChecksInRange t0 (k + 1) nextPos.turn = true := by
    simp only [History.allMovesAreChecksInRange, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.mem_filter, List.mem_map, List.mem_range] at hu0_checks ⊢
    constructor
    · rw [Bool.eq_false_iff]
      intro hempty
      rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hempty
      have hbad := hempty (t0 + 1) (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by omega⟩)
      simp [hm0_step] at hbad
    · rintro j ⟨⟨i, hi, rfl⟩, hact⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hchk_end := hu0_checks.2 (k + 2) ⟨⟨k + 1 - u0, by omega, by omega⟩, by simp [hReply_step_end]⟩
        simp only [hReply_step_end, hReply_pos_end] at hchk_end
        simp only [Nat.add_zero, hm0_step, h_pos_t01]
        exact hchk_end
      · have hj_le : t0 + 1 + i ≤ k + 1 := by omega
        have hst_eq := hReply_step_le (t0 + 1 + i) (by omega) hj_le
        have hpos_eq := hReply_pos_le (t0 + 1 + i) hj_le
        have hchk_j := hu0_checks.2 (t0 + 1 + i) ⟨⟨t0 + i - u0, by omega, by omega⟩, by simpa [hst_eq] using hact⟩
        simpa [hst_eq, hpos_eq] using hchk_j
  -- したがって oh.history.isPerpetualCheckByAt (k+1) nextPos.turn = true となり矛盾
  have hturn_k1 : oh.history.isTurnRespectingPlayAt (k + 1) = true := by
    simp [History.isTurnRespectingPlayAt, hp, hs]
  have hperp_true : oh.history.isPerpetualCheckByAt (k + 1) nextPos.turn = true := by
    unfold History.isPerpetualCheckByAt
    rw [hturn_k1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnext, hrep, History.firstOccurrenceAt, ht0_first]
    exact hall_h
  rw [hnotPerp] at hperp_true
  contradiction

theorem lost_iff (cfg : RuleConfig) (h : History) (k : Nat)
    (p : Position) (m : RawMove) (pl : Player)
    (hp : h.posAt k = some p)
    (hs : h.stepAt (k+1) = some ⟨p.turn, .play m⟩) :
    lost cfg h (k+1) pl ↔
      (p.turn = pl ∧ (isBasicLegal p m = false ∨ isUchifuzumeAt cfg h (k+1) = true)) ∨
      h.isPerpetualCheckByAt (k+1) pl = true := by
  have mem : pl ∈ [Player.sente, Player.gote] := by cases pl <;> simp
  unfold lost foulLosersAt
  rw [List.mem_filter, and_iff_right mem]
  simp [allFoulClauses, losesByFoulAt, hp, hs, and_or_left, or_assoc]

private theorem allStepsBasicLegalInRange_snoc {h : History} {k : Nat} {p : Position} {m : RawMove}
    (hlegal : h.allStepsBasicLegalInRange 0 k = true)
    (hp : h.posAt k = some p)
    (hs : h.stepAt (k + 1) = some ⟨p.turn, .play m⟩)
    (hm : isBasicLegal p m = true) :
    h.allStepsBasicLegalInRange 0 (k + 1) = true := by
  simp only [History.allStepsBasicLegalInRange, Nat.sub_zero, List.all_eq_true, List.mem_map,
    List.mem_range] at hlegal ⊢
  rintro j ⟨i, hi, rfl⟩
  by_cases hik : i < k
  · exact hlegal (0 + 1 + i) ⟨i, hik, rfl⟩
  · have heq : i = k := by omega
    rw [heq]
    have hidx : 0 + 1 + k = k + 1 := by omega
    rw [hidx]
    simp [hp, hs, hm]

theorem five_iff (oh : OffsetHistory) (k : Nat)
    (p : Position) (m : RawMove)
    (hp : oh.history.posAt k = some p)
    (hs : oh.history.stepAt (k+1) = some ⟨p.turn, .play m⟩)
    (hlegal : oh.history.allStepsBasicLegalInRange 0 k = true)
    (hvalid : MutualCheck.ValidPos oh.history.initial)
    (hnoOpp : inCheck oh.history.initial oh.history.initial.turn.opponent = false) :
    conflict defaultCfg oh (k+1) ↔ five defaultCfg oh (k+1) p.turn := by
  have exclLim := pawn_not_limit defaultCfg oh k p m hp hs
  have exclOrd := pawn_not_ordinary oh k p m hp hs hlegal
  have ordNoS : ordinary defaultCfg oh.history (k+1) → oh.history.isPerpetualCheckByAt (k+1) .sente = false :=
    fun h => ordinary_no_perpetualCheck h .sente
  have ordNoG : ordinary defaultCfg oh.history (k+1) → oh.history.isPerpetualCheckByAt (k+1) .gote = false :=
    fun h => ordinary_no_perpetualCheck h .gote
  cases hm : isBasicLegal p m with
  | false =>
    simp only [conflict, five, lost_iff defaultCfg oh.history k p m _ hp hs, losesByFoulAt, hp, hs,
      beq_self_eq_true, Bool.true_and, Bool.not_eq_true', hm]
    cases ht : p.turn <;> simp only [Player.opponent] <;> grind
  | true =>
    have hlegal1 : oh.history.allStepsBasicLegalInRange 0 (k + 1) = true :=
      allStepsBasicLegalInRange_snoc hlegal hp hs hm
    have one : ¬ (oh.history.isPerpetualCheckByAt (k+1) .sente = true ∧
        oh.history.isPerpetualCheckByAt (k+1) .gote = true) :=
      fun ⟨hS, hG⟩ => MutualCheck.no_mutual_perpetual_check oh.history (k+1) hvalid hnoOpp hlegal1 hS hG
    simp only [conflict, five, lost_iff defaultCfg oh.history k p m _ hp hs, losesByFoulAt, hp, hs,
      beq_self_eq_true, Bool.true_and, Bool.not_eq_true', hm]
    cases ht : p.turn <;> simp only [Player.opponent] <;> grind

end RuleAnalysis
