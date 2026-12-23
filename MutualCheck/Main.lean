import ShogiRules.Clauses
import MutualCheck.PieceElim

namespace MutualCheck

open ShogiRules

/-!
# 主定理：将棋における双方連続王手の千日手の不可能性

`MutualCheck.PieceElim` で証明した閉路版の不可能性定理
`MutualCheckCycle.no_mutual_check_cycle` を、`ShogiRules.History` 上の
連続王手の千日手判定 `isPerpetualCheckByAt` および反則判定 `losesByFoulAt` へ接続する。

主な結果：
1. `no_mutual_check_repetition`：任意の妥当局面 `p` から始まる合法手順で、
   同一局面 `p` に戻った間に先後双方の着手がすべて王手であることは不可能（4回反復どころか2回反復で既に不可能）。
2. `no_mutual_perpetual_check`：任意の妥当な初期局面（`ValidPos h.initial`）から
   基礎合法手で進行した履歴において、同一時点 `t` で先後双方が連続王手の千日手に該当することは不可能。
3. `hirate_no_mutual_perpetual_check`：平手初期局面 `hirateInit` からの任意の基礎合法手順において、
   先後双方が同時に連続王手の千日手となることは不可能（局面側の仮定ゼロ）。
4. `hirate_no_double_perpetual_check_loss`：`RuleConfig` によらず、平手初期局面からの基礎合法手順において、
   先後双方が `.perpetualCheck` で同時に反則負けとなることは不可能。
-/

/-! ## `History` の基本補題 -/

theorem positionsAux_getElem_zero (pos : Position) (steps : List Step) :
    (positionsAux pos steps)[0]? = some pos := by
  cases steps <;> rfl

theorem positionsAux_succ (pos : Position) (steps : List Step) (k : Nat)
    (p : Position) (st : Step)
    (hp : (positionsAux pos steps)[k]? = some p)
    (hs : steps[k]? = some st) :
    (positionsAux pos steps)[k + 1]? = some (applyStep p st) := by
  induction steps generalizing pos k with
  | nil => simp at hs
  | cons s rest ih =>
    cases k with
    | zero =>
      simp only [positionsAux, List.getElem?_cons_zero, Option.some.injEq] at hp hs
      subst hp; subst hs
      exact positionsAux_getElem_zero (applyStep pos s) rest
    | succ k' =>
      simp only [positionsAux, List.getElem?_cons_succ] at hp hs ⊢
      exact ih (applyStep pos s) k' hp hs

theorem firstOccurrenceAux_spec (target : Position) (idx : Nat) (l : List Position) (t0 : Nat)
    (h : firstOccurrenceAux target idx l = some t0) :
    idx ≤ t0 ∧ t0 - idx < l.length ∧ l[t0 - idx]? = some target := by
  induction l generalizing idx with
  | nil => simp [firstOccurrenceAux] at h
  | cons p rest ih =>
    unfold firstOccurrenceAux at h
    by_cases heq : (p == target) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hp : p = target := eq_of_beq heq
      subst hp
      exact ⟨Nat.le_refl _, by simp, by simp⟩
    · have hne : (p == target) = false := Bool.eq_false_iff.mpr heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hle, hlt, hget⟩ := ih (idx + 1) h
      have hsub : t0 - idx = (t0 - (idx + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [hsub, List.getElem?_cons_succ]
      exact hget

theorem firstOccurrenceAt_spec (h : History) (t : Nat) (target : Position) (t0 : Nat)
    (hf : h.firstOccurrenceAt t target = some t0) :
    t0 ≤ t ∧ h.posAt t0 = some target := by
  unfold History.firstOccurrenceAt at hf
  obtain ⟨_, hlt, hget⟩ := firstOccurrenceAux_spec target 0 (h.positions.take (t + 1)) t0 hf
  simp only [Nat.sub_zero] at hlt hget
  have hlen : (h.positions.take (t + 1)).length ≤ t + 1 := List.length_take_le (t + 1) h.positions
  have ht0_le : t0 ≤ t := by omega
  have hpos : h.positions[t0]? = some target := by
    rw [List.getElem?_take_of_lt (by omega)] at hget
    exact hget
  exact ⟨ht0_le, hpos⟩

theorem allStepsBasicLegalInRange_step {h : History} {a b k : Nat}
    (hleg : h.allStepsBasicLegalInRange a b = true)
    (ha : a ≤ k) (hb : k < b) :
    ∃ prevPos st m,
      h.posAt k = some prevPos ∧
      h.stepAt (k + 1) = some st ∧
      st.action = .play m ∧
      st.actor = prevPos.turn ∧
      isBasicLegal prevPos m = true ∧
      h.posAt (k + 1) = some (applyRawMove prevPos prevPos.turn m) := by
  unfold History.allStepsBasicLegalInRange at hleg
  rw [List.all_eq_true] at hleg
  have hmem : k + 1 ∈ (List.range (b - a)).map (fun i => a + 1 + i) := by
    rw [List.mem_map]
    refine ⟨k - a, List.mem_range.mpr (by omega), by omega⟩
  have hk := hleg (k + 1) hmem
  simp only [Nat.add_sub_cancel] at hk
  cases hp : h.posAt k with
  | none => simp [hp] at hk
  | some prevPos =>
    cases hs : h.stepAt (k + 1) with
    | none => simp [hp, hs] at hk
    | some st =>
      cases hact : st.action with
      | declareNyugyoku => simp [hp, hs, hact] at hk
      | resign => simp [hp, hs, hact] at hk
      | agreeJishogi => simp [hp, hs, hact] at hk
      | play m =>
        simp only [hp, hs, hact, Bool.and_eq_true, beq_iff_eq] at hk
        have hstep_get : h.steps[k]? = some st := hs
        have hnext := positionsAux_succ h.initial h.steps k prevPos st hp hstep_get
        have happly : applyStep prevPos st = applyRawMove prevPos prevPos.turn m := by
          unfold applyStep; rw [hact, hk.1]
        rw [happly] at hnext
        exact ⟨prevPos, st, m, rfl, rfl, hact, hk.1, hk.2, hnext⟩

theorem isBasicLegal_next_no_opp_check {pos : Position} {m : RawMove}
    (hbl : isBasicLegal pos m = true) :
    let nextPos := applyRawMove pos pos.turn m
    inCheck nextPos nextPos.turn.opponent = false := by
  have hturn : (applyRawMove pos pos.turn m).turn = pos.turn.opponent := by
    cases m with
    | drop dk td => rfl
    | move f td pr =>
      unfold applyRawMove; dsimp only; cases Board.get pos.board f <;> rfl
  dsimp only
  rw [hturn, Player.opponent_opponent]
  unfold isBasicLegal at hbl
  cases m with
  | move f t pr =>
    dsimp only at hbl
    cases hf : Board.get pos.board f with
    | none => simp [hf] at hbl
    | some piece =>
      simp only [hf] at hbl
      by_cases h1 : (piece.owner != pos.turn) = true
      · simp [h1] at hbl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hbl
        simp at hbl
        exact hbl.2.2.2.2
  | drop dk t =>
    dsimp only at hbl
    by_cases h1 : (dk == .king) = true
    · simp [h1] at hbl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hbl
      by_cases h2 : ((pos.handOf pos.turn).count dk == 0) = true
      · simp [h2] at hbl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hbl
        by_cases h3 : (Board.get pos.board t).isSome = true
        · simp [h3] at hbl
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hbl
          by_cases h4 : isImmobileSquare pos.turn dk false t = true
          · simp [h4] at hbl
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hbl
            by_cases h5 : (dk == .pawn && hasUnpromotedPawnOnFile pos.board pos.turn t.file) = true
            · simp [h5] at hbl
            · simp only [h5, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hbl
              exact hbl

theorem allStepsBasicLegalInRange_valid {h : History} {a b : Nat} {pa : Position}
    (hpa : h.posAt a = some pa) (hva : ValidPos pa)
    (hnoa : inCheck pa pa.turn.opponent = false)
    (hleg : h.allStepsBasicLegalInRange a b = true) :
    ∀ k, a ≤ k → k ≤ b → ∃ pk, h.posAt k = some pk ∧ ValidPos pk ∧ inCheck pk pk.turn.opponent = false := by
  intro k hak hkb
  have haux : ∀ d, a + d ≤ b → ∃ pk, h.posAt (a + d) = some pk ∧ ValidPos pk ∧ inCheck pk pk.turn.opponent = false := by
    intro d
    induction d with
    | zero => intro _; exact ⟨pa, hpa, hva, hnoa⟩
    | succ d ih =>
      intro hle
      obtain ⟨pd, hpd, hvd, hnod⟩ := ih (by omega)
      obtain ⟨prevPos, st, m, hp_eq, _, _, _, hbl, hnext⟩ :=
        allStepsBasicLegalInRange_step hleg (k := a + d) (by omega) (by omega)
      rw [hpd] at hp_eq
      have := Option.some.inj hp_eq; subst this
      have hnext' : h.posAt (a + (d + 1)) = some (applyRawMove pd pd.turn m) := by
        simpa [Nat.add_assoc] using hnext
      exact ⟨applyRawMove pd pd.turn m, hnext', validPos_applyRawMove hvd hbl hnod, isBasicLegal_next_no_opp_check hbl⟩
  obtain ⟨pk, hpk, hvk, hnok⟩ := haux (k - a) (by omega)
  have hka : a + (k - a) = k := by omega
  rw [hka] at hpk
  exact ⟨pk, hpk, hvk, hnok⟩

theorem allMovesAreChecksInRange_nonempty_lt {h : History} {t0 t : Nat} {pl : Player}
    (hchk : h.allMovesAreChecksInRange t0 t pl = true) :
    t0 < t := by
  unfold History.allMovesAreChecksInRange at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  by_cases hlt : t0 < t
  · exact hlt
  · exfalso
    have hsub : t - t0 = 0 := by omega
    simp [hsub] at hchk

theorem allMovesAreChecksInRange_step {h : History} {t0 t k : Nat} {pl : Player}
    {st : Step} {pk1 : Position}
    (hchk : h.allMovesAreChecksInRange t0 t pl = true)
    (ha : t0 ≤ k) (hb : k < t)
    (hs : h.stepAt (k + 1) = some st)
    (hp : h.posAt (k + 1) = some pk1)
    (hact : st.actor = pl) :
    inCheck pk1 pl.opponent = true := by
  unfold History.allMovesAreChecksInRange at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have hmem : k + 1 ∈ ((List.range (t - t0)).map (fun i => t0 + 1 + i)).filter
      (fun j => match h.stepAt j with | some s => s.actor == pl | none => false) := by
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨k - t0, List.mem_range.mpr (by omega), by omega⟩
    · simp [hs, hact]
  have hk := hchk.2 (k + 1) hmem
  rw [hs, hp] at hk
  cases haction : st.action <;> simp [haction] at hk
  exact hk

/-! ## 主定理 -/

/--
  **主定理（同一局面反復版）**：
  任意の妥当局面 `p` から `t0 < t` の基礎合法手順で再び `p` に戻ったとき、
  その間の先手・後手双方の着手がすべて相手玉への王手であることは不可能である。
-/
theorem no_mutual_check_repetition (h : History) (t0 t : Nat) (p : Position)
    (hlt : t0 < t)
    (hp0 : h.posAt t0 = some p) (hpt : h.posAt t = some p)
    (hvalid : ValidPos p)
    (hlegal : h.allStepsBasicLegalInRange t0 t = true)
    (hcheckS : h.allMovesAreChecksInRange t0 t .sente = true)
    (hcheckG : h.allMovesAreChecksInRange t0 t .gote = true) :
    False := by
  let len := t - t0
  have hlen : len ≥ 1 := by omega
  -- 各ステップの局面・着手を取り出す
  have hstep_info : ∀ i : Fin len,
      ∃ prevPos st m,
        h.posAt (t0 + i.val) = some prevPos ∧
        h.stepAt (t0 + i.val + 1) = some st ∧
        st.action = .play m ∧
        st.actor = prevPos.turn ∧
        isBasicLegal prevPos m = true ∧
        h.posAt (t0 + i.val + 1) = some (applyRawMove prevPos prevPos.turn m) := fun i =>
    allStepsBasicLegalInRange_step hlegal (k := t0 + i.val) (by omega) (by have := i.isLt; omega)
  let posFn : Fin len → Position := fun i => (hstep_info i).choose
  let mvFn : Fin len → RawMove := fun i => (hstep_info i).choose_spec.choose_spec.choose
  have hpos_get : ∀ i : Fin len, h.posAt (t0 + i.val) = some (posFn i) := fun i =>
    (hstep_info i).choose_spec.choose_spec.choose_spec.1
  have hmv_legal : ∀ i : Fin len, isBasicLegal (posFn i) (mvFn i) = true := fun i =>
    (hstep_info i).choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hnext_get : ∀ i : Fin len,
      h.posAt (t0 + i.val + 1) = some (applyRawMove (posFn i) (posFn i).turn (mvFn i)) := fun i =>
    (hstep_info i).choose_spec.choose_spec.choose_spec.2.2.2.2.2
  have hpos0_eq : posFn ⟨0, by omega⟩ = p := by
    have h1 := hpos_get ⟨0, by omega⟩
    simp only [Nat.add_zero] at h1
    rw [hp0] at h1
    exact (Option.some.inj h1).symm
  -- 各時点 k ∈ (t0, t] で手番側が王手されている
  have hchecked_succ : ∀ i : Fin len,
      let pk1 := applyRawMove (posFn i) (posFn i).turn (mvFn i)
      inCheck pk1 pk1.turn = true := by
    intro i pk1
    let st := (hstep_info i).choose_spec.choose
    have hs : h.stepAt (t0 + i.val + 1) = some st :=
      (hstep_info i).choose_spec.choose_spec.choose_spec.2.1
    have hact : st.actor = (posFn i).turn :=
      (hstep_info i).choose_spec.choose_spec.choose_spec.2.2.2.1
    have hnext : h.posAt (t0 + i.val + 1) = some pk1 := hnext_get i
    have hturn_eq : pk1.turn = (posFn i).turn.opponent := by
      dsimp only [pk1]; cases hm : mvFn i with
      | drop dk td => rfl
      | move f td pr =>
        unfold applyRawMove; dsimp only
        cases Board.get (posFn i).board f <;> rfl
    rw [hturn_eq]
    cases htr : (posFn i).turn
    · exact allMovesAreChecksInRange_step hcheckS (k := t0 + i.val) (by omega) (by have := i.isLt; omega)
        hs hnext (by rw [hact, htr])
    · exact allMovesAreChecksInRange_step hcheckG (k := t0 + i.val) (by omega) (by have := i.isLt; omega)
        hs hnext (by rw [hact, htr])
  -- 閉路 MutualCheckCycle を構築
  let cyc : MutualCheckCycle := {
    len := len
    hlen := hlen
    pos := posFn
    mv := mvFn
    valid0 := hpos0_eq.symm ▸ hvalid
    legal := hmv_legal
    step := fun i => by
      by_cases hlast : i.val + 1 < len
      · have hmod : (i.val + 1) % len = i.val + 1 := Nat.mod_eq_of_lt hlast
        have hfin : (⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) = ⟨i.val + 1, hlast⟩ :=
          Fin.ext hmod
        rw [hfin]
        have h1 := hpos_get ⟨i.val + 1, hlast⟩
        have h2 := hnext_get i
        have hidx : t0 + (i.val + 1) = t0 + i.val + 1 := by omega
        rw [hidx, h2] at h1
        exact (Option.some.inj h1).symm
      · have heq : i.val + 1 = len := by have := i.isLt; omega
        have hmod : (i.val + 1) % len = 0 := by rw [heq, Nat.mod_self]
        have hfin : (⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) = ⟨0, by omega⟩ :=
          Fin.ext hmod
        rw [hfin, hpos0_eq]
        have h2 := hnext_get i
        have hidx : t0 + i.val + 1 = t := by omega
        rw [hidx, hpt] at h2
        exact Option.some.inj h2
    checked := fun i => by
      cases hi : i.val with
      | zero =>
        have hfin : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hfin, hpos0_eq]
        let lastIdx : Fin len := ⟨len - 1, by omega⟩
        have h2 := hnext_get lastIdx
        have hidx : t0 + lastIdx.val + 1 = t := by dsimp [lastIdx, len]; omega
        rw [hidx, hpt] at h2
        have hpeq : p = applyRawMove (posFn lastIdx) (posFn lastIdx).turn (mvFn lastIdx) :=
          Option.some.inj h2
        rw [hpeq]
        exact hchecked_succ lastIdx
      | succ k =>
        let prevIdx : Fin len := ⟨k, by have := i.isLt; omega⟩
        have h1 := hpos_get i
        have h2 := hnext_get prevIdx
        have hidx : t0 + prevIdx.val + 1 = t0 + i.val := by dsimp [prevIdx]; omega
        rw [hidx, h1] at h2
        have hpeq : posFn i = applyRawMove (posFn prevIdx) (posFn prevIdx).turn (mvFn prevIdx) :=
          Option.some.inj h2
        rw [hpeq]
        exact hchecked_succ prevIdx
  }
  exact cyc.no_mutual_check_cycle

/--
  **主定理（一般の妥当初期局面版）**：
  任意の妥当な初期局面（`ValidPos h.initial`）から基礎合法手で進行した棋譜において、
  同一時点 `t` で先手・後手双方が連続王手の千日手（`isPerpetualCheckByAt`）に該当することは不可能である。
-/
theorem no_mutual_perpetual_check (h : History) (t : Nat)
    (hvalid0 : ValidPos h.initial)
    (hnoOpp0 : inCheck h.initial h.initial.turn.opponent = false)
    (hlegal : h.allStepsBasicLegalInRange 0 t = true)
    (hperpS : h.isPerpetualCheckByAt t .sente = true)
    (hperpG : h.isPerpetualCheckByAt t .gote = true) :
    False := by
  unfold History.isPerpetualCheckByAt at hperpS hperpG
  cases htr : h.isTurnRespectingPlayAt t with
  | false => simp [htr] at hperpS
  | true =>
    simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hperpS hperpG
    cases hpt : h.posAt t with
    | none => simp [hpt] at hperpS
    | some p =>
      simp only [hpt] at hperpS hperpG
      by_cases hrep : h.repetitionCountAt t p ≥ 4
      · simp only [hrep, ↓reduceIte] at hperpS hperpG
        cases hf : h.firstOccurrenceAt t p with
        | none => simp [hf] at hperpS
        | some t0 =>
          simp only [hf] at hperpS hperpG
          obtain ⟨ht0_le, hp0⟩ := firstOccurrenceAt_spec h t p t0 hf
          have ht0_lt : t0 < t := allMovesAreChecksInRange_nonempty_lt hperpS
          have hpos0 : h.posAt 0 = some h.initial := positionsAux_getElem_zero h.initial h.steps
          obtain ⟨p0', hp0', hvp0', _⟩ :=
            allStepsBasicLegalInRange_valid hpos0 hvalid0 hnoOpp0 hlegal t0 (Nat.zero_le _) ht0_le
          rw [hp0] at hp0'
          have hpeq : p = p0' := Option.some.inj hp0'
          have hleg_sub : h.allStepsBasicLegalInRange t0 t = true := by
            unfold History.allStepsBasicLegalInRange at hlegal ⊢
            rw [List.all_eq_true] at hlegal ⊢
            intro k hk
            apply hlegal k
            rw [List.mem_map] at hk ⊢
            obtain ⟨i, hi, rfl⟩ := hk
            rw [List.mem_range] at hi
            exact ⟨t0 + i, List.mem_range.mpr (by omega), by omega⟩
          exact no_mutual_check_repetition h t0 t p ht0_lt hp0 hpt (hpeq ▸ hvp0') hleg_sub hperpS hperpG
      · simp [hrep] at hperpS

theorem hirateInit_no_opp_check : inCheck hirateInit hirateInit.turn.opponent = false := by
  decide

/--
  **主定理（平手初期局面版・局面側の仮定なし）**：
  平手初期局面 `hirateInit` から始まる任意の基礎合法手順において、
  先手・後手双方が同時に連続王手の千日手となることは不可能である。
-/
theorem hirate_no_mutual_perpetual_check (h : History) (t : Nat)
    (hinit : h.initial = hirateInit)
    (hlegal : h.allStepsBasicLegalInRange 0 t = true)
    (hperpS : h.isPerpetualCheckByAt t .sente = true)
    (hperpG : h.isPerpetualCheckByAt t .gote = true) :
    False :=
  no_mutual_perpetual_check h t (hinit ▸ hirateInit_valid) (hinit ▸ hirateInit_no_opp_check) hlegal hperpS hperpG

/--
  **系（反則条文版）**：
  任意の `RuleConfig` の下で、平手初期局面からの基礎合法手順において、
  先手・後手双方が同時に `.perpetualCheck`（連続王手の千日手）で反則負けになることは不可能である。
-/
theorem hirate_no_double_perpetual_check_loss (cfg : RuleConfig) (h : History) (t : Nat)
    (hinit : h.initial = hirateInit)
    (hlegal : h.allStepsBasicLegalInRange 0 t = true)
    (hS : losesByFoulAt cfg h t .sente .perpetualCheck = true)
    (hG : losesByFoulAt cfg h t .gote .perpetualCheck = true) :
    False := by
  cases t with
  | zero => simp [losesByFoulAt] at hS
  | succ k =>
    unfold losesByFoulAt at hS hG
    cases hp : h.posAt k with
    | none => simp [hp] at hS
    | some prevPos =>
      cases hs : h.stepAt (k + 1) with
      | none => simp [hp, hs] at hS
      | some st =>
        simp only [hp, hs] at hS hG
        exact hirate_no_mutual_perpetual_check h (k + 1) hinit hlegal hS hG

end MutualCheck
