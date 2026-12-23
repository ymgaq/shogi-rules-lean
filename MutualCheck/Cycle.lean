import MutualCheck.BoardProps

namespace MutualCheck

open ShogiRules

/-!
# 双方連続王手閉路の基本構造（玉の不動性・睨み分類・唯一王手駒）

1. `MutualCheckCycle`：長さ `len ≥ 1` の合法な双方連続王手閉路（`Fin len` で巡回）。
2. `kings_immobile`（命題2.2）：閉路中で先後双方の玉は一度も動かない。
3. `stares`（定義2.3）：不動駒のみを残した盤面で相手玉を睨むかによる分類。
   - `staring_stays_staring`（補題2.6）
   - `drop_always_staring`（補題2.7）
   - `nonStaring_stays_nonStaring`（補題2.8）
   - `nonStaring_never_captured`（補題2.9）
   - `nonStaring_never_promotes`
4. `unique_checker`：閉路の各時点で王手をかけている駒のマス `chkSq i` は一意である。
-/

structure MutualCheckCycle where
  len : Nat
  hlen : len ≥ 1
  pos : Fin len → Position
  mv : Fin len → RawMove
  valid0 : ValidPos (pos ⟨0, by omega⟩)
  legal : ∀ i : Fin len, isBasicLegal (pos i) (mv i) = true
  step : ∀ i : Fin len,
    pos ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩ =
      applyRawMove (pos i) (pos i).turn (mv i)
  checked : ∀ i : Fin len, inCheck (pos i) (pos i).turn = true

/-! ## 基本補助定理（座標・`signInt`・`betweenOpen`・桂馬排除） -/

theorem square_ext {a b : Square}
    (hf : a.file.val = b.file.val) (hr : a.rank.val = b.rank.val) : a = b := by
  cases a; cases b
  congr 1 <;> exact Fin.ext (by assumption)

theorem square_ne_iff {a b : Square} :
    a ≠ b ↔ a.file.val ≠ b.file.val ∨ a.rank.val ≠ b.rank.val := by
  constructor
  · intro hne
    by_cases hf : a.file.val = b.file.val
    · by_cases hr : a.rank.val = b.rank.val
      · exact (hne (square_ext hf hr)).elim
      · exact Or.inr hr
    · exact Or.inl hf
  · rintro (hf | hr) heq <;> subst heq <;> contradiction

theorem signInt_cases (x : Int) :
    (x > 0 ∧ signInt x = 1) ∨ (x < 0 ∧ signInt x = -1) ∨ (x = 0 ∧ signInt x = 0) := by
  unfold signInt
  by_cases h1 : x > 0
  · exact Or.inl ⟨h1, by simp [h1]⟩
  · by_cases h2 : x < 0
    · exact Or.inr (Or.inl ⟨h2, by simp [h1, h2]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by simp [h1, h2]⟩)

theorem signInt_eq_one_iff (x : Int) : signInt x = 1 ↔ x > 0 := by
  rcases signInt_cases x with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [hs] <;> omega

theorem signInt_eq_neg_one_iff (x : Int) : signInt x = -1 ↔ x < 0 := by
  rcases signInt_cases x with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [hs] <;> omega

theorem signInt_eq_zero_iff (x : Int) : signInt x = 0 ↔ x = 0 := by
  rcases signInt_cases x with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [hs] <;> omega

theorem betweenOpen_ne_left {a b c : Square} (h : betweenOpen a b c) : c ≠ a := by
  rcases h with ⟨hray, k, hk1, hklt, hcf, hcr⟩
  intro heq; rw [heq] at hcf hcr
  rcases signInt_cases ((b.file.val : Int) - a.file.val) with ⟨_, hsf⟩ | ⟨_, hsf⟩ | ⟨_, hsf⟩ <;>
  rcases signInt_cases ((b.rank.val : Int) - a.rank.val) with ⟨_, hsr⟩ | ⟨_, hsr⟩ | ⟨_, hsr⟩ <;>
  rw [hsf] at hcf <;> rw [hsr] at hcr <;> omega

theorem betweenOpen_ne_right {a b c : Square} (h : betweenOpen a b c) : c ≠ b :=
  betweenOpen_ne_left (betweenOpen_symm h)

theorem not_unprom_knight_of_betweenOpen {b : Board} {p : Piece} {s k u : Square}
    (hatt : pieceAttacks b p s k = true) (hbet : betweenOpen s k u) :
    ¬ (p.kind = .knight ∧ p.promoted = false) := by
  rintro ⟨hk, hp⟩
  rcases p with ⟨owner, kind, prom⟩
  dsimp at hk hp; subst hk; subst hp
  rcases hbet with ⟨hray, _, _, _, _, _⟩
  unfold pieceAttacks at hatt
  cases owner <;> simp at hatt <;> omega

/-! ## 幾何補助定理：8方向半直線と玉の1マス移動による共線性の崩壊 -/

/-- 同じ8方向半直線上の2点 `a, b`（`k` から見て同じ側）では、近い方が遠い方の内部にある -/
theorem betweenOpen_of_same_ray {k a b : Square}
    (ha : betweenOpen a k b → False)
    (hb : betweenOpen b k a → False)
    (hne : a ≠ b)
    (h1 : onEightRay k a) (h2 : onEightRay k b)
    (hdir : signInt ((a.file.val : Int) - k.file.val) = signInt ((b.file.val : Int) - k.file.val) ∧
            signInt ((a.rank.val : Int) - k.rank.val) = signInt ((b.rank.val : Int) - k.rank.val)) :
    False := by
  have ha_ne : a.file.val ≠ k.file.val ∨ a.rank.val ≠ k.rank.val :=
    square_ne_iff.mp h1.2.symm
  have hb_ne : b.file.val ≠ k.file.val ∨ b.rank.val ≠ k.rank.val :=
    square_ne_iff.mp h2.2.symm
  let sa := max (((a.file.val : Int) - k.file.val).natAbs) (((a.rank.val : Int) - k.rank.val).natAbs)
  let sb := max (((b.file.val : Int) - k.file.val).natAbs) (((b.rank.val : Int) - k.rank.val).natAbs)
  have ha_pos : sa ≥ 1 := by dsimp [sa]; omega
  have hb_pos : sb ≥ 1 := by dsimp [sb]; omega
  have h1r := h1.1
  have h2r := h2.1
  rcases signInt_cases ((a.file.val : Int) - k.file.val) with ⟨haf, hsf_a⟩ | ⟨haf, hsf_a⟩ | ⟨haf, hsf_a⟩ <;>
  rcases signInt_cases ((a.rank.val : Int) - k.rank.val) with ⟨har, hsr_a⟩ | ⟨har, hsr_a⟩ | ⟨har, hsr_a⟩ <;>
  rcases signInt_cases ((b.file.val : Int) - k.file.val) with ⟨hbf, hsf_b⟩ | ⟨hbf, hsf_b⟩ | ⟨hbf, hsf_b⟩ <;>
  rcases signInt_cases ((b.rank.val : Int) - k.rank.val) with ⟨hbr, hsr_b⟩ | ⟨hbr, hsr_b⟩ | ⟨hbr, hsr_b⟩
  all_goals (
    have hdf := hdir.1; have hdr := hdir.2
    rw [hsf_a, hsf_b] at hdf; rw [hsr_a, hsr_b] at hdr
    try omega)
  all_goals (
    by_cases hse : sa = sb
    · apply hne; apply square_ext <;> dsimp [sa, sb] at hse <;> omega
    · by_cases hlt : sa < sb
      · apply hb; apply betweenOpen_symm
        refine ⟨h2r, sa, ha_pos, hlt, ?_, ?_⟩
        · rw [hsf_b]; dsimp [sa]; omega
        · rw [hsr_b]; dsimp [sa]; omega
      · apply ha; apply betweenOpen_symm
        refine ⟨h1r, sb, hb_pos, by omega, ?_, ?_⟩
        · rw [hsf_a]; dsimp [sb]; omega
        · rw [hsr_a]; dsimp [sb]; omega)

/-- `betweenOpen q k f` かつ `betweenOpen f k u` なら `betweenOpen q k u` -/
theorem betweenOpen_trans_left {q k f u : Square}
    (hqf : betweenOpen q k f) (hfu : betweenOpen f k u) :
    betweenOpen q k u := by
  rcases betweenOpen_symm hqf with ⟨hr1, m1, hm1, hm1lt, hf1, hrr1⟩
  rcases betweenOpen_symm hfu with ⟨hr2, m2, hm2, hm2lt, hf2, hrr2⟩
  rcases signInt_cases ((q.file.val : Int) - k.file.val) with ⟨hqf_s, hsf_q⟩ | ⟨hqf_s, hsf_q⟩ | ⟨hqf_s, hsf_q⟩ <;>
  rcases signInt_cases ((q.rank.val : Int) - k.rank.val) with ⟨hqr_s, hsr_q⟩ | ⟨hqr_s, hsr_q⟩ | ⟨hqr_s, hsr_q⟩ <;>
  rw [hsf_q] at hf1 <;> rw [hsr_q] at hrr1
  all_goals (
    have hsf_f : signInt ((f.file.val : Int) - k.file.val) = signInt ((q.file.val : Int) - k.file.val) := by
      rw [hsf_q]
      rcases signInt_cases ((f.file.val : Int) - k.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
    have hsr_f : signInt ((f.rank.val : Int) - k.rank.val) = signInt ((q.rank.val : Int) - k.rank.val) := by
      rw [hsr_q]
      rcases signInt_cases ((f.rank.val : Int) - k.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
    apply betweenOpen_symm
    refine ⟨hr1, m2, hm2, by omega, ?_, ?_⟩
    · rwa [hsf_f] at hf2
    · rwa [hsr_f] at hrr2)

/-- `betweenOpen q1 k f` かつ `betweenOpen q2 k f` なら、`q1` と `q2` は `k` から同じ8方向半直線上にある -/
theorem same_ray_of_betweenOpen {q1 q2 k f : Square}
    (h1 : betweenOpen q1 k f) (h2 : betweenOpen q2 k f) :
    onEightRay k q1 ∧ onEightRay k q2 ∧
    signInt ((q1.file.val : Int) - k.file.val) = signInt ((q2.file.val : Int) - k.file.val) ∧
    signInt ((q1.rank.val : Int) - k.rank.val) = signInt ((q2.rank.val : Int) - k.rank.val) := by
  rcases betweenOpen_symm h1 with ⟨hr1, m1, hm1, hm1lt, hf1, hrr1⟩
  rcases betweenOpen_symm h2 with ⟨hr2, m2, hm2, hm2lt, hf2, hrr2⟩
  have hne1 : k ≠ q1 := by
    intro heq; subst heq; simp at hm1lt
  have hne2 : k ≠ q2 := by
    intro heq; subst heq; simp at hm2lt
  have hsf : signInt ((q1.file.val : Int) - k.file.val) = signInt ((q2.file.val : Int) - k.file.val) := by
    rcases signInt_cases ((q1.file.val : Int) - k.file.val) with ⟨_, h1s⟩ | ⟨_, h1s⟩ | ⟨_, h1s⟩ <;>
    rcases signInt_cases ((q2.file.val : Int) - k.file.val) with ⟨_, h2s⟩ | ⟨_, h2s⟩ | ⟨_, h2s⟩ <;>
    rw [h1s] at hf1 ⊢ <;> rw [h2s] at hf2 ⊢ <;> omega
  have hsr : signInt ((q1.rank.val : Int) - k.rank.val) = signInt ((q2.rank.val : Int) - k.rank.val) := by
    rcases signInt_cases ((q1.rank.val : Int) - k.rank.val) with ⟨_, h1s⟩ | ⟨_, h1s⟩ | ⟨_, h1s⟩ <;>
    rcases signInt_cases ((q2.rank.val : Int) - k.rank.val) with ⟨_, h2s⟩ | ⟨_, h2s⟩ | ⟨_, h2s⟩ <;>
    rw [h1s] at hrr1 ⊢ <;> rw [h2s] at hrr2 ⊢ <;> omega
  exact ⟨⟨hr1, hne1⟩, ⟨hr2, hne2⟩, hsf, hsr⟩

private theorem king_step_collinear (m : Nat) (hm2 : m ≥ 2) (sf sr df dr : Int)
    (hsf : sf = 1 ∨ sf = -1 ∨ sf = 0) (hsr : sr = 1 ∨ sr = -1 ∨ sr = 0)
    (hne : ¬(sf = 0 ∧ sr = 0))
    (hd : max df.natAbs dr.natAbs = 1)
    (htray : (m : Int) * sf + df = 0 ∨ (m : Int) * sr + dr = 0 ∨
             ((m : Int) * sf + df).natAbs = ((m : Int) * sr + dr).natAbs)
    (hdist : max ((m : Int) * sf + df).natAbs ((m : Int) * sr + dr).natAbs ≥ 2) :
    (df = sf ∧ dr = sr) ∨ (df = -sf ∧ dr = -sr) := by
  rcases hsf with rfl | rfl | rfl <;> rcases hsr with rfl | rfl | rfl <;> omega

/-- `betweenOpen q k f` かつ `f` が `k` から距離2以上で、`t` が `f` から1マス移動して
    `betweenOpen q k t` でなく `t ≠ q` なら、`t` と `k` は距離2以上ならば8方向直線上にはない（命題2.2の幾何学的核心） -/
theorem king_move_breaks_ray {q k f t : Square}
    (hqf : betweenOpen q k f)
    (hdist_f : max (((f.file.val : Int) - k.file.val).natAbs)
                   (((f.rank.val : Int) - k.rank.val).natAbs) ≥ 2)
    (hstep : max (((t.file.val : Int) - f.file.val).natAbs)
                 (((t.rank.val : Int) - f.rank.val).natAbs) = 1)
    (hnot_blk : ¬ betweenOpen q k t)
    (ht_ne_q : t ≠ q)
    (hdist : max (((t.file.val : Int) - k.file.val).natAbs)
                 (((t.rank.val : Int) - k.rank.val).natAbs) ≥ 2) :
    ¬ onEightRay k t := by
  rcases betweenOpen_symm hqf with ⟨hray, m, hm1, hmlt, hff, hfr⟩
  intro ⟨htray, _⟩
  let sf := signInt ((q.file.val : Int) - k.file.val)
  let sr := signInt ((q.rank.val : Int) - k.rank.val)
  let df : Int := (t.file.val : Int) - f.file.val
  let dr : Int := (t.rank.val : Int) - f.rank.val
  have hsf : sf = 1 ∨ sf = -1 ∨ sf = 0 := by
    rcases signInt_cases ((q.file.val : Int) - k.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [sf, h]
  have hsr : sr = 1 ∨ sr = -1 ∨ sr = 0 := by
    rcases signInt_cases ((q.rank.val : Int) - k.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [sr, h]
  have hne : ¬(sf = 0 ∧ sr = 0) := by
    rintro ⟨h1, h2⟩
    have h1' : (q.file.val : Int) - k.file.val = 0 := (signInt_eq_zero_iff _).mp h1
    have h2' : (q.rank.val : Int) - k.rank.val = 0 := (signInt_eq_zero_iff _).mp h2
    omega
  have hm2 : m ≥ 2 := by
    have hf1 : ((f.file.val : Int) - k.file.val).natAbs ≤ m := by
      rcases hsf with h1 | h1 | h1 <;> (dsimp [sf] at h1; rw [h1] at hff; exact by omega)
    have hr1 : ((f.rank.val : Int) - k.rank.val).natAbs ≤ m := by
      rcases hsr with h2 | h2 | h2 <;> (dsimp [sr] at h2; rw [h2] at hfr; exact by omega)
    exact Nat.le_trans hdist_f (Nat.max_le.mpr ⟨hf1, hr1⟩)
  have htf_eq : (t.file.val : Int) - k.file.val = (m : Int) * sf + df := by
    dsimp only [sf, df]; clear hray htray hstep hdist hdist_f hsf hsr hne hm2; omega
  have htr_eq : (t.rank.val : Int) - k.rank.val = (m : Int) * sr + dr := by
    dsimp only [sr, dr]; clear hray htray hstep hdist hdist_f hsf hsr hne hm2; omega
  have hcol := king_step_collinear m hm2 sf sr df dr hsf hsr hne hstep
    (by rwa [← htf_eq, ← htr_eq]) (by rwa [← htf_eq, ← htr_eq])
  rcases hcol with ⟨hdf, hdr⟩ | ⟨hdf, hdr⟩
  · have htf : (t.file.val : Int) = k.file.val + (m + 1 : Nat) * sf := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; dsimp [sf, df] at hdf ⊢; clear hray htray hstep hdist hdist_f hsf hsr hne hm2; omega
    have htr : (t.rank.val : Int) = k.rank.val + (m + 1 : Nat) * sr := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; dsimp [sr, dr] at hdr ⊢; clear hray htray hstep hdist hdist_f hsf hsr hne hm2; omega
    by_cases heq : m + 1 = max (((q.file.val : Int) - k.file.val).natAbs) (((q.rank.val : Int) - k.rank.val).natAbs)
    · apply ht_ne_q
      have hqf_e : (q.file.val : Int) = k.file.val + (m + 1 : Nat) * sf := by
        rw [heq]; dsimp only [sf]
        clear htray hstep hdist hdist_f hsf hsr hne hm2 htf htr hff hfr htf_eq htr_eq hdf hdr
        rcases signInt_cases ((q.file.val : Int) - k.file.val) with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
        rw [h1] <;> omega
      have hqr_e : (q.rank.val : Int) = k.rank.val + (m + 1 : Nat) * sr := by
        rw [heq]; dsimp only [sr]
        clear htray hstep hdist hdist_f hsf hsr hne hm2 htf htr hff hfr htf_eq htr_eq hdf hdr hqf_e
        rcases signInt_cases ((q.rank.val : Int) - k.rank.val) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rw [h2] <;> omega
      clear hray htray hstep hdist hdist_f hsf hsr hne hm2 hff hfr htf_eq htr_eq hdf hdr heq
      apply square_ext <;> omega
    · exact hnot_blk (betweenOpen_symm ⟨hray, m + 1, by omega, by omega, htf, htr⟩)
  · have htf : (t.file.val : Int) = k.file.val + (m - 1 : Nat) * sf := by
      have hm1' : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
      rw [hm1', Int.sub_mul, Int.one_mul]; dsimp [sf, df] at hdf ⊢; clear hray htray hstep hdist hdist_f hsf hsr hne hm2; omega
    have htr : (t.rank.val : Int) = k.rank.val + (m - 1 : Nat) * sr := by
      have hm1' : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
      rw [hm1', Int.sub_mul, Int.one_mul]; dsimp [sr, dr] at hdr ⊢; clear hray htray hstep hdist hdist_f hsf hsr hne hm2; omega
    exact hnot_blk (betweenOpen_symm ⟨hray, m - 1, by omega, by omega, htf, htr⟩)

namespace MutualCheckCycle

variable (c : MutualCheckCycle)

def nextIdx (i : Fin c.len) : Fin c.len :=
  ⟨(i.val + 1) % c.len, Nat.mod_lt _ (by have := c.hlen; omega)⟩

def prevIdx (i : Fin c.len) : Fin c.len :=
  ⟨(i.val + c.len - 1) % c.len, Nat.mod_lt _ (by have := c.hlen; omega)⟩

theorem nextIdx_prevIdx (i : Fin c.len) : c.nextIdx (c.prevIdx i) = i := by
  apply Fin.ext
  dsimp [nextIdx, prevIdx]
  have hlen := c.hlen
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]
    have h01 : 0 + c.len - 1 = c.len - 1 := by omega
    have h1 : (c.len - 1) % c.len = c.len - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h01, h1]
    have h2 : c.len - 1 + 1 = c.len := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.val + c.len - 1) % c.len = i.val - 1 := by
      have : i.val + c.len - 1 = (i.val - 1) + c.len := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem prevIdx_nextIdx (i : Fin c.len) : c.prevIdx (c.nextIdx i) = i := by
  apply Fin.ext
  dsimp [nextIdx, prevIdx]
  have hlen := c.hlen
  have hi := i.isLt
  by_cases hlast : i.val + 1 = c.len
  · rw [hlast, Nat.mod_self]
    have h1 : 0 + c.len - 1 = c.len - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : i.val + 1 < c.len := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : i.val + 1 + c.len - 1 = i.val + c.len := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem step_eq (i : Fin c.len) :
    c.pos (c.nextIdx i) = applyRawMove (c.pos i) (c.pos i).turn (c.mv i) :=
  c.step i

theorem turn_next (i : Fin c.len) :
    (c.pos (c.nextIdx i)).turn = (c.pos i).turn.opponent := by
  rw [c.step_eq i]
  have hleg := c.legal i
  cases hm : c.mv i with
  | move f t pr =>
    simp only [hm, isBasicLegal] at hleg
    cases hf : Board.get (c.pos i).board f with
    | none => simp [hf] at hleg
    | some p => simp [applyRawMove, hf]
  | drop dk t =>
    simp [applyRawMove]

theorem turn_prev (i : Fin c.len) :
    (c.pos (c.prevIdx i)).turn = (c.pos i).turn.opponent := by
  have h := c.turn_next (c.prevIdx i)
  rw [c.nextIdx_prevIdx i] at h
  rw [h, Player.opponent_opponent]

theorem not_inCheck_opp (i : Fin c.len) :
    inCheck (c.pos i) (c.pos i).turn.opponent = false := by
  let j := c.prevIdx i
  have hstep : c.pos i = applyRawMove (c.pos j) (c.pos j).turn (c.mv j) := by
    have := c.step_eq j
    rwa [c.nextIdx_prevIdx i] at this
  have hturn : (c.pos j).turn = (c.pos i).turn.opponent := c.turn_prev i
  rw [← hturn, hstep]
  have hleg := c.legal j
  cases hm : c.mv j with
  | move f t pr =>
    simp only [hm, isBasicLegal] at hleg
    cases hf : Board.get (c.pos j).board f with
    | none => simp [hf] at hleg
    | some p =>
      simp only [hf] at hleg
      by_cases h1 : p.owner != (c.pos j).turn
      · simp [h1] at hleg
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hleg
        simp at hleg
        exact hleg.2.2.2.2
  | drop dk t =>
    simp only [hm, isBasicLegal] at hleg
    by_cases h1 : dk == .king
    · simp [h1] at hleg
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hleg
      by_cases h2 : ((c.pos j).handOf (c.pos j).turn).count dk == 0
      · simp [h2] at hleg
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hleg
        by_cases h3 : (Board.get (c.pos j).board t).isSome
        · simp [h3] at hleg
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hleg
          by_cases h4 : isImmobileSquare (c.pos j).turn dk false t
          · simp [h4] at hleg
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hleg
            by_cases h5 : dk == .pawn && hasUnpromotedPawnOnFile (c.pos j).board (c.pos j).turn t.file
            · simp [h5] at hleg
            · simp only [h5, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hleg
              exact hleg

theorem valid (i : Fin c.len) : ValidPos (c.pos i) := by
  have hlen := c.hlen
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact c.valid0
  | succ k ih =>
    have hprev := ih (by omega)
    let j : Fin c.len := ⟨k, by omega⟩
    have hnext : c.nextIdx j = ⟨k + 1, hk⟩ := by
      apply Fin.ext; dsimp [nextIdx, j]; exact Nat.mod_eq_of_lt hk
    have hstep : c.pos ⟨k + 1, hk⟩ = applyRawMove (c.pos j) (c.pos j).turn (c.mv j) := by
      rw [← hnext]; exact c.step_eq j
    rw [hstep]
    exact validPos_applyRawMove hprev (c.legal j) (c.not_inCheck_opp j)

theorem valid_kingCount (i : Fin c.len) (pl : Player) :
    kingCount (c.pos i).board pl = 1 := by
  cases pl
  · exact (c.valid i).senteKing
  · exact (c.valid i).goteKing

theorem cycle_const_of_le (f : Fin c.len → Nat) (hdec : ∀ i, f (c.nextIdx i) ≤ f i) :
    ∀ i, f (c.nextIdx i) = f i := by
  have hlen := c.hlen
  have hle_iter : ∀ (k : Nat) (i : Fin c.len),
      f ⟨(i.val + k) % c.len, Nat.mod_lt _ (by omega)⟩ ≤ f i := by
    intro k
    induction k with
    | zero =>
      intro i
      have : (i.val + 0) % c.len = i.val := by simp [Nat.mod_eq_of_lt i.isLt]
      have heq : (⟨(i.val + 0) % c.len, Nat.mod_lt _ (by omega)⟩ : Fin c.len) = i :=
        Fin.ext this
      rw [heq]; exact Nat.le_refl _
    | succ k ih =>
      intro i
      let j : Fin c.len := ⟨(i.val + k) % c.len, Nat.mod_lt _ (by omega)⟩
      have h1 : f (c.nextIdx j) ≤ f j := hdec j
      have h2 : f j ≤ f i := ih i
      have heq : c.nextIdx j = ⟨(i.val + (k + 1)) % c.len, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [nextIdx, j]
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod, Nat.add_assoc]
      rw [← heq]
      exact Nat.le_trans h1 h2
  intro i
  have h1 : f (c.nextIdx i) ≤ f i := hdec i
  have h2 : f i ≤ f (c.nextIdx i) := by
    have h := hle_iter (c.len - 1) (c.nextIdx i)
    have heq : (⟨((c.nextIdx i).val + (c.len - 1)) % c.len, Nat.mod_lt _ (by omega)⟩ : Fin c.len) = i := by
      apply Fin.ext; dsimp [nextIdx]
      have : ((i.val + 1) % c.len + (c.len - 1)) % c.len = (i.val + 1 + (c.len - 1)) % c.len := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
      rw [this]
      have : i.val + 1 + (c.len - 1) = i.val + c.len := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rwa [heq] at h
  exact Nat.le_antisymm h1 h2

noncomputable def kingSq (i : Fin c.len) (pl : Player) : Square :=
  Classical.choose (kingSquare_some_of_count (c.valid i).wf (c.valid_kingCount i pl))

theorem kingSq_spec (i : Fin c.len) (pl : Player) :
    ∃ p, Board.get (c.pos i).board (c.kingSq i pl) = some p ∧
      p.owner = pl ∧ p.kind = .king ∧
      kingSquare (c.pos i).board pl = some (c.kingSq i pl) :=
  Classical.choose_spec (kingSquare_some_of_count (c.valid i).wf (c.valid_kingCount i pl))

theorem kingSquare_eq (i : Fin c.len) (pl : Player) :
    kingSquare (c.pos i).board pl = some (c.kingSq i pl) :=
  (c.kingSq_spec i pl).choose_spec.2.2.2

theorem kingSq_eq_of_mem {i : Fin c.len} {pl : Player} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p) (ho : p.owner = pl) (hk : p.kind = .king) :
    s = c.kingSq i pl := by
  have h1 := kingSquare_eq_some_of_mem (c.valid i).wf (c.valid_kingCount i pl) hs ⟨ho, hk⟩
  rw [c.kingSquare_eq i pl] at h1
  exact (Option.some.inj h1).symm

/-- 玉は常に未成 -/
theorem king_unpromoted {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p) (hk : p.kind = .king) :
    p.promoted = false := by
  cases hp : p.promoted with
  | false => rfl
  | true =>
    have hcan := (c.valid i).noBadPromo s p (board_get_mem hs) hp
    simp [hk, PieceKind.canPromote] at hcan

/-- 双方の玉は常に隣接しない（チェビシェフ距離2以上） -/
theorem kings_not_adj (i : Fin c.len) (pl : Player) :
    max (((c.kingSq i pl).file.val : Int) - (c.kingSq i pl.opponent).file.val).natAbs
        (((c.kingSq i pl).rank.val : Int) - (c.kingSq i pl.opponent).rank.val).natAbs ≥ 2 := by
  obtain ⟨p1, hg1, ho1, hk1, _⟩ := c.kingSq_spec i pl
  obtain ⟨p2, hg2, ho2, hk2, _⟩ := c.kingSq_spec i pl.opponent
  by_cases hge : max (((c.kingSq i pl).file.val : Int) - (c.kingSq i pl.opponent).file.val).natAbs
                     (((c.kingSq i pl).rank.val : Int) - (c.kingSq i pl.opponent).rank.val).natAbs ≥ 2
  · exact hge
  · exfalso
    by_cases heq : c.kingSq i pl = c.kingSq i pl.opponent
    · rw [heq, hg2] at hg1
      have hpeq := Option.some.inj hg1
      rw [← hpeq, ho2] at ho1
      exact Player.opponent_ne pl ho1
    · have hne_c := square_ne_iff.mp heq
      have hdist1 : max (((c.kingSq i pl).file.val : Int) - (c.kingSq i pl.opponent).file.val).natAbs
                        (((c.kingSq i pl).rank.val : Int) - (c.kingSq i pl.opponent).rank.val).natAbs = 1 := by
        omega
      have hno := c.not_inCheck_opp i
      let turn := (c.pos i).turn
      obtain ⟨pt, hgt, hot, hkt, _⟩ := c.kingSq_spec i turn
      have hpt_prom := c.king_unpromoted hgt hkt
      have hdist_turn : max (((c.kingSq i turn.opponent).file.val : Int) - (c.kingSq i turn).file.val).natAbs
                            (((c.kingSq i turn.opponent).rank.val : Int) - (c.kingSq i turn).rank.val).natAbs = 1 := by
        cases h1 : pl <;> cases turn <;>
        simp [Player.opponent, h1] at hdist1 ⊢ <;> omega
      have hatt : pieceAttacks (c.pos i).board pt (c.kingSq i turn) (c.kingSq i turn.opponent) = true := by
        unfold pieceAttacks
        simp [hpt_prom, hkt, hdist_turn]
      have hchk : inCheck (c.pos i) turn.opponent = true := by
        unfold inCheck
        rw [c.kingSquare_eq i turn.opponent]
        unfold isAttackedBy
        rw [List.any_eq_true]
        refine ⟨(c.kingSq i turn, pt), board_get_mem hgt, ?_⟩
        simp [hot, Player.opponent_opponent, hatt]
      rw [hno] at hchk; cases hchk

/-- 着手 `mv i = .move f t pr` の基本情報を展開する補助定理 -/
theorem move_legal_info {i : Fin c.len} {f t : Square} {pr : Bool}
    (hm : c.mv i = .move f t pr) :
    ∃ mp, Board.get (c.pos i).board f = some mp ∧
      mp.owner = (c.pos i).turn ∧
      f ≠ t ∧
      (∀ cap, Board.get (c.pos i).board t = some cap → cap.owner = (c.pos i).turn.opponent) ∧
      pieceAttacks (c.pos i).board mp f t = true := by
  have hleg := c.legal i
  rw [hm] at hleg
  simp only [isBasicLegal] at hleg
  cases hf : Board.get (c.pos i).board f with
  | none => simp [hf] at hleg
  | some mp =>
    simp only [hf] at hleg
    have hown : mp.owner = (c.pos i).turn := by
      by_cases h : mp.owner != (c.pos i).turn
      · simp [h] at hleg
      · simpa using h
    have hne : f ≠ t := by
      intro heq; subst heq; simp [hf, hown] at hleg
    have hcap : ∀ cap, Board.get (c.pos i).board t = some cap → cap.owner = (c.pos i).turn.opponent := by
      intro cap ht
      have hne_o : cap.owner ≠ (c.pos i).turn := by
        by_cases h : cap.owner != (c.pos i).turn
        · intro heq; simp [heq] at h
        · simp [hown, ht, h] at hleg
      cases h1 : cap.owner <;> cases h2 : (c.pos i).turn <;> simp_all [Player.opponent]
    have hatt : pieceAttacks (c.pos i).board mp f t = true := by
      by_cases h : pieceAttacks (c.pos i).board mp f t = true
      · exact h
      · have h_f : pieceAttacks (c.pos i).board mp f t = false := Bool.eq_false_iff.mpr h
        cases ht : Board.get (c.pos i).board t <;> simp [hown, ht, h_f] at hleg
    exact ⟨mp, rfl, hown, hne, hcap, hatt⟩

/-- 相手玉は自分の手番の着手で動かない -/
theorem opp_king_unchanged (i : Fin c.len) :
    c.kingSq (c.nextIdx i) (c.pos i).turn.opponent = c.kingSq i (c.pos i).turn.opponent := by
  obtain ⟨kp, hgk, hok, hkk, _⟩ := c.kingSq_spec i (c.pos i).turn.opponent
  have hget_next : Board.get (c.pos (c.nextIdx i)).board (c.kingSq i (c.pos i).turn.opponent) = some kp := by
    rw [c.step_eq i]
    cases hm : c.mv i with
    | move f t pr =>
      obtain ⟨mp, hf, hown, _, _, hatt⟩ := c.move_legal_info hm
      have hfk : c.kingSq i (c.pos i).turn.opponent ≠ f := by
        intro heq; rw [heq, hf] at hgk
        have := Option.some.inj hgk
        rw [← this, hown] at hok; exact Player.opponent_ne _ hok.symm
      have htk : c.kingSq i (c.pos i).turn.opponent ≠ t := by
        intro heq
        have hatt' : pieceAttacks (c.pos i).board mp f (c.kingSq i (c.pos i).turn.opponent) = true := by
          rwa [heq]
        have hchk : inCheck (c.pos i) (c.pos i).turn.opponent = true := by
          unfold inCheck; rw [c.kingSquare_eq i (c.pos i).turn.opponent]
          unfold isAttackedBy; rw [List.any_eq_true]
          exact ⟨(f, mp), board_get_mem hf, by simp [hown, Player.opponent_opponent, hatt']⟩
        rw [c.not_inCheck_opp i] at hchk; cases hchk
      simp only [applyRawMove, hf]
      rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) htk]
      rw [board_get_set_ne (c.valid i).wf hfk none]
      exact hgk
    | drop dk t =>
      have hleg := c.legal i; rw [hm] at hleg
      have ht_none : Board.get (c.pos i).board t = none := by
        simp only [isBasicLegal] at hleg
        cases ht : Board.get (c.pos i).board t with
        | none => rfl
        | some _ =>
          by_cases h1 : dk == .king
          · simp [h1] at hleg
          · by_cases h2 : ((c.pos i).handOf (c.pos i).turn).count dk == 0
            · simp [h1, h2] at hleg
            · simp [h1, h2, ht] at hleg
      have htk : c.kingSq i (c.pos i).turn.opponent ≠ t := by
        intro heq; rw [heq, ht_none] at hgk; cases hgk
      simp only [applyRawMove]
      rw [board_get_set_ne (c.valid i).wf htk]
      exact hgk
  exact (c.kingSq_eq_of_mem hget_next hok hkk).symm

/-- 手番側の非玉移動または駒打ちでは自玉は動かない -/
theorem own_king_unchanged_of_nonKing {i : Fin c.len}
    (hnonKing : ∀ f t pr, c.mv i = .move f t pr → f ≠ c.kingSq i (c.pos i).turn) :
    c.kingSq (c.nextIdx i) (c.pos i).turn = c.kingSq i (c.pos i).turn := by
  obtain ⟨kp, hgk, hok, hkk, _⟩ := c.kingSq_spec i (c.pos i).turn
  have hget_next : Board.get (c.pos (c.nextIdx i)).board (c.kingSq i (c.pos i).turn) = some kp := by
    rw [c.step_eq i]
    cases hm : c.mv i with
    | move f t pr =>
      obtain ⟨mp, hf, _, _, hcap, _⟩ := c.move_legal_info hm
      have hfk : c.kingSq i (c.pos i).turn ≠ f := (hnonKing f t pr hm).symm
      have htk : c.kingSq i (c.pos i).turn ≠ t := by
        intro heq; rw [heq] at hgk
        have := hcap kp hgk
        rw [hok] at this; exact Player.opponent_ne _ this.symm
      simp only [applyRawMove, hf]
      rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) htk]
      rw [board_get_set_ne (c.valid i).wf hfk none]
      exact hgk
    | drop dk t =>
      have hleg := c.legal i; rw [hm] at hleg
      have ht_none : Board.get (c.pos i).board t = none := by
        simp only [isBasicLegal] at hleg
        cases ht : Board.get (c.pos i).board t with
        | none => rfl
        | some _ =>
          by_cases h1 : dk == .king
          · simp [h1] at hleg
          · by_cases h2 : ((c.pos i).handOf (c.pos i).turn).count dk == 0
            · simp [h1, h2] at hleg
            · simp [h1, h2, ht] at hleg
      have htk : c.kingSq i (c.pos i).turn ≠ t := by
        intro heq; rw [heq, ht_none] at hgk; cases hgk
      simp only [applyRawMove]
      rw [board_get_set_ne (c.valid i).wf htk]
      exact hgk
  exact (c.kingSq_eq_of_mem hget_next hok hkk).symm

/-- 玉が動く手は開き王手でなければならず、動く前は8方向同一直線上、動いた後は8方向同一直線上でない -/
theorem king_move_breaks_kings_ray {i : Fin c.len} {f t : Square} {pr : Bool}
    (hm : c.mv i = .move f t pr) (hfk : f = c.kingSq i (c.pos i).turn) :
    onEightRay (c.kingSq i .sente) (c.kingSq i .gote) ∧
    ¬ onEightRay (c.kingSq (c.nextIdx i) .sente) (c.kingSq (c.nextIdx i) .gote) := by
  obtain ⟨mp, hf, hown, _, _, hatt⟩ := c.move_legal_info hm
  obtain ⟨kp, hgk, _, hkk, _⟩ := c.kingSq_spec i (c.pos i).turn
  have hfgk : Board.get (c.pos i).board f = some kp := by rwa [hfk]
  rw [hfgk] at hf; have hmp_eq := Option.some.inj hf; subst hmp_eq
  have hmp_prom := c.king_unpromoted hgk hkk
  have hstep1 : max (((t.file.val : Int) - f.file.val).natAbs)
                    (((t.rank.val : Int) - f.rank.val).natAbs) = 1 := by
    unfold pieceAttacks at hatt
    simpa [hmp_prom, hkk] using hatt
  have hkt_next : c.kingSq (c.nextIdx i) (c.pos i).turn = t := by
    have hgt : Board.get (c.pos (c.nextIdx i)).board t =
        some { kp with promoted := if pr then true else kp.promoted } := by
      rw [c.step_eq i, hm]; simp only [applyRawMove, hfgk]
      exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
    exact (c.kingSq_eq_of_mem hgt hown hkk).symm
  have hkopp_next := c.opp_king_unchanged i
  -- nextIdx i で相手玉に王手をかけている駒 (qSq, q) を取り出す
  have hchk := c.checked (c.nextIdx i)
  rw [c.turn_next i] at hchk
  unfold inCheck at hchk
  rw [c.kingSquare_eq (c.nextIdx i) (c.pos i).turn.opponent, hkopp_next] at hchk
  unfold isAttackedBy at hchk
  rw [List.any_eq_true] at hchk
  obtain ⟨⟨qSq, q⟩, hqmem, hqpred⟩ := hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Player.opponent_opponent] at hqpred
  rcases hqpred with ⟨hqown, hqatt⟩
  have hqget_next := (board_get_eq_some_iff (c.valid (c.nextIdx i)).wf).mpr hqmem
  have hdist_next : max (((t.file.val : Int) - (c.kingSq i (c.pos i).turn.opponent).file.val).natAbs)
                        (((t.rank.val : Int) - (c.kingSq i (c.pos i).turn.opponent).rank.val).natAbs) ≥ 2 := by
    have h := c.kings_not_adj (c.nextIdx i) (c.pos i).turn
    rwa [hkt_next, hkopp_next] at h
  have hq_ne_t : qSq ≠ t := by
    intro heq
    have hgt : Board.get (c.pos (c.nextIdx i)).board qSq =
        some { kp with promoted := if pr then true else kp.promoted } := by
      rw [heq, c.step_eq i, hm]; simp only [applyRawMove, hfgk]
      exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
    have hq_eq := Option.some.inj (hgt.symm.trans hqget_next)
    have hq_king : q.kind = .king := by rw [← hq_eq]; exact hkk
    have hq_prom := c.king_unpromoted hqget_next hq_king
    rw [heq] at hqatt
    unfold pieceAttacks at hqatt
    simp [hq_prom, hq_king] at hqatt
    omega
  have hq_ne_f : qSq ≠ f := by
    intro heq
    rw [c.step_eq i, hm] at hqget_next
    simp only [applyRawMove, hfgk] at hqget_next
    rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hq_ne_t] at hqget_next
    rw [heq, board_get_set_eq (c.valid i).wf f none] at hqget_next
    cases hqget_next
  have hqget_i : Board.get (c.pos i).board qSq = some q := by
    rw [c.step_eq i, hm] at hqget_next
    simp only [applyRawMove, hfgk] at hqget_next
    rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hq_ne_t] at hqget_next
    rw [board_get_set_ne (c.valid i).wf hq_ne_f none] at hqget_next
    exact hqget_next
  have hq_not_att_i : pieceAttacks (c.pos i).board q qSq (c.kingSq i (c.pos i).turn.opponent) = false := by
    cases h : pieceAttacks (c.pos i).board q qSq (c.kingSq i (c.pos i).turn.opponent) with
    | false => rfl
    | true =>
      exfalso
      have hchk_i : inCheck (c.pos i) (c.pos i).turn.opponent = true := by
        unfold inCheck; rw [c.kingSquare_eq i (c.pos i).turn.opponent]
        unfold isAttackedBy; rw [List.any_eq_true]
        exact ⟨(qSq, q), board_get_mem hqget_i, by simp [hqown, Player.opponent_opponent, h]⟩
      rw [c.not_inCheck_opp i] at hchk_i; cases hchk_i
  have hbet_f : betweenOpen qSq (c.kingSq i (c.pos i).turn.opponent) f := by
    by_cases hb : betweenOpen qSq (c.kingSq i (c.pos i).turn.opponent) f
    · exact hb
    · exfalso
      have hatt_i : pieceAttacks (c.pos i).board q qSq (c.kingSq i (c.pos i).turn.opponent) = true := by
        apply pieceAttacks_mono _ hqatt
        intro u hub hnone_next
        rw [c.step_eq i, hm] at hnone_next
        simp only [applyRawMove, hfgk] at hnone_next
        have hu_ne_t : u ≠ t := by
          intro heq; subst heq
          rw [board_get_set_eq (boardWF_set (c.valid i).wf f none) u] at hnone_next
          cases hnone_next
        have hu_ne_f : u ≠ f := fun heq => hb (heq ▸ hub)
        rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hu_ne_t] at hnone_next
        rw [board_get_set_ne (c.valid i).wf hu_ne_f none] at hnone_next
        exact hnone_next
      rw [hq_not_att_i] at hatt_i; cases hatt_i
  have hnot_blk : ¬ betweenOpen qSq (c.kingSq i (c.pos i).turn.opponent) t := by
    intro hbt
    have hnotK := not_unprom_knight_of_betweenOpen hqatt hbet_f
    have hnone := pieceAttacks_clear_of_ge_two hqatt hnotK t hbt
    rw [c.step_eq i, hm] at hnone
    simp only [applyRawMove, hfgk] at hnone
    rw [board_get_set_eq (boardWF_set (c.valid i).wf f none) t] at hnone
    cases hnone
  have hray_i : onEightRay (c.kingSq i (c.pos i).turn.opponent) f := by
    rcases betweenOpen_symm hbet_f with ⟨hray, m, hm1, hmlt, hff, hfr⟩
    refine ⟨?_, ?_⟩
    · rcases signInt_cases ((qSq.file.val : Int) - (c.kingSq i (c.pos i).turn.opponent).file.val) with
          ⟨_, hsf⟩ | ⟨_, hsf⟩ | ⟨_, hsf⟩ <;>
      rcases signInt_cases ((qSq.rank.val : Int) - (c.kingSq i (c.pos i).turn.opponent).rank.val) with
          ⟨_, hsr⟩ | ⟨_, hsr⟩ | ⟨_, hsr⟩ <;>
      rw [hsf] at hff <;> rw [hsr] at hfr <;> omega
    · intro heq
      have hne := betweenOpen_ne_right hbet_f
      exact hne heq.symm
  have hdist_f : max (((f.file.val : Int) - (c.kingSq i (c.pos i).turn.opponent).file.val).natAbs)
                     (((f.rank.val : Int) - (c.kingSq i (c.pos i).turn.opponent).rank.val).natAbs) ≥ 2 := by
    rw [hfk]; exact c.kings_not_adj i (c.pos i).turn
  have hnot_ray_next : ¬ onEightRay (c.kingSq i (c.pos i).turn.opponent) t :=
    king_move_breaks_ray hbet_f hdist_f hstep1 hnot_blk hq_ne_t.symm hdist_next
  have hon_symm : ∀ a b, onEightRay a b ↔ onEightRay b a := by
    intro a b; unfold onEightRay; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2.symm⟩
  cases hpt : (c.pos i).turn
  · simp only [hpt, Player.opponent] at hfk hkt_next hkopp_next hray_i hnot_ray_next
    rw [hfk] at hray_i
    rw [hkt_next, hkopp_next]
    exact ⟨(hon_symm _ _).mp hray_i, fun h => hnot_ray_next ((hon_symm _ _).mpr h)⟩
  · simp only [hpt, Player.opponent] at hfk hkt_next hkopp_next hray_i hnot_ray_next
    rw [hfk] at hray_i
    rw [hkt_next, hkopp_next]
    exact ⟨hray_i, hnot_ray_next⟩

/-- **命題 2.2（玉は不動駒）**：閉路のすべての時点で先手玉・後手玉の位置は一定である -/
theorem kings_immobile (i : Fin c.len) (pl : Player) :
    c.kingSq i pl = c.kingSq ⟨0, by have := c.hlen; omega⟩ pl := by
  have hlen := c.hlen
  have hno_king_move : ∀ j : Fin c.len, ∀ f t pr, c.mv j = .move f t pr → f ≠ c.kingSq j (c.pos j).turn := by
    intro j f t pr hm hfk
    obtain ⟨hray_j, hnot_ray_next⟩ := c.king_move_breaks_kings_ray hm hfk
    have hpres : ∀ (k : Nat),
        ¬ onEightRay (c.kingSq ⟨((c.nextIdx j).val + k) % c.len, Nat.mod_lt _ (by omega)⟩ .sente)
                     (c.kingSq ⟨((c.nextIdx j).val + k) % c.len, Nat.mod_lt _ (by omega)⟩ .gote) := by
      intro k
      induction k with
      | zero =>
        have heq : (⟨((c.nextIdx j).val + 0) % c.len, Nat.mod_lt _ (by omega)⟩ : Fin c.len) = c.nextIdx j :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (c.nextIdx j).isLt])
        rwa [heq]
      | succ k ih =>
        let idx : Fin c.len := ⟨((c.nextIdx j).val + k) % c.len, Nat.mod_lt _ (by omega)⟩
        have hidx_next : c.nextIdx idx = ⟨((c.nextIdx j).val + (k + 1)) % c.len, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [nextIdx, idx]
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod, Nat.add_assoc]
        rw [← hidx_next]
        have hnonK : ∀ f' t' pr', c.mv idx = .move f' t' pr' → f' ≠ c.kingSq idx (c.pos idx).turn := by
          intro f' t' pr' hm' hfk'
          exact ih (c.king_move_breaks_kings_ray hm' hfk').1
        have h1 := c.own_king_unchanged_of_nonKing hnonK
        have h2 := c.opp_king_unchanged idx
        cases hpt : (c.pos idx).turn
        · simp only [hpt, Player.opponent] at h1 h2; rwa [h1, h2]
        · simp only [hpt, Player.opponent] at h1 h2; rwa [h1, h2]
    have hcontra := hpres (c.len - 1)
    have heq : (⟨((c.nextIdx j).val + (c.len - 1)) % c.len, Nat.mod_lt _ (by omega)⟩ : Fin c.len) = j := by
      apply Fin.ext; dsimp [nextIdx]
      have : ((j.val + 1) % c.len + (c.len - 1)) % c.len = (j.val + 1 + (c.len - 1)) % c.len := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
      rw [this]
      have : j.val + 1 + (c.len - 1) = j.val + c.len := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [heq] at hcontra
    exact hcontra hray_j
  have hstep_same : ∀ j : Fin c.len, c.kingSq (c.nextIdx j) pl = c.kingSq j pl := by
    intro j
    by_cases hturn : pl = (c.pos j).turn
    · subst hturn; exact c.own_king_unchanged_of_nonKing (hno_king_move j)
    · have hopp : pl = (c.pos j).turn.opponent := by
        cases pl <;> cases h : (c.pos j).turn <;> simp_all [Player.opponent]
      rw [hopp]; exact c.opp_king_unchanged j
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    let j : Fin c.len := ⟨k, by omega⟩
    have hnext : c.nextIdx j = ⟨k + 1, hk⟩ := Fin.ext (by dsimp [nextIdx, j]; exact Nat.mod_eq_of_lt hk)
    rw [← hnext, hstep_same j]
    exact ih (by omega)

/-- 閉路全体を通じて固定された各プレイヤーの玉の位置 -/
noncomputable def kingOf (pl : Player) : Square :=
  c.kingSq ⟨0, by have := c.hlen; omega⟩ pl

theorem kingSquare_const (i : Fin c.len) (pl : Player) :
    kingSquare (c.pos i).board pl = some (c.kingOf pl) := by
  rw [c.kingSquare_eq i pl, c.kings_immobile i pl]; rfl

theorem kingOf_get (i : Fin c.len) (pl : Player) :
    ∃ p, Board.get (c.pos i).board (c.kingOf pl) = some p ∧ p.owner = pl ∧ p.kind = .king := by
  obtain ⟨p, hg, ho, hk, _⟩ := c.kingSq_spec i pl
  rw [c.kings_immobile i pl] at hg
  exact ⟨p, hg, ho, hk⟩

theorem kings_dist_ge_two (pl : Player) :
    max (((c.kingOf pl).file.val : Int) - (c.kingOf pl.opponent).file.val).natAbs
        (((c.kingOf pl).rank.val : Int) - (c.kingOf pl.opponent).rank.val).natAbs ≥ 2 :=
  c.kings_not_adj ⟨0, by have := c.hlen; omega⟩ pl

theorem king_never_moves (i : Fin c.len) {f t : Square} {pr : Bool}
    (hm : c.mv i = .move f t pr) : f ≠ c.kingOf (c.pos i).turn := by
  intro hfk
  have h1 : f = c.kingSq i (c.pos i).turn := by rwa [c.kings_immobile i]
  have h2 := c.kings_immobile (c.nextIdx i) (c.pos i).turn
  obtain ⟨kp, hgk, ho, hk, _⟩ := c.kingSq_spec i (c.pos i).turn
  have hfgk : Board.get (c.pos i).board f = some kp := by rwa [h1]
  have hgt : Board.get (c.pos (c.nextIdx i)).board t =
      some { kp with promoted := if pr then true else kp.promoted } := by
    rw [c.step_eq i, hm]; simp only [applyRawMove, hfgk]
    exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
  have hkt := c.kingSq_eq_of_mem hgt ho hk
  rw [h2, ← c.kings_immobile i, ← h1] at hkt
  exact (c.move_legal_info hm).choose_spec.2.2.1 hkt.symm

/-! ## 不動駒盤面と睨み（`stares`）の分類（補題 2.4〜2.9） -/

/-- マス `s` の内容が閉路全体で不変であるか -/
def isImmobileSq (s : Square) : Bool :=
  (List.finRange c.len).all fun i =>
    Board.get (c.pos i).board s == Board.get (c.pos ⟨0, by have := c.hlen; omega⟩).board s

/-- 不動駒のみを残した盤面 -/
def immobileBoard : Board :=
  (c.pos ⟨0, by have := c.hlen; omega⟩).board.filter fun (s, _) => c.isImmobileSq s

theorem immobileBoard_wf : BoardWF c.immobileBoard :=
  List.Pairwise.filter _ (c.valid ⟨0, by have := c.hlen; omega⟩).wf

theorem immobileBoard_get_none_of_pos_none {i : Fin c.len} {u : Square}
    (hnone : Board.get (c.pos i).board u = none) :
    Board.get c.immobileBoard u = none := by
  rw [board_get_eq_none_iff c.immobileBoard_wf]
  intro p hmem
  rw [immobileBoard, List.mem_filter] at hmem
  rcases hmem with ⟨hm0, himm⟩
  simp only [isImmobileSq, List.all_eq_true, beq_iff_eq] at himm
  have heq := himm i (List.mem_finRange i)
  have hg0 := (board_get_eq_some_iff (c.valid ⟨0, by have := c.hlen; omega⟩).wf).mpr hm0
  rw [hnone, hg0] at heq; cases heq

/-- 定義 2.3：駒 `p` がマス `s` から不動駒盤面上で相手玉を睨んでいるか -/
noncomputable def stares (p : Piece) (s : Square) : Bool :=
  pieceAttacks c.immobileBoard p s (c.kingOf p.owner.opponent)

/-- 任意の時点 `i` で相手玉に王手（利き）をかけている駒は必ず相手玉を睨んでいる -/
theorem stares_of_attacks {i : Fin c.len} {p : Piece} {s : Square}
    (hatt : pieceAttacks (c.pos i).board p s (c.kingOf p.owner.opponent) = true) :
    c.stares p s = true :=
  pieceAttacks_mono (fun _ _ h => c.immobileBoard_get_none_of_pos_none h) hatt

/-- 盤面 `pos i` で相手玉を睨んでいない駒が移動しても直接王手にはならない（補題 2.4） -/
theorem nonStaring_not_attacks {i : Fin c.len} {p : Piece} {s : Square}
    (hns : c.stares p s = false) :
    pieceAttacks (c.pos i).board p s (c.kingOf p.owner.opponent) = false := by
  cases h : pieceAttacks (c.pos i).board p s (c.kingOf p.owner.opponent) with
  | false => rfl
  | true =>
    have := c.stares_of_attacks h
    rw [hns] at this; cases this

/-- 補題 2.5：睨んでいる駒を動かす手では、他の駒による開き王手は発生しない -/
theorem staring_move_no_discovered {i : Fin c.len} {f t : Square} {pr : Bool} {mp : Piece}
    (hm : c.mv i = .move f t pr)
    (hf : Board.get (c.pos i).board f = some mp)
    (hst : c.stares mp f = true)
    {qSq : Square} {q : Piece}
    (hq_ne_t : qSq ≠ t)
    (hqget : Board.get (c.pos (c.nextIdx i)).board qSq = some q)
    (hqown : q.owner = (c.pos i).turn) :
    pieceAttacks (c.pos (c.nextIdx i)).board q qSq (c.kingOf (c.pos i).turn.opponent) = false := by
  obtain ⟨mp', hf', hown, _, _, _⟩ := c.move_legal_info hm
  rw [hf] at hf'; have := Option.some.inj hf'; subst this
  have hmp_not_att : pieceAttacks (c.pos i).board mp f (c.kingOf (c.pos i).turn.opponent) = false := by
    cases h : pieceAttacks (c.pos i).board mp f (c.kingOf (c.pos i).turn.opponent) with
    | false => rfl
    | true =>
      exfalso
      have hchk : inCheck (c.pos i) (c.pos i).turn.opponent = true := by
        unfold inCheck; rw [c.kingSquare_const i]; unfold isAttackedBy; rw [List.any_eq_true]
        exact ⟨(f, mp), board_get_mem hf, by simp [hown, Player.opponent_opponent, h]⟩
      rw [c.not_inCheck_opp i] at hchk; cases hchk
  have hex_blk : ∃ u, betweenOpen f (c.kingOf (c.pos i).turn.opponent) u ∧
      Board.get (c.pos i).board u ≠ none := by
    by_cases hex : ∃ u, betweenOpen f (c.kingOf (c.pos i).turn.opponent) u ∧
        Board.get (c.pos i).board u ≠ none
    · exact hex
    · exfalso
      have hst' : pieceAttacks c.immobileBoard mp f (c.kingOf (c.pos i).turn.opponent) = true := by
        simpa [stares, hown] using hst
      have hatt_i : pieceAttacks (c.pos i).board mp f (c.kingOf (c.pos i).turn.opponent) = true := by
        apply pieceAttacks_mono _ hst'
        intro u hub _
        cases hg : Board.get (c.pos i).board u with
        | none => rfl
        | some p => exact (hex ⟨u, hub, by simp [hg]⟩).elim
      rw [hmp_not_att] at hatt_i; cases hatt_i
  obtain ⟨u, hub, hu_occ⟩ := hex_blk
  have hu_ne_f : u ≠ f := betweenOpen_ne_left hub
  have hu_occ_next : Board.get (c.pos (c.nextIdx i)).board u ≠ none := by
    rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
    by_cases hut : u = t
    · subst hut
      rw [board_get_set_eq (boardWF_set (c.valid i).wf f none) u]; simp
    · rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hut]
      rw [board_get_set_ne (c.valid i).wf hu_ne_f none]
      exact hu_occ
  cases hqatt : pieceAttacks (c.pos (c.nextIdx i)).board q qSq (c.kingOf (c.pos i).turn.opponent) with
  | false => rfl
  | true =>
    exfalso
    have hq_ne_f : qSq ≠ f := by
      intro heq
      rw [c.step_eq i, hm] at hqget; simp only [applyRawMove, hf] at hqget
      rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hq_ne_t] at hqget
      rw [heq, board_get_set_eq (c.valid i).wf f none] at hqget; cases hqget
    have hqget_i : Board.get (c.pos i).board qSq = some q := by
      rw [c.step_eq i, hm] at hqget; simp only [applyRawMove, hf] at hqget
      rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hq_ne_t] at hqget
      rw [board_get_set_ne (c.valid i).wf hq_ne_f none] at hqget
      exact hqget
    have hq_not_i : pieceAttacks (c.pos i).board q qSq (c.kingOf (c.pos i).turn.opponent) = false := by
      cases h : pieceAttacks (c.pos i).board q qSq (c.kingOf (c.pos i).turn.opponent) with
      | false => rfl
      | true =>
        exfalso
        have hchk : inCheck (c.pos i) (c.pos i).turn.opponent = true := by
          unfold inCheck; rw [c.kingSquare_const i]; unfold isAttackedBy; rw [List.any_eq_true]
          exact ⟨(qSq, q), board_get_mem hqget_i, by simp [hqown, Player.opponent_opponent, h]⟩
        rw [c.not_inCheck_opp i] at hchk; cases hchk
    have hbet_qf : betweenOpen qSq (c.kingOf (c.pos i).turn.opponent) f := by
      by_cases hb : betweenOpen qSq (c.kingOf (c.pos i).turn.opponent) f
      · exact hb
      · exfalso
        have hatt_i : pieceAttacks (c.pos i).board q qSq (c.kingOf (c.pos i).turn.opponent) = true := by
          apply pieceAttacks_mono _ hqatt
          intro w hwb hwn
          rw [c.step_eq i, hm] at hwn; simp only [applyRawMove, hf] at hwn
          have hwt : w ≠ t := by
            intro heq; subst heq
            rw [board_get_set_eq (boardWF_set (c.valid i).wf f none) w] at hwn; cases hwn
          have hwf : w ≠ f := fun heq => hb (heq ▸ hwb)
          rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hwt] at hwn
          rw [board_get_set_ne (c.valid i).wf hwf none] at hwn
          exact hwn
        rw [hq_not_i] at hatt_i; cases hatt_i
    have hbet_qu : betweenOpen qSq (c.kingOf (c.pos i).turn.opponent) u :=
      betweenOpen_trans_left hbet_qf hub
    have hnotK := not_unprom_knight_of_betweenOpen hqatt hbet_qf
    have hu_none := pieceAttacks_clear_of_ge_two hqatt hnotK u hbet_qu
    exact hu_occ_next hu_none

/-- 補題 2.6：睨んでいる駒を動かした場合、移動先でも必ず直接王手かつ相手玉を睨んでいる -/
theorem staring_move_direct_check {i : Fin c.len} {f t : Square} {pr : Bool} {mp : Piece}
    (hm : c.mv i = .move f t pr)
    (hf : Board.get (c.pos i).board f = some mp)
    (hst : c.stares mp f = true) :
    pieceAttacks (c.pos (c.nextIdx i)).board
      { mp with promoted := if pr then true else mp.promoted } t (c.kingOf (c.pos i).turn.opponent) = true ∧
    c.stares { mp with promoted := if pr then true else mp.promoted } t = true := by
  obtain ⟨mp0, hf0, hown, _, _, _⟩ := c.move_legal_info hm
  rw [hf] at hf0; have := Option.some.inj hf0; subst this
  have hchk := c.checked (c.nextIdx i)
  rw [c.turn_next i] at hchk
  unfold inCheck at hchk
  rw [c.kingSquare_const (c.nextIdx i)] at hchk
  unfold isAttackedBy at hchk
  rw [List.any_eq_true] at hchk
  obtain ⟨⟨qSq, q⟩, hqmem, hqpred⟩ := hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Player.opponent_opponent] at hqpred
  rcases hqpred with ⟨hqown, hqatt⟩
  have hqget := (board_get_eq_some_iff (c.valid (c.nextIdx i)).wf).mpr hqmem
  by_cases hqt : qSq = t
  · subst hqt
    have hgt : Board.get (c.pos (c.nextIdx i)).board qSq =
        some { mp with promoted := if pr then true else mp.promoted } := by
      rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
      exact board_get_set_eq (boardWF_set (c.valid i).wf f none) qSq _
    rw [hgt] at hqget
    have hqeq := Option.some.inj hqget
    subst hqeq
    refine ⟨hqatt, ?_⟩
    exact c.stares_of_attacks (i := c.nextIdx i) (s := qSq) (by simpa [hown] using hqatt)
  · exfalso
    have hfalse := c.staring_move_no_discovered hm hf hst hqt hqget hqown
    rw [hfalse] at hqatt; cases hqatt

/-- 補題 2.7：駒打ちは直接王手であり、打った駒は必ず相手玉を睨んでいる（開き王手は起きない） -/
theorem drop_no_discovered {i : Fin c.len} {dk : PieceKind} {t : Square}
    (hm : c.mv i = .drop dk t)
    {qSq : Square} {q : Piece}
    (hq_ne_t : qSq ≠ t)
    (hqget : Board.get (c.pos (c.nextIdx i)).board qSq = some q)
    (hqown : q.owner = (c.pos i).turn) :
    pieceAttacks (c.pos (c.nextIdx i)).board q qSq (c.kingOf (c.pos i).turn.opponent) = false := by
  cases hqatt : pieceAttacks (c.pos (c.nextIdx i)).board q qSq (c.kingOf (c.pos i).turn.opponent) with
  | false => rfl
  | true =>
    exfalso
    have hqget_i : Board.get (c.pos i).board qSq = some q := by
      rw [c.step_eq i, hm] at hqget; simp only [applyRawMove] at hqget
      rwa [board_get_set_ne (c.valid i).wf hq_ne_t] at hqget
    have hatt_i : pieceAttacks (c.pos i).board q qSq (c.kingOf (c.pos i).turn.opponent) = true := by
      apply pieceAttacks_mono _ hqatt
      intro u _ hnone
      rw [c.step_eq i, hm] at hnone; simp only [applyRawMove] at hnone
      have hut : u ≠ t := by
        intro heq; subst heq; rw [board_get_set_eq (c.valid i).wf u] at hnone; cases hnone
      rwa [board_get_set_ne (c.valid i).wf hut] at hnone
    have hchk : inCheck (c.pos i) (c.pos i).turn.opponent = true := by
      unfold inCheck; rw [c.kingSquare_const i]; unfold isAttackedBy; rw [List.any_eq_true]
      exact ⟨(qSq, q), board_get_mem hqget_i, by simp [hqown, Player.opponent_opponent, hatt_i]⟩
    rw [c.not_inCheck_opp i] at hchk; cases hchk

theorem drop_direct_check {i : Fin c.len} {dk : PieceKind} {t : Square}
    (hm : c.mv i = .drop dk t) :
    pieceAttacks (c.pos (c.nextIdx i)).board
      { owner := (c.pos i).turn, kind := dk, promoted := false } t (c.kingOf (c.pos i).turn.opponent) = true ∧
    c.stares { owner := (c.pos i).turn, kind := dk, promoted := false } t = true := by
  have hchk := c.checked (c.nextIdx i)
  rw [c.turn_next i] at hchk
  unfold inCheck at hchk
  rw [c.kingSquare_const (c.nextIdx i)] at hchk
  unfold isAttackedBy at hchk
  rw [List.any_eq_true] at hchk
  obtain ⟨⟨qSq, q⟩, hqmem, hqpred⟩ := hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Player.opponent_opponent] at hqpred
  rcases hqpred with ⟨hqown, hqatt⟩
  have hqget := (board_get_eq_some_iff (c.valid (c.nextIdx i)).wf).mpr hqmem
  by_cases hqt : qSq = t
  · subst hqt
    have hgt : Board.get (c.pos (c.nextIdx i)).board qSq =
        some { owner := (c.pos i).turn, kind := dk, promoted := false } := by
      rw [c.step_eq i, hm]; simp only [applyRawMove]
      exact board_get_set_eq (c.valid i).wf qSq _
    rw [hgt] at hqget
    have hqeq := Option.some.inj hqget
    subst hqeq
    exact ⟨hqatt, c.stares_of_attacks (i := c.nextIdx i) (s := qSq) hqatt⟩
  · exfalso
    have hfalse := c.drop_no_discovered hm hqt hqget hqown
    rw [hfalse] at hqatt; cases hqatt

/-! ## 非睨み駒数の単調性による補題 2.8・補題 2.9・不成保存 -/

noncomputable def nonStaringCount (i : Fin c.len) : Nat :=
  (c.pos i).board.countP fun (s, p) => !c.stares p s

theorem nonStaringCount_le (i : Fin c.len) :
    c.nonStaringCount (c.nextIdx i) ≤ c.nonStaringCount i := by
  unfold nonStaringCount
  rw [c.step_eq i]
  cases hm : c.mv i with
  | move f t pr =>
    obtain ⟨mp, hf, _, hne, _, _⟩ := c.move_legal_info hm
    simp only [applyRawMove, hf]
    have hc1 := countP_set (c.valid i).wf f none (fun (s, p) => !c.stares p s)
    have hc2 := countP_set (boardWF_set (c.valid i).wf f none) t
      (some { mp with promoted := if pr then true else mp.promoted }) (fun (s, p) => !c.stares p s)
    rw [hf] at hc1
    rw [board_get_set_ne (c.valid i).wf (Ne.symm hne) none] at hc2
    cases hst : c.stares mp f with
    | true =>
      have hst' := (c.staring_move_direct_check hm hf hst).2
      dsimp only at hc1 hc2
      simp only [hst, hst', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2
      cases pr <;> cases Board.get (c.pos i).board t <;> simp at hc1 hc2 ⊢ <;> omega
    | false =>
      dsimp only at hc1 hc2
      simp only [hst, Bool.not_false, ↓reduceIte, Nat.add_zero] at hc1 hc2
      cases hst' : c.stares { mp with promoted := if pr then true else mp.promoted } t <;>
      cases ht : Board.get (c.pos i).board t with
      | none =>
        simp only [hst', ht, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2
        omega
      | some cap =>
        cases hsc : c.stares cap t <;>
        simp only [hst', ht, hsc, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2 <;>
        omega
  | drop dk t =>
    have hleg := c.legal i; rw [hm] at hleg
    have ht_none : Board.get (c.pos i).board t = none := by
      simp only [isBasicLegal] at hleg
      cases ht : Board.get (c.pos i).board t with
      | none => rfl
      | some _ =>
        by_cases h1 : dk == .king
        · simp [h1] at hleg
        · by_cases h2 : ((c.pos i).handOf (c.pos i).turn).count dk == 0
          · simp [h1, h2] at hleg
          · simp [h1, h2, ht] at hleg
    simp only [applyRawMove]
    have hc := countP_set (c.valid i).wf t
      (some { owner := (c.pos i).turn, kind := dk, promoted := false })
      (fun (s, p) => !c.stares p s)
    rw [ht_none] at hc
    have hst := (c.drop_direct_check hm).2
    simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
    omega

theorem nonStaringCount_const (i : Fin c.len) :
    c.nonStaringCount (c.nextIdx i) = c.nonStaringCount i :=
  c.cycle_const_of_le c.nonStaringCount c.nonStaringCount_le i

/-- 補題 2.8：相手玉を睨んでいない駒を、相手玉を睨む位置に移動させることはない -/
theorem nonStaring_stays_nonStaring {i : Fin c.len} {f t : Square} {pr : Bool} {mp : Piece}
    (hm : c.mv i = .move f t pr)
    (hf : Board.get (c.pos i).board f = some mp)
    (hns : c.stares mp f = false) :
    c.stares { mp with promoted := if pr then true else mp.promoted } t = false := by
  have heq := c.nonStaringCount_const i
  unfold nonStaringCount at heq
  rw [c.step_eq i, hm] at heq
  obtain ⟨mp0, hf0, _, hne, _, _⟩ := c.move_legal_info hm
  rw [hf] at hf0; have := Option.some.inj hf0; subst this
  simp only [applyRawMove, hf] at heq
  have hc1 := countP_set (c.valid i).wf f none (fun (s, p) => !c.stares p s)
  have hc2 := countP_set (boardWF_set (c.valid i).wf f none) t
    (some { mp with promoted := if pr then true else mp.promoted }) (fun (s, p) => !c.stares p s)
  rw [hf] at hc1
  rw [board_get_set_ne (c.valid i).wf (Ne.symm hne) none] at hc2
  cases hst' : c.stares { mp with promoted := if pr then true else mp.promoted } t with
  | false => rfl
  | true =>
    exfalso
    dsimp only at hc1 hc2
    simp only [hns, Bool.not_false, ↓reduceIte, Nat.add_zero] at hc1
    simp only [hst', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2
    cases pr <;> cases Board.get (c.pos i).board t <;> simp at hc2 heq <;> omega

/-- 補題 2.9：相手玉を睨んでいない駒は相手に取られない -/
theorem nonStaring_never_captured {i : Fin c.len} {f t : Square} {pr : Bool} {cap : Piece}
    (hm : c.mv i = .move f t pr)
    (ht : Board.get (c.pos i).board t = some cap) :
    c.stares cap t = true := by
  have heq := c.nonStaringCount_const i
  unfold nonStaringCount at heq
  rw [c.step_eq i, hm] at heq
  obtain ⟨mp, hf, _, hne, _, _⟩ := c.move_legal_info hm
  simp only [applyRawMove, hf] at heq
  have hc1 := countP_set (c.valid i).wf f none (fun (s, p) => !c.stares p s)
  have hc2 := countP_set (boardWF_set (c.valid i).wf f none) t
    (some { mp with promoted := if pr then true else mp.promoted }) (fun (s, p) => !c.stares p s)
  rw [hf] at hc1
  rw [board_get_set_ne (c.valid i).wf (Ne.symm hne) none, ht] at hc2
  cases hcap : c.stares cap t with
  | true => rfl
  | false =>
    exfalso
    cases hmp : c.stares mp f with
    | true =>
      have hst' := (c.staring_move_direct_check hm hf hmp).2
      simp only [hmp, hst', hcap, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2
      omega
    | false =>
      have hst' := c.nonStaring_stays_nonStaring hm hf hmp
      simp only [hmp, hst', hcap, Bool.not_false, ↓reduceIte, Nat.add_zero] at hc1 hc2
      omega

/-- 非睨み駒は閉路中で一度も成らない（成駒は取られない限り未成に戻らないため） -/
noncomputable def unpromNonStaringCount (i : Fin c.len) : Nat :=
  (c.pos i).board.countP fun (s, p) => !c.stares p s && !p.promoted

theorem nonStaring_never_promotes {i : Fin c.len} {f t : Square} {pr : Bool} {mp : Piece}
    (hm : c.mv i = .move f t pr)
    (hf : Board.get (c.pos i).board f = some mp)
    (hns : c.stares mp f = false) :
    pr = false := by
  have hdec : ∀ j : Fin c.len, c.unpromNonStaringCount (c.nextIdx j) ≤ c.unpromNonStaringCount j := by
    intro j
    unfold unpromNonStaringCount
    rw [c.step_eq j]
    cases hmj : c.mv j with
    | move f' t' pr' =>
      obtain ⟨mpj, hfj, _, hnej, _, _⟩ := c.move_legal_info hmj
      simp only [applyRawMove, hfj]
      have hc1 := countP_set (c.valid j).wf f' none (fun (s, p) => !c.stares p s && !p.promoted)
      have hc2 := countP_set (boardWF_set (c.valid j).wf f' none) t'
        (some { mpj with promoted := if pr' then true else mpj.promoted })
        (fun (s, p) => !c.stares p s && !p.promoted)
      rw [hfj] at hc1
      rw [board_get_set_ne (c.valid j).wf (Ne.symm hnej) none] at hc2
      dsimp only at hc1 hc2
      cases htj : Board.get (c.pos j).board t' with
      | none =>
        rw [htj] at hc2
        cases hst : c.stares mpj f' with
        | true =>
          have hst' := (c.staring_move_direct_check hmj hfj hst).2
          simp only [hst, hst', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2
          cases pr' <;> simp at hc1 hc2 ⊢ <;> omega
        | false =>
          have hst' := c.nonStaring_stays_nonStaring hmj hfj hst
          simp only [hst, hst', Bool.not_false, Bool.true_and, Nat.add_zero] at hc1 hc2
          cases hmp_p : mpj.promoted <;> cases pr' <;> simp [hmp_p] at hc1 hc2 ⊢ <;> omega
      | some cap =>
        have hsc := c.nonStaring_never_captured hmj htj
        rw [htj] at hc2
        simp only [hsc, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2
        cases hst : c.stares mpj f' with
        | true =>
          have hst' := (c.staring_move_direct_check hmj hfj hst).2
          simp only [hst, hst', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2
          cases pr' <;> simp at hc1 hc2 ⊢ <;> omega
        | false =>
          have hst' := c.nonStaring_stays_nonStaring hmj hfj hst
          simp only [hst, hst', Bool.not_false, Bool.true_and, Nat.add_zero] at hc1 hc2
          cases hmp_p : mpj.promoted <;> cases pr' <;> simp [hmp_p] at hc1 hc2 ⊢ <;> omega
    | drop dkj t' =>
      have hleg := c.legal j; rw [hmj] at hleg
      have ht_none : Board.get (c.pos j).board t' = none := by
        simp only [isBasicLegal] at hleg
        cases ht : Board.get (c.pos j).board t' with
        | none => rfl
        | some _ =>
          by_cases h1 : dkj == .king
          · simp [h1] at hleg
          · by_cases h2 : ((c.pos j).handOf (c.pos j).turn).count dkj == 0
            · simp [h1, h2] at hleg
            · simp [h1, h2, ht] at hleg
      simp only [applyRawMove]
      have hc := countP_set (c.valid j).wf t'
        (some { owner := (c.pos j).turn, kind := dkj, promoted := false })
        (fun (s, p) => !c.stares p s && !p.promoted)
      rw [ht_none] at hc
      have hst := (c.drop_direct_check hmj).2
      simp only [hst, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
      omega
  have heq := c.cycle_const_of_le c.unpromNonStaringCount hdec i
  cases pr with
  | false => rfl
  | true =>
    exfalso
    have hleg := c.legal i; rw [hm] at hleg
    have hmp_unprom : mp.promoted = false := by
      cases hp : mp.promoted with
      | false => rfl
      | true =>
        simp only [isBasicLegal, hf] at hleg
        obtain ⟨mp0, hf0, hown, _, _, hatt⟩ := c.move_legal_info hm
        rw [hf] at hf0; have := Option.some.inj hf0; subst this
        cases ht : Board.get (c.pos i).board t <;> simp [hown, ht, hatt, hp] at hleg
    unfold unpromNonStaringCount at heq
    rw [c.step_eq i, hm] at heq
    obtain ⟨mp0, hf0, _, hne, _, _⟩ := c.move_legal_info hm
    rw [hf] at hf0; have := Option.some.inj hf0; subst this
    simp only [applyRawMove, hf] at heq
    have hc1 := countP_set (c.valid i).wf f none (fun (s, p) => !c.stares p s && !p.promoted)
    have hc2 := countP_set (boardWF_set (c.valid i).wf f none) t
      (some { mp with promoted := true })
      (fun (s, p) => !c.stares p s && !p.promoted)
    rw [hf] at hc1
    rw [board_get_set_ne (c.valid i).wf (Ne.symm hne) none] at hc2
    dsimp only at hc1 hc2
    have hst' := c.nonStaring_stays_nonStaring hm hf hns
    simp only [↓reduceIte] at hst' heq
    simp only [hns, hmp_unprom, Bool.not_false, Bool.and_self, ↓reduceIte, Nat.add_zero] at hc1
    simp only [hst', Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2
    cases ht : Board.get (c.pos i).board t with
    | none =>
      rw [ht] at hc2; simp only [Nat.add_zero] at hc2; omega
    | some cap =>
      have hsc := c.nonStaring_never_captured hm ht
      rw [ht] at hc2; simp only [hsc, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2; omega

/-! ## 王手駒の一意性（両王手は絶対に起きない） -/

/-- 非睨み駒の移動は開き王手であり、王手駒は `f` の背後の直線上に一意に定まる -/
theorem nonStaring_move_unique_checker {i : Fin c.len} {f t : Square} {pr : Bool} {mp : Piece}
    (hm : c.mv i = .move f t pr)
    (hf : Board.get (c.pos i).board f = some mp)
    (hns : c.stares mp f = false) :
    ∃ qSq q,
      Board.get (c.pos (c.nextIdx i)).board qSq = some q ∧
      q.owner = (c.pos i).turn ∧
      pieceAttacks (c.pos (c.nextIdx i)).board q qSq (c.kingOf (c.pos i).turn.opponent) = true ∧
      betweenOpen qSq (c.kingOf (c.pos i).turn.opponent) f ∧
      qSq ≠ t ∧ qSq ≠ f ∧
      Board.get (c.pos i).board qSq = some q ∧
      (∀ s p, Board.get (c.pos (c.nextIdx i)).board s = some p →
        p.owner = (c.pos i).turn →
        pieceAttacks (c.pos (c.nextIdx i)).board p s (c.kingOf (c.pos i).turn.opponent) = true →
        s = qSq) := by
  obtain ⟨mp0, hf0, hown, _, _, _⟩ := c.move_legal_info hm
  rw [hf] at hf0; have := Option.some.inj hf0; subst this
  have hpr := c.nonStaring_never_promotes hm hf hns
  subst hpr
  have hns_t : c.stares mp t = false := by simpa using c.nonStaring_stays_nonStaring hm hf hns
  have hall_bet : ∀ s p, Board.get (c.pos (c.nextIdx i)).board s = some p →
      p.owner = (c.pos i).turn →
      pieceAttacks (c.pos (c.nextIdx i)).board p s (c.kingOf (c.pos i).turn.opponent) = true →
      s ≠ t ∧ s ≠ f ∧ Board.get (c.pos i).board s = some p ∧
      betweenOpen s (c.kingOf (c.pos i).turn.opponent) f := by
    intro s p hsg hpo hpatt
    have hs_ne_t : s ≠ t := by
      intro heq; subst heq
      have hgt : Board.get (c.pos (c.nextIdx i)).board s = some mp := by
        rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
        exact board_get_set_eq (boardWF_set (c.valid i).wf f none) s _
      rw [hgt] at hsg; have := Option.some.inj hsg; subst this
      have hst_true : c.stares mp s = true :=
        c.stares_of_attacks (i := c.nextIdx i) (p := mp) (s := s) (by simpa [hown] using hpatt)
      rw [hns_t] at hst_true; cases hst_true
    have hs_ne_f : s ≠ f := by
      intro heq
      rw [c.step_eq i, hm] at hsg; simp only [applyRawMove, hf] at hsg
      rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hs_ne_t] at hsg
      rw [heq, board_get_set_eq (c.valid i).wf f none] at hsg; cases hsg
    have hsg_i : Board.get (c.pos i).board s = some p := by
      rw [c.step_eq i, hm] at hsg; simp only [applyRawMove, hf] at hsg
      rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hs_ne_t] at hsg
      rw [board_get_set_ne (c.valid i).wf hs_ne_f none] at hsg
      exact hsg
    have hnot_i : pieceAttacks (c.pos i).board p s (c.kingOf (c.pos i).turn.opponent) = false := by
      cases h : pieceAttacks (c.pos i).board p s (c.kingOf (c.pos i).turn.opponent) with
      | false => rfl
      | true =>
        exfalso
        have hchk : inCheck (c.pos i) (c.pos i).turn.opponent = true := by
          unfold inCheck; rw [c.kingSquare_const i]; unfold isAttackedBy; rw [List.any_eq_true]
          exact ⟨(s, p), board_get_mem hsg_i, by simp [hpo, Player.opponent_opponent, h]⟩
        rw [c.not_inCheck_opp i] at hchk; cases hchk
    have hbet : betweenOpen s (c.kingOf (c.pos i).turn.opponent) f := by
      by_cases hb : betweenOpen s (c.kingOf (c.pos i).turn.opponent) f
      · exact hb
      · exfalso
        have hatt_i : pieceAttacks (c.pos i).board p s (c.kingOf (c.pos i).turn.opponent) = true := by
          apply pieceAttacks_mono _ hpatt
          intro u hub hun
          rw [c.step_eq i, hm] at hun; simp only [applyRawMove, hf] at hun
          have hut : u ≠ t := by
            intro heq; subst heq
            rw [board_get_set_eq (boardWF_set (c.valid i).wf f none) u] at hun; cases hun
          have huf : u ≠ f := fun heq => hb (heq ▸ hub)
          rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hut] at hun
          rw [board_get_set_ne (c.valid i).wf huf none] at hun
          exact hun
        rw [hnot_i] at hatt_i; cases hatt_i
    exact ⟨hs_ne_t, hs_ne_f, hsg_i, hbet⟩
  have hchk := c.checked (c.nextIdx i)
  rw [c.turn_next i] at hchk; unfold inCheck at hchk
  rw [c.kingSquare_const (c.nextIdx i)] at hchk
  unfold isAttackedBy at hchk; rw [List.any_eq_true] at hchk
  obtain ⟨⟨qSq, q⟩, hqmem, hqpred⟩ := hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Player.opponent_opponent] at hqpred
  rcases hqpred with ⟨hqown, hqatt⟩
  have hqget := (board_get_eq_some_iff (c.valid (c.nextIdx i)).wf).mpr hqmem
  obtain ⟨hqt, hqf, hqgi, hqbet⟩ := hall_bet qSq q hqget hqown hqatt
  refine ⟨qSq, q, hqget, hqown, hqatt, hqbet, hqt, hqf, hqgi, ?_⟩
  intro s p hsg hpo hpatt
  obtain ⟨_, _, _, hsbet⟩ := hall_bet s p hsg hpo hpatt
  by_cases heq : s = qSq
  · exact heq
  · exfalso
    obtain ⟨hr1, hr2, hdf, hdr⟩ := same_ray_of_betweenOpen hsbet hqbet
    have hnotK_p := not_unprom_knight_of_betweenOpen hpatt hsbet
    have hnotK_q := not_unprom_knight_of_betweenOpen hqatt hqbet
    exact betweenOpen_of_same_ray
      (fun h => by have := pieceAttacks_clear_of_ge_two hpatt hnotK_p qSq h; rw [hqget] at this; cases this)
      (fun h => by have := pieceAttacks_clear_of_ge_two hqatt hnotK_q s h; rw [hsg] at this; cases this)
      heq hr1 hr2 ⟨hdf, hdr⟩

/-- 閉路のすべての時点 `i` で、手番玉に王手をかけている相手駒のマスはただ1つに定まる -/
theorem exists_unique_checker (i : Fin c.len) :
    ∃ qSq q,
      Board.get (c.pos i).board qSq = some q ∧
      q.owner = (c.pos i).turn.opponent ∧
      pieceAttacks (c.pos i).board q qSq (c.kingOf (c.pos i).turn) = true ∧
      (∀ s p, Board.get (c.pos i).board s = some p →
        p.owner = (c.pos i).turn.opponent →
        pieceAttacks (c.pos i).board p s (c.kingOf (c.pos i).turn) = true →
        s = qSq) := by
  let j := c.prevIdx i
  have hni : c.nextIdx j = i := c.nextIdx_prevIdx i
  have htj : (c.pos j).turn = (c.pos i).turn.opponent := c.turn_prev i
  have htj_opp : (c.pos j).turn.opponent = (c.pos i).turn := by
    rw [htj, Player.opponent_opponent]
  cases hm : c.mv j with
  | drop dk t =>
    obtain ⟨hatt, _⟩ := c.drop_direct_check hm
    have hgt : Board.get (c.pos i).board t =
        some { owner := (c.pos j).turn, kind := dk, promoted := false } := by
      rw [← hni, c.step_eq j, hm]; simp only [applyRawMove]
      exact board_get_set_eq (c.valid j).wf t _
    refine ⟨t, { owner := (c.pos j).turn, kind := dk, promoted := false },
      hgt, htj, by simpa [hni, htj_opp] using hatt, ?_⟩
    intro s p hsg hpo hpatt
    by_cases hst : s = t
    · exact hst
    · exfalso
      have hfalse := c.drop_no_discovered hm hst (by rwa [hni]) (by rwa [htj])
      rw [hni, htj_opp] at hfalse
      rw [hfalse] at hpatt; cases hpatt
  | move f t pr =>
    obtain ⟨mp, hf, hown, _, _, _⟩ := c.move_legal_info hm
    cases hst : c.stares mp f with
    | true =>
      obtain ⟨hatt, _⟩ := c.staring_move_direct_check hm hf hst
      have hgt : Board.get (c.pos i).board t =
          some { mp with promoted := if pr then true else mp.promoted } := by
        rw [← hni, c.step_eq j, hm]; simp only [applyRawMove, hf]
        exact board_get_set_eq (boardWF_set (c.valid j).wf f none) t _
      refine ⟨t, { mp with promoted := if pr then true else mp.promoted },
        hgt, by simpa [hown] using htj, by simpa [hni, htj_opp] using hatt, ?_⟩
      intro s p hsg hpo hpatt
      by_cases hst_sq : s = t
      · exact hst_sq
      · exfalso
        have hfalse := c.staring_move_no_discovered hm hf hst hst_sq (by rwa [hni]) (by rwa [htj])
        rw [hni, htj_opp] at hfalse
        rw [hfalse] at hpatt; cases hpatt
    | false =>
      obtain ⟨qSq, q, hqg, hqo, hqa, _, _, _, _, huniq⟩ := c.nonStaring_move_unique_checker hm hf hst
      rw [hni] at hqg hqa
      rw [htj_opp] at hqa
      refine ⟨qSq, q, hqg, by rwa [← htj], hqa, ?_⟩
      intro s p hsg hpo hpatt
      exact huniq s p (by rwa [hni]) (by rwa [htj]) (by rwa [hni, htj_opp])

/-- 時点 `i` で王手をかけている一意な相手駒のマス -/
noncomputable def chkSq (i : Fin c.len) : Square :=
  Classical.choose (c.exists_unique_checker i)

theorem chkSq_spec (i : Fin c.len) :
    ∃ q, Board.get (c.pos i).board (c.chkSq i) = some q ∧
      q.owner = (c.pos i).turn.opponent ∧
      pieceAttacks (c.pos i).board q (c.chkSq i) (c.kingOf (c.pos i).turn) = true ∧
      (∀ s p, Board.get (c.pos i).board s = some p →
        p.owner = (c.pos i).turn.opponent →
        pieceAttacks (c.pos i).board p s (c.kingOf (c.pos i).turn) = true →
        s = c.chkSq i) :=
  Classical.choose_spec (c.exists_unique_checker i)

theorem chkSq_unique {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (ho : p.owner = (c.pos i).turn.opponent)
    (ha : pieceAttacks (c.pos i).board p s (c.kingOf (c.pos i).turn) = true) :
    s = c.chkSq i :=
  (c.chkSq_spec i).choose_spec.2.2.2 s p hs ho ha

end MutualCheckCycle
end MutualCheck
