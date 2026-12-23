import MutualCheck.Cycle

namespace MutualCheck

open ShogiRules

/-!
# 幾何的不変量と双方開き王手の存在（第3章・第4章）

1. 最小限の厳密有理数 `RatQ` と盤面総和 `sumBoardQ`。
2. `isMovableNonStaring`：閉路中で実際に動く非睨み駒の純粋述語（駒ID追跡不要）。
3. **命題 3.3** (`disc_has_staring_slider_behind`)：動く非睨み駒の背後には常に味方睨み飛び駒が存在する。
4. **系 3.4** (`move_dest_resolves_check`)：王手回避着手の移動先は王手駒のマスか合駒マス。
5. **命題 3.5・3.6** (`disc_not_on_king_line`, `chkSq_not_on_king_line`)：
   動く非睨み駒も王手駒も両玉を結ぶ直線 `KL` 上には存在しない。
6. **命題 3.8** (`discHCount_const`)：直線 `KL` で分けられた各開半平面 `H` において、
   `#(H 内の動く非睨み駒) + [chkSq ∈ H]` は閉路全体で完全に不変である。
7. **命題 4.1** (`both_sides_have_discovered_check`)：
   厳密な有理余接スコア `cotScore` を用いた単調性論法により、先後双方が動く非睨み駒を持つことを証明する。
-/

/-! ## 最小限の厳密有理数 `RatQ`（Mathlib 不使用） -/

structure RatQ where
  num : Int
  den : Int
  den_pos : den > 0

namespace RatQ

def zero : RatQ := ⟨0, 1, by omega⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def le (a b : RatQ) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : RatQ) : Prop := a.num * b.den < b.num * a.den
def eqv (a b : RatQ) : Prop := a.num * b.den = b.num * a.den

theorem eqv_refl (a : RatQ) : eqv a a := rfl
theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  dsimp only [eqv] at h1 h2 ⊢
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  have hbne : b.den ≠ 0 := by have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hbne hmul

theorem le_refl (a : RatQ) : le a a := Int.le_refl _
theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b := Int.le_of_eq h
theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b := Int.le_of_lt h
theorem lt_irrefl (a : RatQ) : ¬ lt a a := by dsimp only [lt]; omega

theorem le_trans {a b c : RatQ} (h1 : le a b) (h2 : le b c) : le a c := by
  dsimp only [le] at h1 h2 ⊢
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
  have hchain : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ ≤ (b.num * a.den) * c.den := h1'
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ ≤ (c.num * b.den) * a.den := h2'
      _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.le_of_mul_le_mul_right hchain b.den_pos

theorem lt_of_le_of_lt {a b c : RatQ} (h1 : le a b) (h2 : lt b c) : lt a c := by
  dsimp only [le, lt] at h1 h2 ⊢
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
  have h2' := Int.mul_lt_mul_of_pos_right h2 a.den_pos
  have hchain : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ ≤ (b.num * a.den) * c.den := h1'
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ < (c.num * b.den) * a.den := h2'
      _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.lt_of_mul_lt_mul_right hchain (Int.le_of_lt b.den_pos)

theorem lt_of_lt_of_le {a b c : RatQ} (h1 : lt a b) (h2 : le b c) : lt a c := by
  dsimp only [le, lt] at h1 h2 ⊢
  have h1' := Int.mul_lt_mul_of_pos_right h1 c.den_pos
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
  have hchain : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ < (b.num * a.den) * c.den := h1'
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ ≤ (c.num * b.den) * a.den := h2'
      _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.lt_of_mul_lt_mul_right hchain (Int.le_of_lt b.den_pos)

theorem add_zero_eqv (a : RatQ) : eqv (add a zero) a := by
  dsimp only [eqv, add, zero]; simp

theorem add_comm_eqv (a b : RatQ) : eqv (add a b) (add b a) := by
  dsimp only [eqv, add]
  rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]

theorem add_assoc_eqv (a b c : RatQ) : eqv (add (add a b) c) (add a (add b c)) := by
  dsimp only [eqv, add]
  have hden : (a.den * b.den) * c.den = a.den * (b.den * c.den) := Int.mul_assoc _ _ _
  rw [hden]
  have hnum : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
              a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · exact Int.mul_assoc _ _ _
    · congr 1
      · rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      · rw [Int.mul_comm a.den b.den, ← Int.mul_assoc]
  rw [hnum]

theorem add_eqv_add {a1 a2 b1 b2 : RatQ} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  dsimp only [eqv, add] at ha hb ⊢
  have h1 : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
    calc (a1.num * b1.den) * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by
          simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm b1.den a2.den]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = (a2.num * b2.den) * (a1.den * b1.den) := by
          simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den]
  have h2 : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
    calc (b1.num * a1.den) * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by
          simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm a1.den (a2.den * b2.den)]
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm a2.den b2.den, Int.mul_comm a2.den a1.den]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = (b2.num * a2.den) * (a1.den * b1.den) := by
          simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm b1.den (a1.den * a2.den)]
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm a1.den a2.den]
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem add_le_add_left {a b : RatQ} (c : RatQ) (h : le a b) : le (add c a) (add c b) := by
  dsimp only [le, add] at h ⊢
  have hc : (c.num * a.den) * (c.den * b.den) = (c.num * b.den) * (c.den * a.den) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm a.den c.den, Int.mul_comm a.den b.den]
    rw [Int.mul_left_comm b.den c.den]
  have hab : (a.num * c.den) * (c.den * b.den) ≤ (b.num * c.den) * (c.den * a.den) := by
    have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos))
    have hl : (a.num * c.den) * (c.den * b.den) = (a.num * b.den) * (c.den * c.den) := by
      simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm c.den b.den, Int.mul_left_comm c.den b.den]
    have hr : (b.num * c.den) * (c.den * a.den) = (b.num * a.den) * (c.den * c.den) := by
      simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm c.den a.den, Int.mul_left_comm c.den a.den]
    rw [hl, hr]; exact hmul
  rw [Int.add_mul, Int.add_mul]; omega

theorem add_lt_add_left {a b : RatQ} (c : RatQ) (h : lt a b) : lt (add c a) (add c b) := by
  dsimp only [lt, add] at h ⊢
  have hc : (c.num * a.den) * (c.den * b.den) = (c.num * b.den) * (c.den * a.den) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm a.den c.den, Int.mul_comm a.den b.den]
    rw [Int.mul_left_comm b.den c.den]
  have hab : (a.num * c.den) * (c.den * b.den) < (b.num * c.den) * (c.den * a.den) := by
    have hmul := Int.mul_lt_mul_of_pos_right h (Int.mul_pos c.den_pos c.den_pos)
    have hl : (a.num * c.den) * (c.den * b.den) = (a.num * b.den) * (c.den * c.den) := by
      simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm c.den b.den, Int.mul_left_comm c.den b.den]
    have hr : (b.num * c.den) * (c.den * a.den) = (b.num * a.den) * (c.den * c.den) := by
      simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm c.den a.den, Int.mul_left_comm c.den a.den]
    rw [hl, hr]; exact hmul
  rw [Int.add_mul, Int.add_mul]; omega

theorem le_of_add_le_add_right {a b c : RatQ} (h : le (add a c) (add b c)) : le a b := by
  dsimp only [le, add] at h ⊢
  rw [Int.add_mul, Int.add_mul] at h
  have hc : (c.num * a.den) * (b.den * c.den) = (c.num * b.den) * (a.den * c.den) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm a.den b.den]
  have hab : (a.num * c.den) * (b.den * c.den) ≤ (b.num * c.den) * (a.den * c.den) := by omega
  have hl : (a.num * c.den) * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm c.den b.den]
  have hr : (b.num * c.den) * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm c.den a.den]
  rw [hl, hr] at hab
  exact Int.le_of_mul_le_mul_right hab (Int.mul_pos c.den_pos c.den_pos)

theorem lt_of_add_lt_add_right {a b c : RatQ} (h : lt (add a c) (add b c)) : lt a b := by
  dsimp only [lt, add] at h ⊢
  rw [Int.add_mul, Int.add_mul] at h
  have hc : (c.num * a.den) * (b.den * c.den) = (c.num * b.den) * (a.den * c.den) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm a.den b.den]
  have hab : (a.num * c.den) * (b.den * c.den) < (b.num * c.den) * (a.den * c.den) := by omega
  have hl : (a.num * c.den) * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm c.den b.den]
  have hr : (b.num * c.den) * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm c.den a.den]
  rw [hl, hr] at hab
  exact Int.lt_of_mul_lt_mul_right hab (Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos))

end RatQ

/-- 盤面上の `RatQ` 総和 -/
def sumBoardQ (f : Square × Piece → RatQ) : Board → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add (f x) (sumBoardQ f xs)

theorem sumBoardQ_set_eqv {b : Board} (hwf : BoardWF b) (s : Square) (v : Option Piece)
    (f : Square × Piece → RatQ) :
    RatQ.eqv
      (RatQ.add (sumBoardQ f (Board.set b s v))
        (match Board.get b s with | some p => f (s, p) | none => RatQ.zero))
      (RatQ.add (sumBoardQ f b)
        (match v with | some p => f (s, p) | none => RatQ.zero)) := by
  induction b with
  | nil =>
    cases v with
    | none => simp [Board.set, Board.get, sumBoardQ]; exact RatQ.eqv_refl _
    | some p =>
      simp only [Board.set, Board.get, sumBoardQ]
      exact RatQ.eqv_trans
        (RatQ.add_eqv_add (RatQ.add_zero_eqv _) (RatQ.eqv_refl _))
        (RatQ.eqv_trans (RatQ.add_zero_eqv _)
          (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_comm_eqv _ _) (RatQ.add_zero_eqv _))))
  | cons hd tl ih =>
    rcases hd with ⟨sq, p⟩
    have hwf_tl : BoardWF tl := (List.pairwise_cons.mp hwf).2
    have hhd_lt : ∀ x ∈ tl, sq.toNat < x.1.toNat := (List.pairwise_cons.mp hwf).1
    by_cases heq : s == sq
    · have hsq : sq = s := (eq_of_beq heq).symm
      subst hsq
      simp only [Board.set, Board.get, beq_self_eq_true, ↓reduceIte, sumBoardQ]
      cases v with
      | none =>
        exact RatQ.eqv_trans (RatQ.add_comm_eqv _ _)
          (RatQ.eqv_symm (RatQ.add_zero_eqv _))
      | some vp =>
        simp only [sumBoardQ]
        have h1 : RatQ.eqv (RatQ.add (RatQ.add (f (sq, vp)) (sumBoardQ f tl)) (f (sq, p)))
                           (RatQ.add (f (sq, vp)) (RatQ.add (sumBoardQ f tl) (f (sq, p)))) :=
          RatQ.add_assoc_eqv _ _ _
        have h2 : RatQ.eqv (RatQ.add (f (sq, vp)) (RatQ.add (sumBoardQ f tl) (f (sq, p))))
                           (RatQ.add (RatQ.add (sumBoardQ f tl) (f (sq, p))) (f (sq, vp))) :=
          RatQ.add_comm_eqv _ _
        have h3 : RatQ.eqv (RatQ.add (RatQ.add (sumBoardQ f tl) (f (sq, p))) (f (sq, vp)))
                           (RatQ.add (RatQ.add (f (sq, p)) (sumBoardQ f tl)) (f (sq, vp))) :=
          RatQ.add_eqv_add (RatQ.add_comm_eqv _ _) (RatQ.eqv_refl _)
        exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)
    · have heq_f : (s == sq) = false := Bool.eq_false_iff.mpr heq
      by_cases hlt : s.toNat < sq.toNat
      · simp only [Board.set, Board.get, heq_f, Bool.false_eq_true, ↓reduceIte, hlt]
        cases v with
        | none => exact RatQ.eqv_refl _
        | some vp =>
          simp only [sumBoardQ]
          exact RatQ.eqv_trans (RatQ.add_zero_eqv _) (RatQ.add_comm_eqv _ _)
      · simp only [Board.set, Board.get, heq_f, Bool.false_eq_true, ↓reduceIte, hlt]
        have hrec := ih hwf_tl
        exact RatQ.eqv_trans (RatQ.add_assoc_eqv _ _ _)
          (RatQ.eqv_trans (RatQ.add_eqv_add (RatQ.eqv_refl _) hrec)
            (RatQ.eqv_symm (RatQ.add_assoc_eqv _ _ _)))

/-! ## 汎用補助定理（最小偽探索・8方向スケーリング・共線3分法・外積反転） -/

private theorem nat_first_false (P : Nat → Prop) [DecidablePred P] (h0 : P 0) :
    ∀ n, (∀ r ≤ n, P r) ∨ (∃ m < n, (∀ r ≤ m, P r) ∧ ¬ P (m + 1))
  | 0 => Or.inl (fun r hr => (Nat.le_zero.mp hr) ▸ h0)
  | n + 1 =>
    match nat_first_false P h0 n with
    | Or.inr ⟨m, hm, hall, hnm⟩ => Or.inr ⟨m, by omega, hall, hnm⟩
    | Or.inl hall =>
      if h : P (n + 1) then
        Or.inl (fun r hr => if hr' : r ≤ n then hall r hr' else
          (show r = n + 1 by omega) ▸ h)
      else
        Or.inr ⟨n, Nat.lt_succ_self n, hall, h⟩

/-- 8方向ベクトル `(dx, dy)` は `max(|dx|, |dy|) * (sign dx, sign dy)` に一致する -/
theorem ray_diff_eq_steps_mul_sign {dx dy : Int}
    (hray : dx = 0 ∨ dy = 0 ∨ dx.natAbs = dy.natAbs) :
    dx = ((max dx.natAbs dy.natAbs : Nat) : Int) * signInt dx ∧
    dy = ((max dx.natAbs dy.natAbs : Nat) : Int) * signInt dy := by
  constructor
  · rcases signInt_cases dx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
  · rcases signInt_cases dy with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega

/-- 2点 `A, B` を入れ替えたときの外積の符号反転恒等式 -/
theorem cross_flip (af ar bf br xf xr : Int) :
    (af - bf) * (xr - br) - (ar - br) * (xf - bf) =
    -((bf - af) * (xr - ar) - (br - ar) * (xf - af)) := by
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
      Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have c1 : af * br = br * af := Int.mul_comm _ _
  have c2 : bf * ar = ar * bf := Int.mul_comm _ _
  have c3 : af * ar = ar * af := Int.mul_comm _ _
  have c4 : bf * br = br * bf := Int.mul_comm _ _
  omega

/-- 純粋整数版の8方向共線1次元座標抽出 -/
private theorem collinear_coord_int (sf sr : Int) (m S : Nat) (hm1 : 1 ≤ m) (_hmlt : m < S)
    (hsf : sf = 1 ∨ sf = -1 ∨ sf = 0) (hsr : sr = 1 ∨ sr = -1 ∨ sr = 0)
    (hne : ¬(sf = 0 ∧ sr = 0))
    (dx dy : Int)
    (hcol : dx * ((m : Int) * sr) = dy * ((m : Int) * sf))
    (h0 : dx ≠ 0 ∨ dy ≠ 0)
    (hm_ne : dx ≠ (m : Int) * sf ∨ dy ≠ (m : Int) * sr)
    (hS_ne : dx ≠ (S : Int) * sf ∨ dy ≠ (S : Int) * sr) :
    ∃ t : Int, dx = t * sf ∧ dy = t * sr ∧ (t < 0 ∨ (1 ≤ t ∧ t < S) ∨ t > S) := by
  have hm_nz : (m : Int) ≠ 0 := by omega
  have hlin : dx * sr = dy * sf := by
    have hmul : (m : Int) * (dx * sr) = (m : Int) * (dy * sf) := by
      calc (m : Int) * (dx * sr) = dx * ((m : Int) * sr) := by
            rw [← Int.mul_assoc, Int.mul_comm (m : Int) dx, Int.mul_assoc]
        _ = dy * ((m : Int) * sf) := hcol
        _ = (m : Int) * (dy * sf) := by
            rw [← Int.mul_assoc, Int.mul_comm dy (m : Int), Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_left hm_nz hmul
  rcases hsf with rfl | rfl | rfl <;> rcases hsr with rfl | rfl | rfl
  · exact ⟨dx, by omega, by omega, by omega⟩
  · exact ⟨dx, by omega, by omega, by omega⟩
  · exact ⟨dx, by omega, by omega, by omega⟩
  · exact ⟨-dx, by omega, by omega, by omega⟩
  · exact ⟨-dx, by omega, by omega, by omega⟩
  · exact ⟨-dx, by omega, by omega, by omega⟩
  · exact ⟨dy, by omega, by omega, by omega⟩
  · exact ⟨-dy, by omega, by omega, by omega⟩
  · exact (hne ⟨rfl, rfl⟩).elim

/-- 8方向線分 `(k, q)` 上の点 `s` と共線な点 `x ∉ {k, s, q}` の1次元3分法（命題 3.5・3.6 の核心） -/
theorem collinear_trichotomy {k s q x : Square}
    (hbet : betweenOpen q k s)
    (hcol : ((x.file.val : Int) - k.file.val) * ((s.rank.val : Int) - k.rank.val) =
            ((x.rank.val : Int) - k.rank.val) * ((s.file.val : Int) - k.file.val))
    (hxk : x ≠ k) (hxs : x ≠ s) (hxq : x ≠ q) :
    betweenOpen s x k ∨ betweenOpen q k x ∨ betweenOpen s x q := by
  rcases betweenOpen_symm hbet with ⟨hray, m, hm1, hmlt, hsf_e, hsr_e⟩
  let sf := signInt ((q.file.val : Int) - k.file.val)
  let sr := signInt ((q.rank.val : Int) - k.rank.val)
  let S := max (((q.file.val : Int) - k.file.val).natAbs) (((q.rank.val : Int) - k.rank.val).natAbs)
  have hsf : sf = 1 ∨ sf = -1 ∨ sf = 0 := by
    rcases signInt_cases ((q.file.val : Int) - k.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [sf, h]
  have hsr : sr = 1 ∨ sr = -1 ∨ sr = 0 := by
    rcases signInt_cases ((q.rank.val : Int) - k.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [sr, h]
  have hne : ¬(sf = 0 ∧ sr = 0) := by
    rintro ⟨h1, h2⟩
    have h1' := (signInt_eq_zero_iff _).mp h1
    have h2' := (signInt_eq_zero_iff _).mp h2
    omega
  obtain ⟨hqf_S, hqr_S⟩ := ray_diff_eq_steps_mul_sign hray
  have hsf_d : (s.file.val : Int) - k.file.val = (m : Int) * sf := by dsimp [sf]; omega
  have hsr_d : (s.rank.val : Int) - k.rank.val = (m : Int) * sr := by dsimp [sr]; omega
  rw [hsf_d, hsr_d] at hcol
  have h0 : (x.file.val : Int) - k.file.val ≠ 0 ∨ (x.rank.val : Int) - k.rank.val ≠ 0 := by
    have := square_ne_iff.mp hxk; omega
  have hm_ne : (x.file.val : Int) - k.file.val ≠ (m : Int) * sf ∨
               (x.rank.val : Int) - k.rank.val ≠ (m : Int) * sr := by
    have := square_ne_iff.mp hxs; omega
  have hS_ne : (x.file.val : Int) - k.file.val ≠ (S : Int) * sf ∨
               (x.rank.val : Int) - k.rank.val ≠ (S : Int) * sr := by
    have h1 : (S : Int) * sf = (q.file.val : Int) - k.file.val := hqf_S.symm
    have h2 : (S : Int) * sr = (q.rank.val : Int) - k.rank.val := hqr_S.symm
    rw [h1, h2]
    have := square_ne_iff.mp hxq; omega
  obtain ⟨t, htf, htr, htri⟩ :=
    collinear_coord_int sf sr m S hm1 hmlt hsf hsr hne _ _ hcol h0 hm_ne hS_ne
  -- 各ケースで 8方向条件と座標を直ちに確認
  have hxs_f : (x.file.val : Int) - s.file.val = (t - m) * sf := by
    rw [Int.sub_mul]; omega
  have hxs_r : (x.rank.val : Int) - s.rank.val = (t - m) * sr := by
    rw [Int.sub_mul]; omega
  have hray_sx : (x.file.val : Int) - s.file.val = 0 ∨ (x.rank.val : Int) - s.rank.val = 0 ∨
      ((x.file.val : Int) - s.file.val).natAbs = ((x.rank.val : Int) - s.rank.val).natAbs := by
    rw [hxs_f, hxs_r]
    rcases hsf with h1 | h1 | h1 <;> rcases hsr with h2 | h2 | h2 <;> rw [h1, h2] <;> omega
  rcases htri with ht0 | ⟨ht1, htS⟩ | htS
  · -- t < 0: s -> x の向きは (-sf, -sr)、距離は (m - t) > m、k は s から距離 m
    left
    have hsign_f : signInt ((x.file.val : Int) - s.file.val) = -sf := by
      rw [hxs_f]
      rcases hsf with h1 | h1 | h1 <;> rw [h1] <;>
      (rcases signInt_cases _ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega)
    have hsign_r : signInt ((x.rank.val : Int) - s.rank.val) = -sr := by
      rw [hxs_r]
      rcases hsr with h2 | h2 | h2 <;> rw [h2] <;>
      (rcases signInt_cases _ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega)
    have hmax_sx : max (((x.file.val : Int) - s.file.val).natAbs)
                       (((x.rank.val : Int) - s.rank.val).natAbs) = (m - t).toNat := by
      rw [hxs_f, hxs_r]
      rcases hsf with h1 | h1 | h1 <;> rcases hsr with h2 | h2 | h2 <;>
      (try exact (hne ⟨h1, h2⟩).elim) <;> rw [h1, h2] <;> omega
    refine ⟨hray_sx, m, hm1, by rw [hmax_sx]; omega, ?_, ?_⟩
    · rw [hsign_f, Int.mul_neg]; omega
    · rw [hsign_r, Int.mul_neg]; omega
  · -- 1 ≤ t < S: k -> q 上の距離 t の点 x
    right; left
    apply betweenOpen_symm
    refine ⟨hray, t.toNat, by omega, by omega, ?_, ?_⟩
    · have : (t.toNat : Int) = t := by omega
      rw [this]; dsimp [sf] at htf; omega
    · have : (t.toNat : Int) = t := by omega
      rw [this]; dsimp [sr] at htr; omega
  · -- t > S: s -> x の向きは (sf, sr)、距離は (t - m) > (S - m)、q は s から距離 S - m
    right; right
    have hsign_f : signInt ((x.file.val : Int) - s.file.val) = sf := by
      rw [hxs_f]
      rcases hsf with h1 | h1 | h1 <;> rw [h1] <;>
      (rcases signInt_cases _ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega)
    have hsign_r : signInt ((x.rank.val : Int) - s.rank.val) = sr := by
      rw [hxs_r]
      rcases hsr with h2 | h2 | h2 <;> rw [h2] <;>
      (rcases signInt_cases _ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega)
    have hmax_sx : max (((x.file.val : Int) - s.file.val).natAbs)
                       (((x.rank.val : Int) - s.rank.val).natAbs) = (t - m).toNat := by
      rw [hxs_f, hxs_r]
      rcases hsf with h1 | h1 | h1 <;> rcases hsr with h2 | h2 | h2 <;>
      (try exact (hne ⟨h1, h2⟩).elim) <;> rw [h1, h2] <;> omega
    refine ⟨hray_sx, S - m, by omega, by rw [hmax_sx]; omega, ?_, ?_⟩
    · rw [hsign_f]
      have hsm : ((S - m : Nat) : Int) = (S : Int) - (m : Int) := by omega
      have hq' : (S : Int) * sf = (q.file.val : Int) - k.file.val := hqf_S.symm
      rw [hsm, Int.sub_mul, hq', ← hsf_d]; omega
    · rw [hsign_r]
      have hsm : ((S - m : Nat) : Int) = (S : Int) - (m : Int) := by omega
      have hq' : (S : Int) * sr = (q.rank.val : Int) - k.rank.val := hqr_S.symm
      rw [hsm, Int.sub_mul, hq', ← hsr_d]; omega

/-- プレイヤー `pl` の持ち駒の総数 -/
def handTotal (pos : Position) (pl : Player) : Nat :=
  let h := pos.handOf pl
  h.count .pawn + h.count .lance + h.count .knight + h.count .silver +
  h.count .gold + h.count .bishop + h.count .rook

theorem handTotal_add (h : Hand) (k : PieceKind) (hk : k ≠ .king) :
    let h' := h.add k
    h'.count .pawn + h'.count .lance + h'.count .knight + h'.count .silver +
    h'.count .gold + h'.count .bishop + h'.count .rook =
    (h.count .pawn + h.count .lance + h.count .knight + h.count .silver +
     h.count .gold + h.count .bishop + h.count .rook) + 1 := by
  cases k <;> simp [Hand.add, Hand.count] at hk ⊢ <;> omega

theorem handOf_setHand_eq (pos : Position) (pl : Player) (h : Hand) :
    (pos.setHand pl h).handOf pl = h := by
  cases pl <;> rfl

theorem handOf_setHand_opp (pos : Position) (pl : Player) (h : Hand) :
    (pos.setHand pl h).handOf pl.opponent = pos.handOf pl.opponent := by
  cases pl <;> rfl

theorem handTotal_applyRawMove_cap {pos : Position} {pl : Player} {f t : Square} {pr : Bool}
    {mp cap : Piece} (hf : Board.get pos.board f = some mp) (ht : Board.get pos.board t = some cap)
    (hcap_opp : cap.owner = pl.opponent) (hcap_nk : cap.kind ≠ .king) :
    handTotal (applyRawMove pos pl (.move f t pr)) pl = handTotal pos pl + 1 := by
  have hne : (cap.owner != pl) = true := by
    rw [hcap_opp]; cases pl <;> rfl
  unfold applyRawMove handTotal
  simp only [hf, ht, hne, ↓reduceIte]
  have h1 : ∀ (b' : Board) (tr' : Player) (p' : Position),
      ({ board := b', senteHand := p'.senteHand, goteHand := p'.goteHand, turn := tr' } : Position).handOf pl =
      p'.handOf pl := fun _ _ _ => by cases pl <;> rfl
  rw [h1, handOf_setHand_eq]
  exact handTotal_add (pos.handOf pl) cap.kind hcap_nk

theorem handOf_applyRawMove_opp (pos : Position) (pl : Player) (mv : RawMove) :
    (applyRawMove pos pl mv).handOf pl.opponent = pos.handOf pl.opponent := by
  cases mv with
  | drop dk t => cases pl <;> rfl
  | move f t pr =>
    cases hf : Board.get pos.board f with
    | none => simp only [applyRawMove, hf]; cases pl <;> rfl
    | some mp => simp only [applyRawMove, hf]; cases pl <;> rfl

theorem handTotal_applyRawMove_opp (pos : Position) (pl : Player) (mv : RawMove) :
    handTotal (applyRawMove pos pl mv) pl.opponent = handTotal pos pl.opponent := by
  unfold handTotal
  rw [handOf_applyRawMove_opp]

namespace MutualCheckCycle

variable (c : MutualCheckCycle)

/-! ## 閉路の長さ ≥ 2 と手番の出現 -/

theorem len_ge_two : c.len ≥ 2 := by
  have hlen := c.hlen
  by_cases h1 : c.len = 1
  · exfalso
    have hnext0 : c.nextIdx ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp [nextIdx]; simp [h1]
    have hturn := c.turn_next ⟨0, by omega⟩
    rw [hnext0] at hturn
    exact Player.opponent_ne _ hturn.symm
  · omega

theorem exists_turn (pl : Player) : ∃ i : Fin c.len, (c.pos i).turn = pl := by
  have hlen := c.hlen
  let i0 : Fin c.len := ⟨0, by omega⟩
  by_cases h : (c.pos i0).turn = pl
  · exact ⟨i0, h⟩
  · refine ⟨c.nextIdx i0, ?_⟩
    rw [c.turn_next i0]
    cases pl <;> cases ht : (c.pos i0).turn <;> simp_all [Player.opponent]

/-- `i` から `k` 歩進んだ時点 -/
def stepFwd (i : Fin c.len) (k : Nat) : Fin c.len :=
  ⟨(i.val + k) % c.len, Nat.mod_lt _ (by have := c.hlen; omega)⟩

theorem stepFwd_zero (i : Fin c.len) : c.stepFwd i 0 = i :=
  Fin.ext (by dsimp [stepFwd]; simp [Nat.mod_eq_of_lt i.isLt])

theorem stepFwd_succ (i : Fin c.len) (k : Nat) : c.stepFwd i (k + 1) = c.nextIdx (c.stepFwd i k) := by
  apply Fin.ext; dsimp [stepFwd, nextIdx]
  symm
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod, Nat.add_assoc]

theorem stepFwd_len (i : Fin c.len) : c.stepFwd i c.len = i :=
  Fin.ext (by dsimp [stepFwd]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])

theorem exists_stepFwd (i j : Fin c.len) : ∃ d < c.len, c.stepFwd i d = j := by
  have hlen := c.hlen
  let d := (j.val + c.len - i.val) % c.len
  refine ⟨d, Nat.mod_lt _ (by omega), ?_⟩
  apply Fin.ext; dsimp [stepFwd, d]
  have hi := i.isLt; have hj := j.isLt
  by_cases hle : i.val ≤ j.val
  · have h1 : (j.val + c.len - i.val) % c.len = j.val - i.val := by
      have : j.val + c.len - i.val = (j.val - i.val) + c.len := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : i.val + (j.val - i.val) = j.val := by omega
    rw [this, Nat.mod_eq_of_lt hj]
  · have h1 : (j.val + c.len - i.val) % c.len = j.val + c.len - i.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : i.val + (j.val + c.len - i.val) = j.val + c.len := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-! ## 動く非睨み駒と命題 3.3 -/

/-- 動く非睨み駒であるか（駒IDを追跡しない純粋述語） -/
noncomputable def isMovableNonStaring (p : Piece) (s : Square) : Bool :=
  !c.stares p s && !c.isImmobileSq s

theorem isImmobileSq_false_of_ne {i j : Fin c.len} {s : Square}
    (hne : Board.get (c.pos i).board s ≠ Board.get (c.pos j).board s) :
    c.isImmobileSq s = false := by
  cases h : c.isImmobileSq s with
  | false => rfl
  | true =>
    exfalso
    simp only [isImmobileSq, List.all_eq_true, beq_iff_eq] at h
    exact hne ((h i (List.mem_finRange i)).trans (h j (List.mem_finRange j)).symm)

theorem exists_ne_of_isImmobileSq_false {s : Square} (i : Fin c.len) (hf : c.isImmobileSq s = false) :
    ∃ j : Fin c.len, Board.get (c.pos j).board s ≠ Board.get (c.pos i).board s := by
  by_cases hex : ∃ j : Fin c.len, Board.get (c.pos j).board s ≠ Board.get (c.pos i).board s
  · exact hex
  · exfalso
    have hall : ∀ j : Fin c.len, Board.get (c.pos j).board s = Board.get (c.pos i).board s := by
      intro j
      by_cases h : Board.get (c.pos j).board s = Board.get (c.pos i).board s
      · exact h
      · exact (hex ⟨j, h⟩).elim
    have htrue : c.isImmobileSq s = true := by
      unfold isImmobileSq
      rw [List.all_eq_true]
      intro j _
      rw [beq_iff_eq]
      exact (hall j).trans (hall ⟨0, by have := c.hlen; omega⟩).symm
    rw [hf] at htrue; cases htrue

theorem nonStaring_move_endpoints_movable {i : Fin c.len} {f t : Square} {pr : Bool} {mp : Piece}
    (hm : c.mv i = .move f t pr)
    (hf : Board.get (c.pos i).board f = some mp)
    (hns : c.stares mp f = false) :
    c.isMovableNonStaring mp f = true ∧ c.isMovableNonStaring mp t = true := by
  obtain ⟨mp0, hf0, hown, hne, hcap, _⟩ := c.move_legal_info hm
  rw [hf] at hf0; have := Option.some.inj hf0; subst this
  have hpr := c.nonStaring_never_promotes hm hf hns
  subst hpr
  have hns_t : c.stares mp t = false := by simpa using c.nonStaring_stays_nonStaring hm hf hns
  have hf_next : Board.get (c.pos (c.nextIdx i)).board f = none := by
    rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
    rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hne]
    exact board_get_set_eq (c.valid i).wf f none
  have ht_next : Board.get (c.pos (c.nextIdx i)).board t = some mp := by
    rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
    exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
  have himm_f : c.isImmobileSq f = false :=
    c.isImmobileSq_false_of_ne (i := i) (j := c.nextIdx i) (by rw [hf, hf_next]; simp)
  have himm_t : c.isImmobileSq t = false := by
    apply c.isImmobileSq_false_of_ne (i := i) (j := c.nextIdx i)
    rw [ht_next]
    cases ht : Board.get (c.pos i).board t with
    | none => simp
    | some cap =>
      intro heq
      have hc := Option.some.inj heq
      have ho := hcap cap ht
      rw [hc, hown] at ho
      exact Player.opponent_ne _ ho.symm
  simp [isMovableNonStaring, hns, hns_t, himm_f, himm_t]

/-- 動く非睨み駒 `p` が時点 `i` でマス `s` にあるとき、`s` から最初に動くステップ `m` が存在する -/
theorem movable_nonStaring_first_exit {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    ∃ m < c.len,
      (∀ r ≤ m, Board.get (c.pos (c.stepFwd i r)).board s = some p) ∧
      ∃ t, c.mv (c.stepFwd i m) = .move s t false ∧
           (c.pos (c.stepFwd i m)).turn = p.owner := by
  simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov
  rcases hmov with ⟨hns, himm⟩
  obtain ⟨j, hne⟩ := c.exists_ne_of_isImmobileSq_false i himm
  obtain ⟨d, hdlt, hdj⟩ := c.exists_stepFwd i j
  have h0 : Board.get (c.pos (c.stepFwd i 0)).board s = some p := by rwa [c.stepFwd_zero]
  have hd : ¬ (Board.get (c.pos (c.stepFwd i d)).board s = some p) := by rw [hdj]; rwa [hs] at hne
  rcases nat_first_false (fun r => Board.get (c.pos (c.stepFwd i r)).board s = some p) h0 d with
    hall | ⟨m, hmd, hall, hnm⟩
  · exact (hd (hall d (Nat.le_refl d))).elim
  · refine ⟨m, by omega, hall, ?_⟩
    let k := c.stepFwd i m
    have hks : Board.get (c.pos k).board s = some p := hall m (Nat.le_refl m)
    have hkn : Board.get (c.pos (c.nextIdx k)).board s ≠ some p := by
      rwa [← c.stepFwd_succ i m]
    cases hm : c.mv k with
    | drop dk t =>
      exfalso
      have hleg := c.legal k; rw [hm] at hleg
      have ht_none : Board.get (c.pos k).board t = none := by
        simp only [isBasicLegal] at hleg
        cases ht : Board.get (c.pos k).board t with
        | none => rfl
        | some _ =>
          by_cases h1 : dk == .king
          · simp [h1] at hleg
          · by_cases h2 : ((c.pos k).handOf (c.pos k).turn).count dk == 0
            · simp [h1, h2] at hleg
            · simp [h1, h2, ht] at hleg
      have hst : s ≠ t := by intro heq; rw [heq, ht_none] at hks; cases hks
      apply hkn
      rw [c.step_eq k, hm]; simp only [applyRawMove]
      rw [board_get_set_ne (c.valid k).wf hst]
      exact hks
    | move f t pr =>
      obtain ⟨mp, hf, hown, _, _, _⟩ := c.move_legal_info hm
      by_cases hfs : f = s
      · subst hfs
        rw [hks] at hf; have := Option.some.inj hf; subst this
        have hpr := c.nonStaring_never_promotes hm hks hns
        subst hpr
        exact ⟨t, rfl, hown.symm⟩
      · exfalso
        by_cases hts : t = s
        · subst hts
          have hsc := c.nonStaring_never_captured hm hks
          rw [hns] at hsc; cases hsc
        · apply hkn
          rw [c.step_eq k, hm]; simp only [applyRawMove, hf]
          rw [board_get_set_ne (boardWF_set (c.valid k).wf f none) (Ne.symm hts)]
          rw [board_get_set_ne (c.valid k).wf (Ne.symm hfs) none]
          exact hks

/-- **命題 3.3**：動く非睨み駒 `p` が時点 `i` でマス `s` にあるとき、その背後に
    味方睨み飛び駒 `q` が**同じ時点 `i` の盤面上**に存在する -/
theorem disc_has_staring_slider_behind {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    ∃ qSq q,
      Board.get (c.pos i).board qSq = some q ∧
      q.owner = p.owner ∧
      c.stares q qSq = true ∧
      betweenOpen qSq (c.kingOf p.owner.opponent) s ∧
      pieceAttacks c.immobileBoard q qSq (c.kingOf p.owner.opponent) = true := by
  have hns : c.stares p s = false := by
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov; exact hmov.1
  obtain ⟨m, _, hall_s, t, hm_exit, hturn_exit⟩ := c.movable_nonStaring_first_exit hs hmov
  let k := c.stepFwd i m
  have hks : Board.get (c.pos k).board s = some p := hall_s m (Nat.le_refl m)
  obtain ⟨qSq, q, hqg_next, hqown, hqatt_next, hqbet, _, _, hqg_k, _⟩ :=
    c.nonStaring_move_unique_checker hm_exit hks hns
  rw [hturn_exit] at hqown hqatt_next hqbet
  have hqst : c.stares q qSq = true :=
    c.stares_of_attacks (i := c.nextIdx k) (p := q) (s := qSq) (by simpa [hqown] using hqatt_next)
  have hqimm : pieceAttacks c.immobileBoard q qSq (c.kingOf p.owner.opponent) = true := by
    simpa [stares, hqown] using hqst
  have hback : ∀ d ≤ m, Board.get (c.pos (c.stepFwd i (m - d))).board qSq = some q := by
    intro d
    induction d with
    | zero => intro _; simpa using hqg_k
    | succ d ih =>
      intro hd
      have hsucc_eq : m - d = (m - (d + 1)) + 1 := by omega
      let prev := c.stepFwd i (m - (d + 1))
      have hnext_prev : c.nextIdx prev = c.stepFwd i (m - d) := by
        rw [← c.stepFwd_succ i (m - (d + 1)), ← hsucc_eq]
      have hq_after : Board.get (c.pos (c.nextIdx prev)).board qSq = some q := by
        rw [hnext_prev]; exact ih (by omega)
      have hs_after : Board.get (c.pos (c.nextIdx prev)).board s = some p := by
        rw [hnext_prev]; exact hall_s (m - d) (by omega)
      cases hmp : c.mv prev with
      | drop dk td =>
        by_cases hqt : qSq = td
        · exfalso; subst hqt
          have hgt : Board.get (c.pos (c.nextIdx prev)).board qSq =
              some { owner := (c.pos prev).turn, kind := dk, promoted := false } := by
            rw [c.step_eq prev, hmp]; simp only [applyRawMove]
            exact board_get_set_eq (c.valid prev).wf qSq _
          rw [hgt] at hq_after
          have hqeq := Option.some.inj hq_after
          have hturn_p : (c.pos prev).turn = p.owner := by
            have : ({ owner := (c.pos prev).turn, kind := dk, promoted := false } : Piece).owner = q.owner := by
              rw [hqeq]
            dsimp at this; exact this.trans hqown
          have hatt := (c.drop_direct_check hmp).1
          rw [hqeq, hturn_p] at hatt
          have hnotK := not_unprom_knight_of_betweenOpen hatt hqbet
          have hs_none := pieceAttacks_clear_of_ge_two hatt hnotK s hqbet
          rw [hs_after] at hs_none; cases hs_none
        · rw [c.step_eq prev, hmp] at hq_after; simp only [applyRawMove] at hq_after
          rwa [board_get_set_ne (c.valid prev).wf hqt] at hq_after
      | move fm tm prm =>
        obtain ⟨mpm, hfm, hownm, _, _, _⟩ := c.move_legal_info hmp
        by_cases hqt : qSq = tm
        · exfalso; subst hqt
          have hgt : Board.get (c.pos (c.nextIdx prev)).board qSq =
              some { mpm with promoted := if prm then true else mpm.promoted } := by
            rw [c.step_eq prev, hmp]; simp only [applyRawMove, hfm]
            exact board_get_set_eq (boardWF_set (c.valid prev).wf fm none) qSq _
          rw [hgt] at hq_after
          have hqeq := Option.some.inj hq_after
          have hturn_p : (c.pos prev).turn = p.owner := by
            have : ({ mpm with promoted := if prm then true else mpm.promoted } : Piece).owner = q.owner := by
              rw [hqeq]
            dsimp at this; exact hownm.symm.trans (this.trans hqown)
          cases hst_m : c.stares mpm fm with
          | false =>
            have hns_q := c.nonStaring_stays_nonStaring hmp hfm hst_m
            rw [hqeq, hqst] at hns_q; cases hns_q
          | true =>
            have hatt := (c.staring_move_direct_check hmp hfm hst_m).1
            rw [hqeq, hturn_p] at hatt
            have hnotK := not_unprom_knight_of_betweenOpen hatt hqbet
            have hs_none := pieceAttacks_clear_of_ge_two hatt hnotK s hqbet
            rw [hs_after] at hs_none; cases hs_none
        · have hqf : qSq ≠ fm := by
            intro heq; rw [c.step_eq prev, hmp] at hq_after; simp only [applyRawMove, hfm] at hq_after
            rw [board_get_set_ne (boardWF_set (c.valid prev).wf fm none) hqt] at hq_after
            rw [heq, board_get_set_eq (c.valid prev).wf fm none] at hq_after; cases hq_after
          rw [c.step_eq prev, hmp] at hq_after; simp only [applyRawMove, hfm] at hq_after
          rw [board_get_set_ne (boardWF_set (c.valid prev).wf fm none) hqt] at hq_after
          rwa [board_get_set_ne (c.valid prev).wf hqf none] at hq_after
  have hqi := hback m (Nat.le_refl m)
  simp only [Nat.sub_self, c.stepFwd_zero] at hqi
  exact ⟨qSq, q, hqi, hqown, hqst, hqbet, hqimm⟩

/-- 動く非睨み駒 `p` が時点 `i` でマス `s` にあるとき、`s` へ移動してくる直前のステップ `j` が存在する -/
theorem movable_nonStaring_exists_entry {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    ∃ (j : Fin c.len) (f : Square),
      c.mv j = .move f s false ∧
      Board.get (c.pos j).board f = some p ∧
      (c.pos j).turn = p.owner ∧
      Board.get (c.pos (c.nextIdx j)).board s = some p := by
  have hns : c.stares p s = false := by
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov; exact hmov.1
  have himm : c.isImmobileSq s = false := by
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov; exact hmov.2
  obtain ⟨j0, hne⟩ := c.exists_ne_of_isImmobileSq_false i himm
  obtain ⟨d0, hd0lt, hd0⟩ := c.exists_stepFwd j0 i
  -- `j0` から `d0` 歩で `i` なので、`stepBack r := stepFwd j0 (d0 - r)` が `r = 0..d0` で超単純に逆走する！
  let stepBack : Nat → Fin c.len := fun r => c.stepFwd j0 (d0 - r)
  have hsb0 : stepBack 0 = i := by dsimp [stepBack]; simp [hd0]
  have hsb_d0 : stepBack d0 = j0 := by dsimp [stepBack]; simp [c.stepFwd_zero]
  have hsb_next : ∀ r < d0, c.nextIdx (stepBack (r + 1)) = stepBack r := by
    intro r hr
    dsimp [stepBack]
    have h1 : d0 - r = (d0 - (r + 1)) + 1 := by omega
    rw [h1, c.stepFwd_succ]
  have h0 : Board.get (c.pos (stepBack 0)).board s = some p := by rwa [hsb0]
  have hd : ¬ (Board.get (c.pos (stepBack d0)).board s = some p) := by rw [hsb_d0]; rwa [hs] at hne
  rcases nat_first_false (fun r => Board.get (c.pos (stepBack r)).board s = some p) h0 d0 with
    hall | ⟨m, hmd, hall, hnm⟩
  · exact (hd (hall d0 (Nat.le_refl d0))).elim
  · let j := stepBack (m + 1)
    have hnj : c.nextIdx j = stepBack m := hsb_next m hmd
    have hjs_after : Board.get (c.pos (c.nextIdx j)).board s = some p := by
      rw [hnj]; exact hall m (Nat.le_refl m)
    have hjs_before : Board.get (c.pos j).board s ≠ some p := hnm
    cases hm : c.mv j with
    | drop dk t =>
      exfalso
      by_cases hst : s = t
      · subst hst
        have hgt : Board.get (c.pos (c.nextIdx j)).board s =
            some { owner := (c.pos j).turn, kind := dk, promoted := false } := by
          rw [c.step_eq j, hm]; simp only [applyRawMove]
          exact board_get_set_eq (c.valid j).wf s _
        rw [hgt] at hjs_after
        have hpeq := Option.some.inj hjs_after
        have hst_true := (c.drop_direct_check hm).2
        rw [hpeq, hns] at hst_true; cases hst_true
      · rw [c.step_eq j, hm] at hjs_after; simp only [applyRawMove] at hjs_after
        rw [board_get_set_ne (c.valid j).wf hst] at hjs_after
        exact hjs_before hjs_after
    | move f t pr =>
      obtain ⟨mp, hf, hown, _, _, _⟩ := c.move_legal_info hm
      by_cases hts : t = s
      · subst hts
        have hgt : Board.get (c.pos (c.nextIdx j)).board t =
            some { mp with promoted := if pr then true else mp.promoted } := by
          rw [c.step_eq j, hm]; simp only [applyRawMove, hf]
          exact board_get_set_eq (boardWF_set (c.valid j).wf f none) t _
        rw [hgt] at hjs_after
        have hpeq := Option.some.inj hjs_after
        cases hst_f : c.stares mp f with
        | true =>
          have hst_t := (c.staring_move_direct_check hm hf hst_f).2
          rw [hpeq, hns] at hst_t; cases hst_t
        | false =>
          have hpr := c.nonStaring_never_promotes hm hf hst_f
          subst hpr
          simp only [Bool.false_eq_true, ↓reduceIte] at hpeq
          have hmp_eq : mp = p := by
            cases mp; cases p; simp only [Piece.mk.injEq] at hpeq ⊢; exact hpeq
          subst hmp_eq
          refine ⟨j, f, hm, hf, hown.symm, ?_⟩
          rw [hgt]; simp
      · exfalso
        rw [c.step_eq j, hm] at hjs_after; simp only [applyRawMove, hf] at hjs_after
        rw [board_get_set_ne (boardWF_set (c.valid j).wf f none) (Ne.symm hts)] at hjs_after
        by_cases hfs : f = s
        · rw [hfs, board_get_set_eq (c.valid j).wf s none] at hjs_after; cases hjs_after
        · rw [board_get_set_ne (c.valid j).wf (Ne.symm hfs) none] at hjs_after
          exact hjs_before hjs_after

/-! ## 系 3.4：王手回避着手の移動先は王手駒のマスか合駒マス -/

/-- 着手の移動先（移動・打ち共通） -/
def moveDest : RawMove → Square
  | .move _ t _ => t
  | .drop _ t => t

theorem move_dest_resolves_check (i : Fin c.len) :
    let t := moveDest (c.mv i)
    t = c.chkSq i ∨ betweenOpen (c.chkSq i) (c.kingOf (c.pos i).turn) t := by
  let t := moveDest (c.mv i)
  by_cases h : t = c.chkSq i ∨ betweenOpen (c.chkSq i) (c.kingOf (c.pos i).turn) t
  · exact h
  · exfalso
    have ht_ne : t ≠ c.chkSq i := fun heq => h (Or.inl heq)
    have ht_nbet : ¬ betweenOpen (c.chkSq i) (c.kingOf (c.pos i).turn) t := fun hb => h (Or.inr hb)
    obtain ⟨q, hqg, hqo, hqa, _⟩ := c.chkSq_spec i
    have hqg_next : Board.get (c.pos (c.nextIdx i)).board (c.chkSq i) = some q := by
      rw [c.step_eq i]
      cases hm : c.mv i with
      | drop dk td =>
        have ht_eq : td = t := by dsimp [t, moveDest]; rw [hm]
        subst ht_eq
        simp only [applyRawMove]
        rw [board_get_set_ne (c.valid i).wf ht_ne.symm]
        exact hqg
      | move f td pr =>
        have ht_eq : td = t := by dsimp [t, moveDest]; rw [hm]
        subst ht_eq
        obtain ⟨mp, hf, hown, _, _, _⟩ := c.move_legal_info hm
        have hfq : c.chkSq i ≠ f := by
          intro heq; rw [heq, hf] at hqg
          have := Option.some.inj hqg
          rw [← this, hown] at hqo
          exact Player.opponent_ne _ hqo.symm
        simp only [applyRawMove, hf]
        rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) ht_ne.symm]
        rw [board_get_set_ne (c.valid i).wf hfq none]
        exact hqg
    have hqa_next : pieceAttacks (c.pos (c.nextIdx i)).board q (c.chkSq i) (c.kingOf (c.pos i).turn) = true := by
      apply pieceAttacks_mono _ hqa
      intro u hub hun
      have hut : u ≠ t := fun heq => ht_nbet (heq ▸ hub)
      rw [c.step_eq i]
      cases hm : c.mv i with
      | drop dk td =>
        have ht_eq : td = t := by dsimp [t, moveDest]; rw [hm]
        subst ht_eq
        simp only [applyRawMove]
        rw [board_get_set_ne (c.valid i).wf hut]
        exact hun
      | move f td pr =>
        have ht_eq : td = t := by dsimp [t, moveDest]; rw [hm]
        subst ht_eq
        obtain ⟨mp, hf, _, _, _, _⟩ := c.move_legal_info hm
        simp only [applyRawMove, hf]
        rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hut]
        by_cases huf : u = f
        · rw [huf, board_get_set_eq (c.valid i).wf f none]
        · rw [board_get_set_ne (c.valid i).wf huf none]; exact hun
    have hno := c.not_inCheck_opp (c.nextIdx i)
    rw [c.turn_next i, Player.opponent_opponent] at hno
    have hchk : inCheck (c.pos (c.nextIdx i)) (c.pos i).turn = true := by
      unfold inCheck; rw [c.kingSquare_const (c.nextIdx i)]
      unfold isAttackedBy; rw [List.any_eq_true]
      exact ⟨(c.chkSq i, q), board_get_mem hqg_next, by simp [hqo, hqa_next]⟩
    rw [hno] at hchk; cases hchk

/-! ## 両玉直線 `KL` と開半平面（命題 3.5・3.6・3.8） -/

/-- 先手玉→後手玉ベクトルとの外積（`0` なら両玉と同一直線上、`>0` / `<0` が2つの開半平面） -/
noncomputable def crossKL (s : Square) : Int :=
  ((c.kingOf .gote).file.val - (c.kingOf .sente).file.val : Int) *
    ((s.rank.val : Int) - (c.kingOf .sente).rank.val) -
  ((c.kingOf .gote).rank.val - (c.kingOf .sente).rank.val : Int) *
    ((s.file.val : Int) - (c.kingOf .sente).file.val)

theorem crossKL_king (pl : Player) : c.crossKL (c.kingOf pl) = 0 := by
  unfold crossKL
  cases pl
  · simp
  · rw [Int.mul_comm]; omega

/-- 玉 `K = kingOf pl` を一方の端点とする `betweenOpen a K x` 上では `crossKL` の符号が不変 -/
theorem crossKL_betweenOpen_king_eq {pl : Player} {a x : Square}
    (hbet : betweenOpen a (c.kingOf pl) x) :
    ∃ m S : Nat, 1 ≤ m ∧ m < S ∧ (S : Int) * c.crossKL x = (m : Int) * c.crossKL a := by
  rcases betweenOpen_symm hbet with ⟨hray, m, hm1, hmlt, hxf, hxr⟩
  let K := c.kingOf pl
  let S := max (((a.file.val : Int) - K.file.val).natAbs) (((a.rank.val : Int) - K.rank.val).natAbs)
  refine ⟨m, S, hm1, hmlt, ?_⟩
  obtain ⟨haf, har⟩ := ray_diff_eq_steps_mul_sign hray
  have hxf' : (x.file.val : Int) - K.file.val = (m : Int) * signInt ((a.file.val : Int) - K.file.val) := by
    dsimp only [K]; omega
  have hxr' : (x.rank.val : Int) - K.rank.val = (m : Int) * signInt ((a.rank.val : Int) - K.rank.val) := by
    dsimp only [K]; omega
  let uf : Int := (c.kingOf .gote).file.val - (c.kingOf .sente).file.val
  let ur : Int := (c.kingOf .gote).rank.val - (c.kingOf .sente).rank.val
  have hcross_shift : ∀ z : Square,
      c.crossKL z = uf * ((z.rank.val : Int) - K.rank.val) - ur * ((z.file.val : Int) - K.file.val) := by
    intro z
    have hK0 := c.crossKL_king pl
    unfold crossKL at hK0 ⊢
    dsimp only [uf, ur, K]
    have h1 : uf * ((z.rank.val : Int) - (c.kingOf .sente).rank.val) -
              uf * ((K.rank.val : Int) - (c.kingOf .sente).rank.val) =
              uf * ((z.rank.val : Int) - K.rank.val) := by
      rw [← Int.mul_sub]; congr 1; omega
    have h2 : ur * ((z.file.val : Int) - (c.kingOf .sente).file.val) -
              ur * ((K.file.val : Int) - (c.kingOf .sente).file.val) =
              ur * ((z.file.val : Int) - K.file.val) := by
      rw [← Int.mul_sub]; congr 1; omega
    dsimp only [uf, ur, K] at h1 h2
    omega
  rw [hcross_shift x, hcross_shift a, hxf', hxr']
  have haf' : (a.file.val : Int) - K.file.val = (S : Int) * signInt ((a.file.val : Int) - K.file.val) := haf
  have har' : (a.rank.val : Int) - K.rank.val = (S : Int) * signInt ((a.rank.val : Int) - K.rank.val) := har
  rw [Int.mul_sub (S : Int), Int.mul_sub (m : Int)]
  congr 1
  · calc (S : Int) * (uf * ((m : Int) * signInt ((a.rank.val : Int) - K.rank.val)))
        = (m : Int) * (uf * ((S : Int) * signInt ((a.rank.val : Int) - K.rank.val))) := by
          rw [← Int.mul_assoc, Int.mul_comm (S : Int) uf, Int.mul_assoc,
              ← Int.mul_assoc (S : Int) (m : Int), Int.mul_comm (S : Int) (m : Int), Int.mul_assoc (m : Int),
              ← Int.mul_assoc uf (m : Int), Int.mul_comm uf (m : Int), Int.mul_assoc]
      _ = (m : Int) * (uf * ((a.rank.val : Int) - K.rank.val)) := by rw [← har']
  · calc (S : Int) * (ur * ((m : Int) * signInt ((a.file.val : Int) - K.file.val)))
        = (m : Int) * (ur * ((S : Int) * signInt ((a.file.val : Int) - K.file.val))) := by
          rw [← Int.mul_assoc, Int.mul_comm (S : Int) ur, Int.mul_assoc,
              ← Int.mul_assoc (S : Int) (m : Int), Int.mul_comm (S : Int) (m : Int), Int.mul_assoc (m : Int),
              ← Int.mul_assoc ur (m : Int), Int.mul_comm ur (m : Int), Int.mul_assoc]
      _ = (m : Int) * (ur * ((a.file.val : Int) - K.file.val)) := by rw [← haf']

theorem crossKL_betweenOpen_zero_iff {pl : Player} {a x : Square}
    (hbet : betweenOpen a (c.kingOf pl) x) :
    c.crossKL x = 0 ↔ c.crossKL a = 0 := by
  obtain ⟨m, S, hm1, hmlt, heq⟩ := c.crossKL_betweenOpen_king_eq hbet
  have hm_ne : (m : Int) ≠ 0 := by omega
  have hS_ne : (S : Int) ≠ 0 := by omega
  constructor
  · intro hx; rw [hx, Int.mul_zero] at heq
    rcases Int.mul_eq_zero.mp heq.symm with h | h
    · exact (hm_ne h).elim
    · exact h
  · intro ha; rw [ha, Int.mul_zero] at heq
    rcases Int.mul_eq_zero.mp heq with h | h
    · exact (hS_ne h).elim
    · exact h

theorem crossKL_betweenOpen_sign_iff {pl : Player} {a x : Square} {sgn : Int}
    (hbet : betweenOpen a (c.kingOf pl) x) :
    sgn * c.crossKL x > 0 ↔ sgn * c.crossKL a > 0 := by
  obtain ⟨m, S, hm1, hmlt, heq⟩ := c.crossKL_betweenOpen_king_eq hbet
  have hm_pos : (m : Int) > 0 := by omega
  have hS_pos : (S : Int) > 0 := by omega
  have heq' : (S : Int) * (sgn * c.crossKL x) = (m : Int) * (sgn * c.crossKL a) := by
    calc (S : Int) * (sgn * c.crossKL x)
        = sgn * ((S : Int) * c.crossKL x) := by rw [← Int.mul_assoc, Int.mul_comm (S : Int) sgn, Int.mul_assoc]
      _ = sgn * ((m : Int) * c.crossKL a) := by rw [heq]
      _ = (m : Int) * (sgn * c.crossKL a) := by rw [← Int.mul_assoc, Int.mul_comm sgn (m : Int), Int.mul_assoc]
  constructor
  · intro hx
    have hpos : (m : Int) * (sgn * c.crossKL a) > 0 := by rw [← heq']; exact Int.mul_pos hS_pos hx
    by_cases ha : sgn * c.crossKL a > 0
    · exact ha
    · exfalso
      have hle : (m : Int) * (sgn * c.crossKL a) ≤ (m : Int) * 0 :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hm_pos)
      rw [Int.mul_zero] at hle; omega
  · intro ha
    have hpos : (S : Int) * (sgn * c.crossKL x) > 0 := by rw [heq']; exact Int.mul_pos hm_pos ha
    by_cases hx : sgn * c.crossKL x > 0
    · exact hx
    · exfalso
      have hle : (S : Int) * (sgn * c.crossKL x) ≤ (S : Int) * 0 :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hS_pos)
      rw [Int.mul_zero] at hle; omega

/-- `crossKL s = 0` を2玉 `(Kopp, Kown)` 基準の共線式に変換する補助定理 -/
theorem collinear_of_crossKL_zero {pl : Player} {s : Square} (hz : c.crossKL s = 0) :
    ((c.kingOf pl).file.val - (c.kingOf pl.opponent).file.val : Int) *
      ((s.rank.val : Int) - (c.kingOf pl.opponent).rank.val) =
    ((c.kingOf pl).rank.val - (c.kingOf pl.opponent).rank.val : Int) *
      ((s.file.val : Int) - (c.kingOf pl.opponent).file.val) := by
  unfold crossKL at hz
  cases pl
  · simp only [Player.opponent]
    have hflip := cross_flip
      (c.kingOf .sente).file.val (c.kingOf .sente).rank.val
      (c.kingOf .gote).file.val (c.kingOf .gote).rank.val
      s.file.val s.rank.val
    omega
  · simp only [Player.opponent]; omega

/-- **命題 3.5**：動く非睨み駒は両玉を結ぶ直線 `KL` 上には存在しない -/
theorem disc_not_on_king_line {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    c.crossKL s ≠ 0 := by
  intro hz
  obtain ⟨j, f_in, hmj, hfj, hturn_j, hjs_after⟩ := c.movable_nonStaring_exists_entry hs hmov
  obtain ⟨qSq, q, hqg_after, hqo, hqst, hqbet, _⟩ :=
    c.disc_has_staring_slider_behind hjs_after hmov
  have hq_ne_s : qSq ≠ s := (betweenOpen_ne_left hqbet).symm
  have hq_ne_fin : qSq ≠ f_in := by
    intro heq
    have hfn_after : Board.get (c.pos (c.nextIdx j)).board f_in = none := by
      have hne_ft := (c.move_legal_info hmj).choose_spec.2.2.1
      rw [c.step_eq j, hmj]; simp only [applyRawMove, hfj]
      rw [board_get_set_ne (boardWF_set (c.valid j).wf f_in none) hne_ft]
      exact board_get_set_eq (c.valid j).wf f_in none
    rw [heq, hfn_after] at hqg_after; cases hqg_after
  have hqg_j : Board.get (c.pos j).board qSq = some q := by
    rw [c.step_eq j, hmj] at hqg_after; simp only [applyRawMove, hfj] at hqg_after
    rw [board_get_set_ne (boardWF_set (c.valid j).wf f_in none) hq_ne_s] at hqg_after
    rwa [board_get_set_ne (c.valid j).wf hq_ne_fin none] at hqg_after
  have hres := c.move_dest_resolves_check j
  dsimp only [moveDest] at hres; rw [hmj, hturn_j] at hres
  obtain ⟨e, heg, heo, hea, _⟩ := c.chkSq_spec j
  rw [hturn_j] at heo hea
  have hKown_ne_Kopp : c.kingOf p.owner ≠ c.kingOf p.owner.opponent := by
    have hd := c.kings_dist_ge_two p.owner
    intro heq; rw [heq] at hd; simp at hd
  have hKown_ne_s : c.kingOf p.owner ≠ s := by
    intro heq
    obtain ⟨m, _, _, t, hm_ex, hturn_ex⟩ := c.movable_nonStaring_first_exit hs hmov
    exact c.king_never_moves (c.stepFwd i m) hm_ex (by rw [hturn_ex]; exact heq.symm)
  have hKown_ne_q : c.kingOf p.owner ≠ qSq := by
    intro heq
    obtain ⟨kp, hgk, _, hkk⟩ := c.kingOf_get j p.owner
    rw [heq, hqg_j] at hgk; have := Option.some.inj hgk; subst this
    have hkp_prom := c.king_unpromoted hqg_j hkk
    have hst' : pieceAttacks c.immobileBoard q qSq (c.kingOf p.owner.opponent) = true := by
      simpa [stares, hqo] using hqst
    rw [← heq] at hst'
    unfold pieceAttacks at hst'
    have hd := c.kings_dist_ge_two p.owner
    simp [hkp_prom, hkk] at hst'; omega
  have hcol := c.collinear_of_crossKL_zero (pl := p.owner) hz
  rcases collinear_trichotomy hqbet hcol hKown_ne_Kopp hKown_ne_s hKown_ne_q with
    h1 | h2 | h3
  · have hbet_e : betweenOpen (c.chkSq j) (c.kingOf p.owner) (c.kingOf p.owner.opponent) := by
      rcases hres with rfl | hbet_cs
      · exact h1
      · exact betweenOpen_trans_left hbet_cs h1
    have hnotK := not_unprom_knight_of_betweenOpen hea hbet_e
    have hnone := pieceAttacks_clear_of_ge_two hea hnotK (c.kingOf p.owner.opponent) hbet_e
    obtain ⟨kp, hgk, _, _⟩ := c.kingOf_get j p.owner.opponent
    rw [hgk] at hnone; cases hnone
  · have hst' : pieceAttacks c.immobileBoard q qSq (c.kingOf p.owner.opponent) = true := by
      simpa [stares, hqo] using hqst
    have hnotK := not_unprom_knight_of_betweenOpen hst' h2
    have hnone := pieceAttacks_clear_of_ge_two hst' hnotK (c.kingOf p.owner) h2
    obtain ⟨kp0, hgk0, _, _⟩ := c.kingOf_get ⟨0, by have := c.hlen; omega⟩ p.owner
    have himm_K : c.isImmobileSq (c.kingOf p.owner) = true := by
      unfold isImmobileSq; rw [List.all_eq_true]; intro r _
      rw [beq_iff_eq]
      obtain ⟨kpr, hgkr, hor, hkr⟩ := c.kingOf_get r p.owner
      obtain ⟨kp0', hgk0', ho0, hk0⟩ := c.kingOf_get ⟨0, by have := c.hlen; omega⟩ p.owner
      have hpr := c.king_unpromoted hgkr hkr
      have hp0 := c.king_unpromoted hgk0' hk0
      have hpeq : kpr = kp0' := by cases kpr; cases kp0'; simp_all
      rw [hgkr, hgk0', hpeq]
    have hmem_imm : (c.kingOf p.owner, kp0) ∈ c.immobileBoard := by
      unfold immobileBoard; rw [List.mem_filter]
      exact ⟨board_get_mem hgk0, himm_K⟩
    have hget_imm := (board_get_eq_some_iff c.immobileBoard_wf).mpr hmem_imm
    rw [hget_imm] at hnone; cases hnone
  · have hbet_e : betweenOpen (c.chkSq j) (c.kingOf p.owner) qSq := by
      rcases hres with rfl | hbet_cs
      · exact h3
      · exact betweenOpen_trans_left hbet_cs h3
    have hnotK := not_unprom_knight_of_betweenOpen hea hbet_e
    have hnone := pieceAttacks_clear_of_ge_two hea hnotK qSq hbet_e
    rw [hqg_j] at hnone; cases hnone

/-- **命題 3.6**：王手駒は両玉を結ぶ直線 `KL` 上には存在しない -/
theorem chkSq_not_on_king_line (i : Fin c.len) : c.crossKL (c.chkSq i) ≠ 0 := by
  have hstep_dec : ∀ j : Fin c.len, c.crossKL (c.chkSq j) = 0 →
      c.crossKL (c.chkSq (c.nextIdx j)) = 0 ∧
      (c.pos (c.nextIdx j)).board.length < (c.pos j).board.length := by
    intro j hjz
    have hres := c.move_dest_resolves_check j
    let t := moveDest (c.mv j)
    have htz : c.crossKL t = 0 := by
      rcases hres with heq | hbet
      · dsimp only [t]; rw [heq]; exact hjz
      · exact (c.crossKL_betweenOpen_zero_iff hbet).mpr hjz
    have hdirect : c.chkSq (c.nextIdx j) = t := by
      cases hm : c.mv j with
      | drop dk td =>
        have ht_eq : td = t := by dsimp [t, moveDest]; rw [hm]
        rw [← ht_eq]
        have hatt := (c.drop_direct_check hm).1
        have hgt : Board.get (c.pos (c.nextIdx j)).board td =
            some { owner := (c.pos j).turn, kind := dk, promoted := false } := by
          rw [c.step_eq j, hm]; simp only [applyRawMove]
          exact board_get_set_eq (c.valid j).wf td _
        have ho : ({ owner := (c.pos j).turn, kind := dk, promoted := false } : Piece).owner =
            (c.pos (c.nextIdx j)).turn.opponent := by
          rw [c.turn_next j, Player.opponent_opponent]
        have ha : pieceAttacks (c.pos (c.nextIdx j)).board
            { owner := (c.pos j).turn, kind := dk, promoted := false } td
            (c.kingOf (c.pos (c.nextIdx j)).turn) = true := by
          simpa [c.turn_next j] using hatt
        exact (c.chkSq_unique hgt ho ha).symm
      | move f td pr =>
        have ht_eq : td = t := by dsimp [t, moveDest]; rw [hm]
        rw [← ht_eq]
        obtain ⟨mp, hf, hown, _, _, _⟩ := c.move_legal_info hm
        cases hst : c.stares mp f with
        | false =>
          exfalso
          have hmov_t := (c.nonStaring_move_endpoints_movable hm hf hst).2
          have hpr := c.nonStaring_never_promotes hm hf hst
          subst hpr
          have hgt : Board.get (c.pos (c.nextIdx j)).board td = some mp := by
            rw [c.step_eq j, hm]; simp only [applyRawMove, hf]
            exact board_get_set_eq (boardWF_set (c.valid j).wf f none) td _
          exact c.disc_not_on_king_line hgt hmov_t (by rw [ht_eq]; exact htz)
        | true =>
          have hatt := (c.staring_move_direct_check hm hf hst).1
          have hgt : Board.get (c.pos (c.nextIdx j)).board td =
              some { mp with promoted := if pr then true else mp.promoted } := by
            rw [c.step_eq j, hm]; simp only [applyRawMove, hf]
            exact board_get_set_eq (boardWF_set (c.valid j).wf f none) td _
          have ho : ({ mp with promoted := if pr then true else mp.promoted } : Piece).owner =
              (c.pos (c.nextIdx j)).turn.opponent := by
            dsimp; rw [hown, c.turn_next j, Player.opponent_opponent]
          have ha : pieceAttacks (c.pos (c.nextIdx j)).board
              { mp with promoted := if pr then true else mp.promoted } td
              (c.kingOf (c.pos (c.nextIdx j)).turn) = true := by
            simpa [c.turn_next j] using hatt
          exact (c.chkSq_unique hgt ho ha).symm
    have ht_eq_chk : t = c.chkSq j := by
      rcases hres with heq | hbet
      · exact heq
      · exfalso
        obtain ⟨q_chk, hq_chk_g, hq_chk_o, hq_chk_a, _⟩ := c.chkSq_spec j
        obtain ⟨p_new, hp_new_g, hp_new_o, hp_new_a, _⟩ := c.chkSq_spec (c.nextIdx j)
        rw [hdirect] at hp_new_g hp_new_a
        rw [c.turn_next j] at hp_new_o hp_new_a
        rw [Player.opponent_opponent] at hp_new_o
        have hKopp_ne_Kown : c.kingOf (c.pos j).turn.opponent ≠ c.kingOf (c.pos j).turn := by
          have hd := c.kings_dist_ge_two (c.pos j).turn
          intro heq; rw [heq] at hd; simp at hd
        have hKopp_ne_t : c.kingOf (c.pos j).turn.opponent ≠ t := by
          intro heq
          obtain ⟨kp, hgk, hok, _⟩ := c.kingOf_get (c.nextIdx j) (c.pos j).turn.opponent
          rw [heq, hp_new_g] at hgk
          have := Option.some.inj hgk
          rw [← this, hp_new_o] at hok
          exact Player.opponent_ne _ hok.symm
        have hKopp_ne_chk : c.kingOf (c.pos j).turn.opponent ≠ c.chkSq j := by
          intro heq
          obtain ⟨kp, hgk, _, hkk⟩ := c.kingOf_get j (c.pos j).turn.opponent
          rw [heq, hq_chk_g] at hgk
          have := Option.some.inj hgk; subst this
          have hprom := c.king_unpromoted hq_chk_g hkk
          rw [← heq] at hq_chk_a
          unfold pieceAttacks at hq_chk_a
          have hd := c.kings_dist_ge_two (c.pos j).turn
          simp [hprom, hkk] at hq_chk_a; omega
        have hcol := c.collinear_of_crossKL_zero (pl := (c.pos j).turn.opponent) htz
        rw [Player.opponent_opponent] at hcol
        rcases collinear_trichotomy hbet hcol hKopp_ne_Kown hKopp_ne_t hKopp_ne_chk with
          h1 | h2 | h3
        · have hnotK := not_unprom_knight_of_betweenOpen hp_new_a h1
          have hnone := pieceAttacks_clear_of_ge_two hp_new_a hnotK (c.kingOf (c.pos j).turn) h1
          obtain ⟨kp, hgk, _, _⟩ := c.kingOf_get (c.nextIdx j) (c.pos j).turn
          rw [hgk] at hnone; cases hnone
        · have hnotK := not_unprom_knight_of_betweenOpen hq_chk_a h2
          have hnone := pieceAttacks_clear_of_ge_two hq_chk_a hnotK (c.kingOf (c.pos j).turn.opponent) h2
          obtain ⟨kp, hgk, _, _⟩ := c.kingOf_get j (c.pos j).turn.opponent
          rw [hgk] at hnone; cases hnone
        · have hnotK := not_unprom_knight_of_betweenOpen hp_new_a h3
          have hnone := pieceAttacks_clear_of_ge_two hp_new_a hnotK (c.chkSq j) h3
          have hchk_stays : Board.get (c.pos (c.nextIdx j)).board (c.chkSq j) = some q_chk := by
            have hne_t : c.chkSq j ≠ t := (betweenOpen_ne_left hbet).symm
            rw [c.step_eq j]
            cases hm : c.mv j with
            | drop dk td =>
              have : td = t := by dsimp [t, moveDest]; rw [hm]
              rw [this]; simp only [applyRawMove]
              rw [board_get_set_ne (c.valid j).wf hne_t]; exact hq_chk_g
            | move f td pr =>
              have : td = t := by dsimp [t, moveDest]; rw [hm]
              obtain ⟨mp, hf, hown, _, _, _⟩ := c.move_legal_info hm
              have hne_f : c.chkSq j ≠ f := by
                intro heq; rw [heq, hf] at hq_chk_g
                have := Option.some.inj hq_chk_g
                rw [← this, hown] at hq_chk_o
                exact Player.opponent_ne _ hq_chk_o.symm
              rw [this]; simp only [applyRawMove, hf]
              rw [board_get_set_ne (boardWF_set (c.valid j).wf f none) hne_t]
              rw [board_get_set_ne (c.valid j).wf hne_f none]; exact hq_chk_g
          rw [hchk_stays] at hnone; cases hnone
    refine ⟨by rw [hdirect]; exact htz, ?_⟩
    obtain ⟨q_chk, hq_chk_g, _, _, _⟩ := c.chkSq_spec j
    rw [c.step_eq j]
    cases hm : c.mv j with
    | drop dk td =>
      exfalso
      have ht_eq : td = c.chkSq j := by
        have : td = t := by dsimp [t, moveDest]; rw [hm]
        exact this.trans ht_eq_chk
      have hleg := c.legal j; rw [hm, ht_eq] at hleg
      simp only [isBasicLegal] at hleg
      by_cases h1 : dk == .king
      · simp [h1] at hleg
      · by_cases h2 : ((c.pos j).handOf (c.pos j).turn).count dk == 0
        · simp [h1, h2] at hleg
        · simp [h1, h2, hq_chk_g] at hleg
    | move f td pr =>
      have ht_eq : td = c.chkSq j := by
        have : td = t := by dsimp [t, moveDest]; rw [hm]
        exact this.trans ht_eq_chk
      obtain ⟨mp, hf, _, hne_ft, _, _⟩ := c.move_legal_info hm
      simp only [applyRawMove, hf]
      have hlen_eq : ∀ (b : Board), b.length = b.countP (fun _ => true) := by
        intro b; induction b with
        | nil => rfl
        | cons _ tl ih => simp only [List.length_cons, List.countP_cons, ih, ↓reduceIte]
      rw [hlen_eq, hlen_eq]
      have hc1 := countP_set (c.valid j).wf f none (fun _ => true)
      have hc2 := countP_set (boardWF_set (c.valid j).wf f none) td
        (some { mp with promoted := if pr then true else mp.promoted }) (fun _ => true)
      rw [hf] at hc1
      rw [board_get_set_ne (c.valid j).wf (Ne.symm hne_ft) none, ht_eq, hq_chk_g] at hc2
      rw [ht_eq]
      simp only [↓reduceIte, Nat.add_zero] at hc1 hc2
      omega
  intro hiz
  have hiter : ∀ k : Nat, k ≥ 1 →
      c.crossKL (c.chkSq (c.stepFwd i k)) = 0 ∧
      (c.pos (c.stepFwd i k)).board.length < (c.pos i).board.length := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [c.stepFwd_succ i k]
      cases k with
      | zero =>
        rw [c.stepFwd_zero]
        exact hstep_dec i hiz
      | succ k' =>
        obtain ⟨hz', hlt'⟩ := ih (by omega)
        obtain ⟨hz'', hlt''⟩ := hstep_dec (c.stepFwd i (k' + 1)) hz'
        exact ⟨hz'', Nat.lt_trans hlt'' hlt'⟩
  have hcontra := (hiter c.len c.hlen).2
  rw [c.stepFwd_len] at hcontra
  exact Nat.lt_irrefl _ hcontra

/-! ## 命題 3.8：各開半平面の不変量 `|disc H|` -/

/-- マス `s` が開半平面 `sgn * crossKL s > 0` に属するか -/
noncomputable def inHalfPlane (sgn : Int) (s : Square) : Bool :=
  decide (sgn * c.crossKL s > 0)

/-- 開半平面 `H` における動く非睨み駒と王手駒の総数（論文の `|disc H|`） -/
noncomputable def discHCount (sgn : Int) (i : Fin c.len) : Nat :=
  ((c.pos i).board.countP fun x => c.isMovableNonStaring x.2 x.1 && c.inHalfPlane sgn x.1) +
  if c.inHalfPlane sgn (c.chkSq i) then 1 else 0

/-- **命題 3.8**：各開半平面の `discHCount` は毎手完全に不変である -/
theorem discHCount_step (sgn : Int) (i : Fin c.len) :
    c.discHCount sgn (c.nextIdx i) = c.discHCount sgn i := by
  let H := c.inHalfPlane sgn
  let pred : Square × Piece → Bool := fun x => c.isMovableNonStaring x.2 x.1 && c.inHalfPlane sgn x.1
  have hH_dest : H (moveDest (c.mv i)) = H (c.chkSq i) := by
    rcases c.move_dest_resolves_check i with heq | hbet
    · rw [heq]
    · dsimp only [H, inHalfPlane]
      by_cases h : sgn * c.crossKL (c.chkSq i) > 0
      · simp [h, (c.crossKL_betweenOpen_sign_iff hbet).mpr h]
      · have hn : ¬ (sgn * c.crossKL (moveDest (c.mv i)) > 0) :=
          fun h' => h ((c.crossKL_betweenOpen_sign_iff hbet).mp h')
        simp [h, hn]
  unfold discHCount
  cases hm : c.mv i with
  | drop dk t =>
    have hchk_next : c.chkSq (c.nextIdx i) = t := by
      have hatt := (c.drop_direct_check hm).1
      have hgt : Board.get (c.pos (c.nextIdx i)).board t =
          some { owner := (c.pos i).turn, kind := dk, promoted := false } := by
        rw [c.step_eq i, hm]; simp only [applyRawMove]
        exact board_get_set_eq (c.valid i).wf t _
      have ho : ({ owner := (c.pos i).turn, kind := dk, promoted := false } : Piece).owner =
          (c.pos (c.nextIdx i)).turn.opponent := by
        rw [c.turn_next i, Player.opponent_opponent]
      exact (c.chkSq_unique hgt ho (by simpa [c.turn_next i] using hatt)).symm
    have hH_eq : c.inHalfPlane sgn (c.chkSq (c.nextIdx i)) = c.inHalfPlane sgn (c.chkSq i) := by
      rw [hchk_next]; simpa [H, moveDest, hm] using hH_dest
    have hst := (c.drop_direct_check hm).2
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
    rw [c.step_eq i, hm, hH_eq]; simp only [applyRawMove]
    have hc := countP_set (c.valid i).wf t
      (some { owner := (c.pos i).turn, kind := dk, promoted := false }) pred
    dsimp only [pred] at hc
    rw [ht_none] at hc
    have hns_d : c.isMovableNonStaring { owner := (c.pos i).turn, kind := dk, promoted := false } t = false := by
      simp [isMovableNonStaring, hst]
    simp only [hns_d, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
    omega
  | move f t pr =>
    obtain ⟨mp, hf, hown, hne, _, _⟩ := c.move_legal_info hm
    have hc1 := countP_set (c.valid i).wf f none pred
    have hc2 := countP_set (boardWF_set (c.valid i).wf f none) t
      (some { mp with promoted := if pr then true else mp.promoted }) pred
    dsimp only [pred] at hc1 hc2
    rw [hf] at hc1
    rw [board_get_set_ne (c.valid i).wf (Ne.symm hne) none] at hc2
    dsimp only at hc1 hc2
    have hstep_b : (c.pos (c.nextIdx i)).board =
        Board.set (Board.set (c.pos i).board f none) t
          (some { mp with promoted := if pr then true else mp.promoted }) := by
      rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
    cases hst : c.stares mp f with
    | true =>
      have hst' := (c.staring_move_direct_check hm hf hst).2
      have hchk_next : c.chkSq (c.nextIdx i) = t := by
        have hatt := (c.staring_move_direct_check hm hf hst).1
        have hgt : Board.get (c.pos (c.nextIdx i)).board t =
            some { mp with promoted := if pr then true else mp.promoted } := by
          rw [hstep_b]; exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
        have ho : ({ mp with promoted := if pr then true else mp.promoted } : Piece).owner =
            (c.pos (c.nextIdx i)).turn.opponent := by
          dsimp; rw [hown, c.turn_next i, Player.opponent_opponent]
        exact (c.chkSq_unique hgt ho (by simpa [c.turn_next i] using hatt)).symm
      have hH_eq : c.inHalfPlane sgn (c.chkSq (c.nextIdx i)) = c.inHalfPlane sgn (c.chkSq i) := by
        rw [hchk_next]; simpa [H, moveDest, hm] using hH_dest
      rw [hstep_b, hH_eq]
      have hmf : c.isMovableNonStaring mp f = false := by simp [isMovableNonStaring, hst]
      have hmt : c.isMovableNonStaring { mp with promoted := if pr then true else mp.promoted } t = false := by
        simp only [isMovableNonStaring, hst', Bool.not_true, Bool.false_and]
      simp only [hmf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1
      simp only [hmt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2
      cases ht : Board.get (c.pos i).board t with
      | none => rw [ht] at hc2; simp only [Nat.add_zero] at hc2; omega
      | some cap =>
        have hsc := c.nonStaring_never_captured hm ht
        have hmcap : c.isMovableNonStaring cap t = false := by simp [isMovableNonStaring, hsc]
        rw [ht] at hc2; dsimp only at hc2
        simp only [hmcap, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2
        omega
    | false =>
      have hpr := c.nonStaring_never_promotes hm hf hst
      subst hpr
      obtain ⟨hmov_f, hmov_t⟩ := c.nonStaring_move_endpoints_movable hm hf hst
      obtain ⟨qSq, q, hqg, hqo, hqa, hqbet, _, _, _, _⟩ :=
        c.nonStaring_move_unique_checker hm hf hst
      have hchk_next : c.chkSq (c.nextIdx i) = qSq := by
        have ho : q.owner = (c.pos (c.nextIdx i)).turn.opponent := by
          rw [hqo, c.turn_next i, Player.opponent_opponent]
        exact (c.chkSq_unique hqg ho (by simpa [c.turn_next i] using hqa)).symm
      have hH_q : c.inHalfPlane sgn (c.chkSq (c.nextIdx i)) = c.inHalfPlane sgn f := by
        rw [hchk_next]; unfold inHalfPlane
        by_cases h : sgn * c.crossKL qSq > 0
        · simp [h, (c.crossKL_betweenOpen_sign_iff hqbet).mpr h]
        · have hn : ¬ (sgn * c.crossKL f > 0) :=
            fun h' => h ((c.crossKL_betweenOpen_sign_iff hqbet).mp h')
          simp [h, hn]
      have hH_t : c.inHalfPlane sgn t = c.inHalfPlane sgn (c.chkSq i) := by
        simpa [H, moveDest, hm] using hH_dest
      rw [hstep_b, hH_q]
      simp only [Bool.false_eq_true, ↓reduceIte] at hc2 ⊢
      have hmp_id : ({ mp with promoted := mp.promoted } : Piece) = mp := by cases mp; rfl
      rw [hmp_id] at hc2 ⊢
      simp only [hmov_f, Bool.true_and, Nat.add_zero] at hc1
      simp only [hmov_t, Bool.true_and] at hc2
      cases ht : Board.get (c.pos i).board t with
      | none =>
        rw [ht] at hc2; simp only [Nat.add_zero] at hc2
        simp only [hH_t] at hc2
        cases h1 : c.inHalfPlane sgn f <;> cases h2 : c.inHalfPlane sgn (c.chkSq i) <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2 ⊢ <;> omega
      | some cap =>
        have hsc := c.nonStaring_never_captured hm ht
        have hmcap : c.isMovableNonStaring cap t = false := by simp [isMovableNonStaring, hsc]
        rw [ht] at hc2; dsimp only at hc2
        simp only [hmcap, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2
        simp only [hH_t] at hc2
        cases h1 : c.inHalfPlane sgn f <;> cases h2 : c.inHalfPlane sgn (c.chkSq i) <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2 ⊢ <;> omega

theorem discHCount_const (sgn : Int) (i j : Fin c.len) :
    c.discHCount sgn i = c.discHCount sgn j := by
  have hfwd : ∀ d : Nat, c.discHCount sgn (c.stepFwd i d) = c.discHCount sgn i := by
    intro d
    induction d with
    | zero => rw [c.stepFwd_zero]
    | succ d ih => rw [c.stepFwd_succ, c.discHCount_step sgn, ih]
  obtain ⟨d, _, hdj⟩ := c.exists_stepFwd i j
  rw [← hdj, hfwd d]

/-! ## 第4章：厳密有理余接スコア `cotScore` と双方開き王手の存在（命題 4.1） -/

/-- `A` 視点での有理余接スコア `(u · (X - K)) / |u × (X - K)|`（`K = kingOf A.opponent`, `L = kingOf A`, `u = L - K`）。
    `X` が直線 `KL` 上ならダミー値 `RatQ.zero` を返す（実際に評価するマスは全て `cross ≠ 0`）。 -/
noncomputable def cotScore (A : Player) (X : Square) : RatQ :=
  let K := c.kingOf A.opponent
  let L := c.kingOf A
  let uf : Int := (L.file.val : Int) - K.file.val
  let ur : Int := (L.rank.val : Int) - K.rank.val
  let vf : Int := (X.file.val : Int) - K.file.val
  let vr : Int := (X.rank.val : Int) - K.rank.val
  let cross : Int := uf * vr - ur * vf
  if h : cross = 0 then
    RatQ.zero
  else
    ⟨uf * vf + ur * vr, (cross.natAbs : Int), by omega⟩

theorem cross_A_ne_zero {A : Player} {X : Square} (hne : c.crossKL X ≠ 0) :
    ((c.kingOf A).file.val - (c.kingOf A.opponent).file.val : Int) *
      ((X.rank.val : Int) - (c.kingOf A.opponent).rank.val) -
    ((c.kingOf A).rank.val - (c.kingOf A.opponent).rank.val : Int) *
      ((X.file.val : Int) - (c.kingOf A.opponent).file.val) ≠ 0 := by
  intro hz
  apply hne
  unfold crossKL
  cases A
  · simp only [Player.opponent] at hz
    have hflip := cross_flip
      (c.kingOf .sente).file.val (c.kingOf .sente).rank.val
      (c.kingOf .gote).file.val (c.kingOf .gote).rank.val
      X.file.val X.rank.val
    omega
  · simp only [Player.opponent] at hz; exact hz

/-- 性質 1：相手玉 `K = kingOf A.opponent` からの同一半直線上では `cotScore` が完全に等しい -/
theorem cotScore_betweenOpen_K {A : Player} {Q F : Square}
    (hbet : betweenOpen Q (c.kingOf A.opponent) F) (hQ : c.crossKL Q ≠ 0) :
    RatQ.eqv (c.cotScore A F) (c.cotScore A Q) := by
  have hF : c.crossKL F ≠ 0 := fun hz => hQ ((c.crossKL_betweenOpen_zero_iff hbet).mp hz)
  have hcQ := c.cross_A_ne_zero (A := A) hQ
  have hcF := c.cross_A_ne_zero (A := A) hF
  rcases betweenOpen_symm hbet with ⟨hray, m, hm1, hmlt, hFf, hFr⟩
  let K := c.kingOf A.opponent
  let L := c.kingOf A
  let uf : Int := (L.file.val : Int) - K.file.val
  let ur : Int := (L.rank.val : Int) - K.rank.val
  let S := max (((Q.file.val : Int) - K.file.val).natAbs) (((Q.rank.val : Int) - K.rank.val).natAbs)
  obtain ⟨hQf, hQr⟩ := ray_diff_eq_steps_mul_sign hray
  have hFf' : (F.file.val : Int) - K.file.val = (m : Int) * signInt ((Q.file.val : Int) - K.file.val) := by
    dsimp only [K]; omega
  have hFr' : (F.rank.val : Int) - K.rank.val = (m : Int) * signInt ((Q.rank.val : Int) - K.rank.val) := by
    dsimp only [K]; omega
  have hscale_f : (S : Int) * ((F.file.val : Int) - K.file.val) = (m : Int) * ((Q.file.val : Int) - K.file.val) := by
    have hQf' : (Q.file.val : Int) - K.file.val = (S : Int) * signInt ((Q.file.val : Int) - K.file.val) := hQf
    rw [hFf', ← Int.mul_assoc, Int.mul_comm (S : Int) (m : Int), Int.mul_assoc, ← hQf']
  have hscale_r : (S : Int) * ((F.rank.val : Int) - K.rank.val) = (m : Int) * ((Q.rank.val : Int) - K.rank.val) := by
    have hQr' : (Q.rank.val : Int) - K.rank.val = (S : Int) * signInt ((Q.rank.val : Int) - K.rank.val) := hQr
    rw [hFr', ← Int.mul_assoc, Int.mul_comm (S : Int) (m : Int), Int.mul_assoc, ← hQr']
  let dotF := uf * ((F.file.val : Int) - K.file.val) + ur * ((F.rank.val : Int) - K.rank.val)
  let dotQ := uf * ((Q.file.val : Int) - K.file.val) + ur * ((Q.rank.val : Int) - K.rank.val)
  let crF := uf * ((F.rank.val : Int) - K.rank.val) - ur * ((F.file.val : Int) - K.file.val)
  let crQ := uf * ((Q.rank.val : Int) - K.rank.val) - ur * ((Q.file.val : Int) - K.file.val)
  have hdot : (S : Int) * dotF = (m : Int) * dotQ := by
    dsimp only [dotF, dotQ]
    rw [Int.mul_add (S : Int), Int.mul_add (m : Int)]
    congr 1
    · rw [← Int.mul_assoc, Int.mul_comm (S : Int) uf, Int.mul_assoc, hscale_f,
          ← Int.mul_assoc, Int.mul_comm uf (m : Int), Int.mul_assoc]
    · rw [← Int.mul_assoc, Int.mul_comm (S : Int) ur, Int.mul_assoc, hscale_r,
          ← Int.mul_assoc, Int.mul_comm ur (m : Int), Int.mul_assoc]
  have hcr : (S : Int) * crF = (m : Int) * crQ := by
    dsimp only [crF, crQ]
    rw [Int.mul_sub (S : Int), Int.mul_sub (m : Int)]
    congr 1
    · rw [← Int.mul_assoc, Int.mul_comm (S : Int) uf, Int.mul_assoc, hscale_r,
          ← Int.mul_assoc, Int.mul_comm uf (m : Int), Int.mul_assoc]
    · rw [← Int.mul_assoc, Int.mul_comm (S : Int) ur, Int.mul_assoc, hscale_f,
          ← Int.mul_assoc, Int.mul_comm ur (m : Int), Int.mul_assoc]
  have hcr_abs : (S : Int) * (crF.natAbs : Int) = (m : Int) * (crQ.natAbs : Int) := by
    have hnat : ((S : Int) * crF).natAbs = ((m : Int) * crQ).natAbs := congrArg Int.natAbs hcr
    rw [Int.natAbs_mul, Int.natAbs_mul] at hnat
    simp only [Int.natAbs_natCast] at hnat
    have := congrArg (fun n : Nat => (n : Int)) hnat
    simpa [Int.natCast_mul] using this
  unfold RatQ.eqv cotScore
  dsimp only
  simp only [hcF, hcQ, ↓reduceDIte]
  change dotF * (crQ.natAbs : Int) = dotQ * (crF.natAbs : Int)
  have hmul : (S : Int) * (dotF * (crQ.natAbs : Int)) = (S : Int) * (dotQ * (crF.natAbs : Int)) := by
    calc (S : Int) * (dotF * (crQ.natAbs : Int))
        = ((S : Int) * dotF) * (crQ.natAbs : Int) := (Int.mul_assoc _ _ _).symm
      _ = ((m : Int) * dotQ) * (crQ.natAbs : Int) := by rw [hdot]
      _ = dotQ * ((m : Int) * (crQ.natAbs : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (m : Int) dotQ]
      _ = dotQ * ((S : Int) * (crF.natAbs : Int)) := by rw [← hcr_abs]
      _ = (S : Int) * (dotQ * (crF.natAbs : Int)) := by
          rw [← Int.mul_assoc, Int.mul_comm dotQ (S : Int), Int.mul_assoc]
  have hS_ne : (S : Int) ≠ 0 := by dsimp only [S, K]; omega
  exact Int.eq_of_mul_eq_mul_left hS_ne hmul

/-- 性質 2：自玉 `L = kingOf A` と `Q` の間の合駒マス `C` では `cotScore` が**真に増加**する -/
theorem cotScore_betweenOpen_L_lt {A : Player} {Q C : Square}
    (hbet : betweenOpen Q (c.kingOf A) C) (hQ : c.crossKL Q ≠ 0) :
    RatQ.lt (c.cotScore A Q) (c.cotScore A C) := by
  have hC : c.crossKL C ≠ 0 := fun hz => hQ ((c.crossKL_betweenOpen_zero_iff hbet).mp hz)
  have hcQ := c.cross_A_ne_zero (A := A) hQ
  have hcC := c.cross_A_ne_zero (A := A) hC
  rcases betweenOpen_symm hbet with ⟨hray, m, hm1, hmlt, hCf, hCr⟩
  let K := c.kingOf A.opponent
  let L := c.kingOf A
  let uf : Int := (L.file.val : Int) - K.file.val
  let ur : Int := (L.rank.val : Int) - K.rank.val
  let S := max (((Q.file.val : Int) - L.file.val).natAbs) (((Q.rank.val : Int) - L.rank.val).natAbs)
  obtain ⟨hQfL, hQrL⟩ := ray_diff_eq_steps_mul_sign hray
  have hCfL : (C.file.val : Int) - L.file.val = (m : Int) * signInt ((Q.file.val : Int) - L.file.val) := by
    dsimp only [L]; omega
  have hCrL : (C.rank.val : Int) - L.rank.val = (m : Int) * signInt ((Q.rank.val : Int) - L.rank.val) := by
    dsimp only [L]; omega
  have hrel_f : (S : Int) * ((C.file.val : Int) - K.file.val) =
      (m : Int) * ((Q.file.val : Int) - K.file.val) + ((S : Int) - (m : Int)) * uf := by
    have h1 : (S : Int) * ((C.file.val : Int) - L.file.val) = (m : Int) * ((Q.file.val : Int) - L.file.val) := by
      have hQfL' : (Q.file.val : Int) - L.file.val = (S : Int) * signInt ((Q.file.val : Int) - L.file.val) := hQfL
      rw [hCfL, ← Int.mul_assoc, Int.mul_comm (S : Int) (m : Int), Int.mul_assoc, ← hQfL']
    have h2 : (C.file.val : Int) - K.file.val = ((C.file.val : Int) - L.file.val) + uf := by dsimp [uf]; omega
    have h3 : (Q.file.val : Int) - K.file.val = ((Q.file.val : Int) - L.file.val) + uf := by dsimp [uf]; omega
    rw [h2, h3, Int.mul_add, Int.mul_add, Int.sub_mul, h1]; omega
  have hrel_r : (S : Int) * ((C.rank.val : Int) - K.rank.val) =
      (m : Int) * ((Q.rank.val : Int) - K.rank.val) + ((S : Int) - (m : Int)) * ur := by
    have h1 : (S : Int) * ((C.rank.val : Int) - L.rank.val) = (m : Int) * ((Q.rank.val : Int) - L.rank.val) := by
      have hQrL' : (Q.rank.val : Int) - L.rank.val = (S : Int) * signInt ((Q.rank.val : Int) - L.rank.val) := hQrL
      rw [hCrL, ← Int.mul_assoc, Int.mul_comm (S : Int) (m : Int), Int.mul_assoc, ← hQrL']
    have h2 : (C.rank.val : Int) - K.rank.val = ((C.rank.val : Int) - L.rank.val) + ur := by dsimp [ur]; omega
    have h3 : (Q.rank.val : Int) - K.rank.val = ((Q.rank.val : Int) - L.rank.val) + ur := by dsimp [ur]; omega
    rw [h2, h3, Int.mul_add, Int.mul_add, Int.sub_mul, h1]; omega
  let dotC := uf * ((C.file.val : Int) - K.file.val) + ur * ((C.rank.val : Int) - K.rank.val)
  let dotQ := uf * ((Q.file.val : Int) - K.file.val) + ur * ((Q.rank.val : Int) - K.rank.val)
  let crC := uf * ((C.rank.val : Int) - K.rank.val) - ur * ((C.file.val : Int) - K.file.val)
  let crQ := uf * ((Q.rank.val : Int) - K.rank.val) - ur * ((Q.file.val : Int) - K.file.val)
  let norm2 : Int := uf * uf + ur * ur
  have hsq_nonneg : ∀ x : Int, x * x ≥ 0 := fun x => by
    by_cases h : x ≥ 0
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show -x ≥ 0 by omega) (show -x ≥ 0 by omega)
      rwa [Int.neg_mul_neg] at this
  have hsq_pos : ∀ x : Int, x ≠ 0 → x * x > 0 := fun x hx => by
    by_cases h : x > 0
    · exact Int.mul_pos h h
    · have := Int.mul_pos (show -x > 0 by omega) (show -x > 0 by omega)
      rwa [Int.neg_mul_neg] at this
  have hnorm2_pos : norm2 > 0 := by
    have hd := c.kings_dist_ge_two A
    have huf_or_ur : uf ≠ 0 ∨ ur ≠ 0 := by dsimp [uf, ur, K, L]; omega
    rcases huf_or_ur with h | h
    · have h1 := hsq_pos uf h; have h2 := hsq_nonneg ur; dsimp [norm2]; omega
    · have h1 := hsq_pos ur h; have h2 := hsq_nonneg uf; dsimp [norm2]; omega
  have hdot : (S : Int) * dotC = (m : Int) * dotQ + ((S : Int) - (m : Int)) * norm2 := by
    dsimp only [dotC, dotQ, norm2]
    rw [Int.mul_add (S : Int), Int.mul_add (m : Int), Int.mul_add ((S : Int) - (m : Int))]
    have h1 : (S : Int) * (uf * ((C.file.val : Int) - K.file.val)) =
        (m : Int) * (uf * ((Q.file.val : Int) - K.file.val)) + ((S : Int) - (m : Int)) * (uf * uf) := by
      rw [← Int.mul_assoc, Int.mul_comm (S : Int) uf, Int.mul_assoc, hrel_f, Int.mul_add]
      congr 1
      · rw [← Int.mul_assoc, Int.mul_comm uf (m : Int), Int.mul_assoc]
      · rw [← Int.mul_assoc, Int.mul_comm uf ((S : Int) - (m : Int)), Int.mul_assoc]
    have h2 : (S : Int) * (ur * ((C.rank.val : Int) - K.rank.val)) =
        (m : Int) * (ur * ((Q.rank.val : Int) - K.rank.val)) + ((S : Int) - (m : Int)) * (ur * ur) := by
      rw [← Int.mul_assoc, Int.mul_comm (S : Int) ur, Int.mul_assoc, hrel_r, Int.mul_add]
      congr 1
      · rw [← Int.mul_assoc, Int.mul_comm ur (m : Int), Int.mul_assoc]
      · rw [← Int.mul_assoc, Int.mul_comm ur ((S : Int) - (m : Int)), Int.mul_assoc]
    omega
  have hcr : (S : Int) * crC = (m : Int) * crQ := by
    dsimp only [crC, crQ]
    rw [Int.mul_sub (S : Int), Int.mul_sub (m : Int)]
    have h1 : (S : Int) * (uf * ((C.rank.val : Int) - K.rank.val)) =
        (m : Int) * (uf * ((Q.rank.val : Int) - K.rank.val)) + ((S : Int) - (m : Int)) * (uf * ur) := by
      rw [← Int.mul_assoc, Int.mul_comm (S : Int) uf, Int.mul_assoc, hrel_r, Int.mul_add]
      congr 1
      · rw [← Int.mul_assoc, Int.mul_comm uf (m : Int), Int.mul_assoc]
      · rw [← Int.mul_assoc, Int.mul_comm uf ((S : Int) - (m : Int)), Int.mul_assoc]
    have h2 : (S : Int) * (ur * ((C.file.val : Int) - K.file.val)) =
        (m : Int) * (ur * ((Q.file.val : Int) - K.file.val)) + ((S : Int) - (m : Int)) * (ur * uf) := by
      rw [← Int.mul_assoc, Int.mul_comm (S : Int) ur, Int.mul_assoc, hrel_f, Int.mul_add]
      congr 1
      · rw [← Int.mul_assoc, Int.mul_comm ur (m : Int), Int.mul_assoc]
      · rw [← Int.mul_assoc, Int.mul_comm ur ((S : Int) - (m : Int)), Int.mul_assoc]
    have hc : uf * ur = ur * uf := Int.mul_comm _ _
    rw [h1, h2, hc]; omega
  have hcr_abs : (S : Int) * (crC.natAbs : Int) = (m : Int) * (crQ.natAbs : Int) := by
    have hnat : ((S : Int) * crC).natAbs = ((m : Int) * crQ).natAbs := congrArg Int.natAbs hcr
    rw [Int.natAbs_mul, Int.natAbs_mul] at hnat
    simp only [Int.natAbs_natCast] at hnat
    have := congrArg (fun n : Nat => (n : Int)) hnat
    simpa [Int.natCast_mul] using this
  unfold RatQ.lt cotScore
  dsimp only
  simp only [hcQ, hcC, ↓reduceDIte]
  change dotQ * (crC.natAbs : Int) < dotC * (crQ.natAbs : Int)
  have hS_pos : (S : Int) > 0 := by dsimp only [S, L]; omega
  have hdiff_pos : ((S : Int) - (m : Int)) * norm2 * (crQ.natAbs : Int) > 0 := by
    have h1 : (S : Int) - (m : Int) > 0 := by dsimp only [S, L]; omega
    have h2 : (crQ.natAbs : Int) > 0 := by
      have : crQ ≠ 0 := hcQ; omega
    exact Int.mul_pos (Int.mul_pos h1 hnorm2_pos) h2
  have hmul : (S : Int) * (dotQ * (crC.natAbs : Int)) < (S : Int) * (dotC * (crQ.natAbs : Int)) := by
    have hl : (S : Int) * (dotQ * (crC.natAbs : Int)) = ((m : Int) * dotQ) * (crQ.natAbs : Int) := by
      calc (S : Int) * (dotQ * (crC.natAbs : Int))
          = dotQ * ((S : Int) * (crC.natAbs : Int)) := by
            rw [← Int.mul_assoc, Int.mul_comm (S : Int) dotQ, Int.mul_assoc]
        _ = dotQ * ((m : Int) * (crQ.natAbs : Int)) := by rw [hcr_abs]
        _ = ((m : Int) * dotQ) * (crQ.natAbs : Int) := by
            rw [← Int.mul_assoc, Int.mul_comm dotQ (m : Int)]
    have hr : (S : Int) * (dotC * (crQ.natAbs : Int)) =
        ((m : Int) * dotQ) * (crQ.natAbs : Int) + ((S : Int) - (m : Int)) * norm2 * (crQ.natAbs : Int) := by
      rw [← Int.mul_assoc, hdot, Int.add_mul]
    rw [hl, hr]; omega
  exact Int.lt_of_mul_lt_mul_left hmul (Int.le_of_lt hS_pos)

/-- プレイヤー `pl` が動く非睨み駒を持つか（= 開き王手を指す手が存在するか） -/
def hasDiscoveredCheck (pl : Player) : Prop :=
  ∃ i f t pr mp, (c.pos i).turn = pl ∧ c.mv i = .move f t pr ∧
    Board.get (c.pos i).board f = some mp ∧ c.stares mp f = false

/-- プレイヤー `A` 用の余接ポテンシャル `Φ_A(i)` -/
noncomputable def cotPotential (A : Player) (i : Fin c.len) : RatQ :=
  RatQ.add
    (sumBoardQ (fun x =>
      if x.2.owner == A && c.isMovableNonStaring x.2 x.1 then c.cotScore A x.1 else RatQ.zero)
      (c.pos i).board)
    (c.cotScore A (c.chkSq i))

/-- **命題 4.1**：先後双方が少なくとも1回は開き王手を指す（動く非睨み駒を持つ） -/
theorem both_sides_have_discovered_check (B : Player) : c.hasDiscoveredCheck B := by
  by_cases hB : c.hasDiscoveredCheck B
  · exact hB
  · exfalso
    let A := B.opponent
    have hAB : A.opponent = B := Player.opponent_opponent B
    have hstep_le : ∀ i : Fin c.len,
        RatQ.le (c.cotPotential A i) (c.cotPotential A (c.nextIdx i)) ∧
        ((c.pos i).turn = A → moveDest (c.mv i) ≠ c.chkSq i →
          RatQ.lt (c.cotPotential A i) (c.cotPotential A (c.nextIdx i))) := by
      intro i
      let fA : Square × Piece → RatQ := fun x =>
        if x.2.owner == A && c.isMovableNonStaring x.2 x.1 then c.cotScore A x.1 else RatQ.zero
      have hchk_i_ne := c.chkSq_not_on_king_line i
      by_cases hturn : (c.pos i).turn = B
      · have hB_direct : c.chkSq (c.nextIdx i) = moveDest (c.mv i) ∧
            RatQ.eqv (sumBoardQ fA (c.pos (c.nextIdx i)).board) (sumBoardQ fA (c.pos i).board) := by
          cases hm : c.mv i with
          | drop dk t =>
            have hatt := (c.drop_direct_check hm).1
            have hst := (c.drop_direct_check hm).2
            have hgt : Board.get (c.pos (c.nextIdx i)).board t =
                some { owner := (c.pos i).turn, kind := dk, promoted := false } := by
              rw [c.step_eq i, hm]; simp only [applyRawMove]
              exact board_get_set_eq (c.valid i).wf t _
            have hchk_eq : c.chkSq (c.nextIdx i) = t := by
              have ho : ({ owner := (c.pos i).turn, kind := dk, promoted := false } : Piece).owner =
                  (c.pos (c.nextIdx i)).turn.opponent := by
                rw [c.turn_next i, Player.opponent_opponent]
              exact (c.chkSq_unique hgt ho (by simpa [c.turn_next i] using hatt)).symm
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
            refine ⟨by simpa [moveDest] using hchk_eq, ?_⟩
            rw [c.step_eq i, hm]; simp only [applyRawMove]
            have hs := sumBoardQ_set_eqv (c.valid i).wf t
              (some { owner := (c.pos i).turn, kind := dk, promoted := false }) fA
            rw [ht_none] at hs; dsimp only at hs
            have hf0 : fA (t, { owner := (c.pos i).turn, kind := dk, promoted := false }) = RatQ.zero := by
              simp [fA, isMovableNonStaring, hst]
            rw [hf0] at hs
            exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv _))
              (RatQ.eqv_trans hs (RatQ.add_zero_eqv _))
          | move f t pr =>
            obtain ⟨mp, hf, hown, hne, _, _⟩ := c.move_legal_info hm
            have hst : c.stares mp f = true := by
              cases h : c.stares mp f with
              | true => rfl
              | false => exact (hB ⟨i, f, t, pr, mp, hturn, hm, hf, h⟩).elim
            have hatt := (c.staring_move_direct_check hm hf hst).1
            have hst' := (c.staring_move_direct_check hm hf hst).2
            have hgt : Board.get (c.pos (c.nextIdx i)).board t =
                some { mp with promoted := if pr then true else mp.promoted } := by
              rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
              exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
            have hchk_eq : c.chkSq (c.nextIdx i) = t := by
              have ho : ({ mp with promoted := if pr then true else mp.promoted } : Piece).owner =
                  (c.pos (c.nextIdx i)).turn.opponent := by
                dsimp; rw [hown, c.turn_next i, Player.opponent_opponent]
              exact (c.chkSq_unique hgt ho (by simpa [c.turn_next i] using hatt)).symm
            refine ⟨by simpa [moveDest] using hchk_eq, ?_⟩
            rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
            have hs1 := sumBoardQ_set_eqv (c.valid i).wf f none fA
            have hs2 := sumBoardQ_set_eqv (boardWF_set (c.valid i).wf f none) t
              (some { mp with promoted := if pr then true else mp.promoted }) fA
            rw [hf] at hs1
            rw [board_get_set_ne (c.valid i).wf (Ne.symm hne) none] at hs2
            dsimp only at hs1 hs2
            have hf1 : fA (f, mp) = RatQ.zero := by simp [fA, isMovableNonStaring, hst]
            have hf2 : fA (t, { mp with promoted := if pr then true else mp.promoted }) = RatQ.zero := by
              simp only [fA, isMovableNonStaring, hst', Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            have hcap0 : (match Board.get (c.pos i).board t with
                | some p => fA (t, p) | none => RatQ.zero) = RatQ.zero := by
              cases ht : Board.get (c.pos i).board t with
              | none => rfl
              | some cap => simp [fA, isMovableNonStaring, c.nonStaring_never_captured hm ht]
            rw [hf1] at hs1; rw [hf2, hcap0] at hs2
            have heq1 := RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv _))
              (RatQ.eqv_trans hs1 (RatQ.add_zero_eqv _))
            have heq2 := RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv _))
              (RatQ.eqv_trans hs2 (RatQ.add_zero_eqv _))
            exact RatQ.eqv_trans heq2 heq1
        have hcot_eq : RatQ.eqv (c.cotScore A (c.chkSq (c.nextIdx i))) (c.cotScore A (c.chkSq i)) := by
          rw [hB_direct.1]
          rcases c.move_dest_resolves_check i with heq | hbet
          · rw [heq]; exact RatQ.eqv_refl _
          · rw [hturn, ← hAB] at hbet
            exact c.cotScore_betweenOpen_K hbet hchk_i_ne
        have hpot_eq : RatQ.eqv (c.cotPotential A (c.nextIdx i)) (c.cotPotential A i) :=
          RatQ.add_eqv_add hB_direct.2 hcot_eq
        refine ⟨RatQ.le_of_eqv (RatQ.eqv_symm hpot_eq), fun hA _ => ?_⟩
        rw [hturn] at hA; exact (Player.opponent_ne B hA.symm).elim
      · have hA : (c.pos i).turn = A := by
          cases h1 : (c.pos i).turn <;> cases h2 : B <;> simp_all [A, Player.opponent]
        have hcot_dest : RatQ.le (c.cotScore A (c.chkSq i)) (c.cotScore A (moveDest (c.mv i))) ∧
            (moveDest (c.mv i) ≠ c.chkSq i →
              RatQ.lt (c.cotScore A (c.chkSq i)) (c.cotScore A (moveDest (c.mv i)))) := by
          rcases c.move_dest_resolves_check i with heq | hbet
          · rw [heq]; exact ⟨RatQ.le_refl _, fun h => (h rfl).elim⟩
          · rw [hA] at hbet
            have hlt := c.cotScore_betweenOpen_L_lt hbet hchk_i_ne
            exact ⟨RatQ.le_of_lt hlt, fun _ => hlt⟩
        have hkey_eqv : RatQ.eqv
            (RatQ.add (c.cotPotential A (c.nextIdx i)) (c.cotScore A (c.chkSq i)))
            (RatQ.add (c.cotPotential A i) (c.cotScore A (moveDest (c.mv i)))) := by
          cases hm : c.mv i with
          | drop dk t =>
            have hatt := (c.drop_direct_check hm).1
            have hst := (c.drop_direct_check hm).2
            have hgt : Board.get (c.pos (c.nextIdx i)).board t =
                some { owner := (c.pos i).turn, kind := dk, promoted := false } := by
              rw [c.step_eq i, hm]; simp only [applyRawMove]
              exact board_get_set_eq (c.valid i).wf t _
            have hchk_eq : c.chkSq (c.nextIdx i) = t := by
              have ho : ({ owner := (c.pos i).turn, kind := dk, promoted := false } : Piece).owner =
                  (c.pos (c.nextIdx i)).turn.opponent := by
                rw [c.turn_next i, Player.opponent_opponent]
              exact (c.chkSq_unique hgt ho (by simpa [c.turn_next i] using hatt)).symm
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
            have hsum_eq : RatQ.eqv (sumBoardQ fA (c.pos (c.nextIdx i)).board) (sumBoardQ fA (c.pos i).board) := by
              rw [c.step_eq i, hm]; simp only [applyRawMove]
              have hs := sumBoardQ_set_eqv (c.valid i).wf t
                (some { owner := (c.pos i).turn, kind := dk, promoted := false }) fA
              rw [ht_none] at hs; dsimp only at hs
              have hf0 : fA (t, { owner := (c.pos i).turn, kind := dk, promoted := false }) = RatQ.zero := by
                simp [fA, isMovableNonStaring, hst]
              rw [hf0] at hs
              exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv _))
                (RatQ.eqv_trans hs (RatQ.add_zero_eqv _))
            unfold cotPotential; dsimp only [moveDest]; rw [hchk_eq]
            exact RatQ.eqv_trans (RatQ.add_assoc_eqv _ _ _)
              (RatQ.eqv_trans (RatQ.add_eqv_add hsum_eq (RatQ.add_comm_eqv _ _))
                (RatQ.eqv_symm (RatQ.add_assoc_eqv _ _ _)))
          | move f t pr =>
            obtain ⟨mp, hf, hown, hne, _, _⟩ := c.move_legal_info hm
            have hs1 := sumBoardQ_set_eqv (c.valid i).wf f none fA
            have hs2 := sumBoardQ_set_eqv (boardWF_set (c.valid i).wf f none) t
              (some { mp with promoted := if pr then true else mp.promoted }) fA
            rw [hf] at hs1
            rw [board_get_set_ne (c.valid i).wf (Ne.symm hne) none] at hs2
            dsimp only at hs1 hs2
            have hcap0 : (match Board.get (c.pos i).board t with
                | some p => fA (t, p) | none => RatQ.zero) = RatQ.zero := by
              cases ht : Board.get (c.pos i).board t with
              | none => rfl
              | some cap => simp [fA, isMovableNonStaring, c.nonStaring_never_captured hm ht]
            rw [hcap0] at hs2
            have hstep_b : (c.pos (c.nextIdx i)).board =
                Board.set (Board.set (c.pos i).board f none) t
                  (some { mp with promoted := if pr then true else mp.promoted }) := by
              rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
            cases hst : c.stares mp f with
            | true =>
              have hatt := (c.staring_move_direct_check hm hf hst).1
              have hst' := (c.staring_move_direct_check hm hf hst).2
              have hgt : Board.get (c.pos (c.nextIdx i)).board t =
                  some { mp with promoted := if pr then true else mp.promoted } := by
                rw [hstep_b]; exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
              have hchk_eq : c.chkSq (c.nextIdx i) = t := by
                have ho : ({ mp with promoted := if pr then true else mp.promoted } : Piece).owner =
                    (c.pos (c.nextIdx i)).turn.opponent := by
                  dsimp; rw [hown, c.turn_next i, Player.opponent_opponent]
                exact (c.chkSq_unique hgt ho (by simpa [c.turn_next i] using hatt)).symm
              have hf1 : fA (f, mp) = RatQ.zero := by simp [fA, isMovableNonStaring, hst]
              have hf2 : fA (t, { mp with promoted := if pr then true else mp.promoted }) = RatQ.zero := by
                simp only [fA, isMovableNonStaring, hst', Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              rw [hf1] at hs1; rw [hf2] at hs2
              have hsum_eq : RatQ.eqv (sumBoardQ fA (c.pos (c.nextIdx i)).board) (sumBoardQ fA (c.pos i).board) := by
                rw [hstep_b]
                have heq1 := RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv _))
                  (RatQ.eqv_trans hs1 (RatQ.add_zero_eqv _))
                have heq2 := RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv _))
                  (RatQ.eqv_trans hs2 (RatQ.add_zero_eqv _))
                exact RatQ.eqv_trans heq2 heq1
              unfold cotPotential; dsimp only [moveDest]; rw [hchk_eq]
              exact RatQ.eqv_trans (RatQ.add_assoc_eqv _ _ _)
                (RatQ.eqv_trans (RatQ.add_eqv_add hsum_eq (RatQ.add_comm_eqv _ _))
                  (RatQ.eqv_symm (RatQ.add_assoc_eqv _ _ _)))
            | false =>
              have hpr := c.nonStaring_never_promotes hm hf hst
              subst hpr
              have hmp_id : ({ mp with promoted := if false then true else mp.promoted } : Piece) = mp := by
                cases mp; rfl
              rw [hmp_id] at hs2 hstep_b
              obtain ⟨hmov_f, hmov_t⟩ := c.nonStaring_move_endpoints_movable hm hf hst
              obtain ⟨qSq, q, hqg, hqo, hqa, hqbet, _, _, _, _⟩ :=
                c.nonStaring_move_unique_checker hm hf hst
              have hchk_eq : c.chkSq (c.nextIdx i) = qSq := by
                have ho : q.owner = (c.pos (c.nextIdx i)).turn.opponent := by
                  rw [hqo, c.turn_next i, Player.opponent_opponent]
                exact (c.chkSq_unique hqg ho (by simpa [c.turn_next i] using hqa)).symm
              have hq_ne : c.crossKL qSq ≠ 0 := by rw [← hchk_eq]; exact c.chkSq_not_on_king_line (c.nextIdx i)
              rw [hA] at hqbet
              have hcot_qf : RatQ.eqv (c.cotScore A (c.chkSq (c.nextIdx i))) (c.cotScore A f) := by
                rw [hchk_eq]; exact RatQ.eqv_symm (c.cotScore_betweenOpen_K hqbet hq_ne)
              have hf1 : fA (f, mp) = c.cotScore A f := by simp [fA, hown, hA, hmov_f]
              have hf2 : fA (t, mp) = c.cotScore A t := by simp [fA, hown, hA, hmov_t]
              rw [hf1] at hs1; rw [hf2] at hs2
              have hsum_rel : RatQ.eqv
                  (RatQ.add (sumBoardQ fA (c.pos (c.nextIdx i)).board) (c.cotScore A f))
                  (RatQ.add (sumBoardQ fA (c.pos i).board) (c.cotScore A t)) := by
                rw [hstep_b]
                have h2' := RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv _)) hs2
                have h1' := RatQ.eqv_trans hs1 (RatQ.add_zero_eqv _)
                exact RatQ.eqv_trans (RatQ.add_eqv_add h2' (RatQ.eqv_refl _))
                  (RatQ.eqv_trans (RatQ.add_assoc_eqv _ _ _)
                    (RatQ.eqv_trans (RatQ.add_eqv_add (RatQ.eqv_refl _) (RatQ.add_comm_eqv _ _))
                      (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv _ _ _))
                        (RatQ.add_eqv_add h1' (RatQ.eqv_refl _)))))
              unfold cotPotential; dsimp only [moveDest]
              exact RatQ.eqv_trans
                (RatQ.add_eqv_add (RatQ.add_eqv_add (RatQ.eqv_refl _) hcot_qf) (RatQ.eqv_refl _))
                (RatQ.eqv_trans (RatQ.add_eqv_add hsum_rel (RatQ.eqv_refl _))
                  (RatQ.eqv_trans (RatQ.add_assoc_eqv _ _ _)
                    (RatQ.eqv_trans (RatQ.add_eqv_add (RatQ.eqv_refl _) (RatQ.add_comm_eqv _ _))
                      (RatQ.eqv_symm (RatQ.add_assoc_eqv _ _ _)))))
        constructor
        · apply RatQ.le_of_add_le_add_right (c := c.cotScore A (c.chkSq i))
          exact RatQ.le_trans (RatQ.add_le_add_left (c.cotPotential A i) hcot_dest.1)
            (RatQ.le_of_eqv (RatQ.eqv_symm hkey_eqv))
        · intro _ hne_dest
          apply RatQ.lt_of_add_lt_add_right (c := c.cotScore A (c.chkSq i))
          exact RatQ.lt_of_lt_of_le (RatQ.add_lt_add_left (c.cotPotential A i) (hcot_dest.2 hne_dest))
            (RatQ.le_of_eqv (RatQ.eqv_symm hkey_eqv))
    have hA_always_cap : ∀ i : Fin c.len, (c.pos i).turn = A → moveDest (c.mv i) = c.chkSq i := by
      intro i hAi
      by_cases heq : moveDest (c.mv i) = c.chkSq i
      · exact heq
      · exfalso
        have hlt1 := (hstep_le i).2 hAi heq
        have hiter : ∀ k : Nat, RatQ.le (c.cotPotential A (c.nextIdx i))
            (c.cotPotential A (c.stepFwd (c.nextIdx i) k)) := by
          intro k
          induction k with
          | zero => rw [c.stepFwd_zero]; exact RatQ.le_refl _
          | succ k ih =>
            rw [c.stepFwd_succ]
            exact RatQ.le_trans ih (hstep_le _).1
        have hle_back := hiter (c.len - 1)
        have hback_eq : c.stepFwd (c.nextIdx i) (c.len - 1) = i := by
          have hlen := c.hlen
          apply Fin.ext; dsimp [stepFwd, nextIdx]
          have : ((i.val + 1) % c.len + (c.len - 1)) % c.len = (i.val + 1 + (c.len - 1)) % c.len := by
            rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
          rw [this]
          have : i.val + 1 + (c.len - 1) = i.val + c.len := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [hback_eq] at hle_back
        exact RatQ.lt_irrefl _ (RatQ.lt_of_lt_of_le hlt1 hle_back)
    have hhand_step : ∀ i : Fin c.len,
        handTotal (c.pos (c.nextIdx i)) A =
          handTotal (c.pos i) A + if (c.pos i).turn = A then 1 else 0 := by
      intro i
      by_cases hAi : (c.pos i).turn = A
      · simp only [hAi, ↓reduceIte]
        have hdest := hA_always_cap i hAi
        obtain ⟨q, hqg, hqo, hqa, _⟩ := c.chkSq_spec i
        have hq_not_king : q.kind ≠ .king := by
          intro hk
          have hprom := c.king_unpromoted hqg hk
          have hksq := c.kingSq_eq_of_mem hqg hqo hk
          rw [c.kings_immobile i] at hksq
          change c.chkSq i = c.kingOf (c.pos i).turn.opponent at hksq
          rw [hksq] at hqa
          unfold pieceAttacks at hqa
          have hd := c.kings_dist_ge_two (c.pos i).turn
          simp [hprom, hk] at hqa; omega
        rw [c.step_eq i, hAi]
        cases hm : c.mv i with
        | drop dk t =>
          exfalso
          have ht_eq : t = c.chkSq i := by simpa [moveDest, hm] using hdest
          have hleg := c.legal i; rw [hm, ht_eq] at hleg
          simp only [isBasicLegal] at hleg
          by_cases h1 : dk == .king
          · simp [h1] at hleg
          · by_cases h2 : ((c.pos i).handOf (c.pos i).turn).count dk == 0
            · simp [h1, h2] at hleg
            · simp [h1, h2, hqg] at hleg
        | move f t pr =>
          have ht_eq : t = c.chkSq i := by simpa [moveDest, hm] using hdest
          obtain ⟨mp, hf, _, _, _, _⟩ := c.move_legal_info hm
          exact handTotal_applyRawMove_cap hf (ht_eq ▸ hqg) (hAi ▸ hqo) hq_not_king
      · simp only [hAi, ↓reduceIte, Nat.add_zero]
        have hBi : (c.pos i).turn = B := by
          cases h1 : (c.pos i).turn <;> cases h2 : B <;> simp_all [A, Player.opponent]
        rw [c.step_eq i, hBi]
        exact handTotal_applyRawMove_opp (c.pos i) B (c.mv i)
    obtain ⟨iA, hAiA⟩ := c.exists_turn A
    have h1 : handTotal (c.pos (c.nextIdx iA)) A = handTotal (c.pos iA) A + 1 := by
      simp only [hhand_step iA, hAiA, ↓reduceIte]
    have hge : ∀ k : Nat, handTotal (c.pos (c.nextIdx iA)) A ≤
        handTotal (c.pos (c.stepFwd (c.nextIdx iA) k)) A := by
      intro k
      induction k with
      | zero => rw [c.stepFwd_zero]; exact Nat.le_refl _
      | succ k ih =>
        rw [c.stepFwd_succ, hhand_step (c.stepFwd (c.nextIdx iA) k)]; omega
    have hback := hge (c.len - 1)
    have hback_eq : c.stepFwd (c.nextIdx iA) (c.len - 1) = iA := by
      have hlen := c.hlen
      apply Fin.ext; dsimp [stepFwd, nextIdx]
      have : ((iA.val + 1) % c.len + (c.len - 1)) % c.len = (iA.val + 1 + (c.len - 1)) % c.len := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
      rw [this]
      have : iA.val + 1 + (c.len - 1) = iA.val + c.len := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt iA.isLt]
    rw [hback_eq] at hback
    omega

end MutualCheckCycle
end MutualCheck
