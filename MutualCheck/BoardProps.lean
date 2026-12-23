import ShogiRules.BoardTheorems

namespace MutualCheck

open ShogiRules

/-!
# 盤面整形条件・駒数保存・直線経路（`pathClear`）の基礎補題

`ShogiRules.Board` の定義に対して、盤面の重複なし昇順不変条件 `Board.WF`、
正規将棋局面条件 `ValidPos`（先後玉各1枚・飛2枚以下・角2枚以下）、
および `pathClear`・`pieceAttacks` の幾何学的特徴付けを証明する。
-/

/-- 座標変換 `Square.toNat` の単射性 -/
theorem square_toNat_inj {s t : Square} (h : s.toNat = t.toNat) : s = t := by
  rcases s with ⟨⟨sf, hsf⟩, ⟨sr, hsr⟩⟩
  rcases t with ⟨⟨tf, htf⟩, ⟨tr, htr⟩⟩
  simp [Square.toNat] at h
  have hf : sf = tf := by omega
  have hr : sr = tr := by omega
  subst hf; subst hr; rfl

theorem square_toNat_ne {s t : Square} (h : s ≠ t) : s.toNat ≠ t.toNat :=
  fun heq => h (square_toNat_inj heq)

/-- 盤面が `Square.toNat` の狭義単調増加リストであること（各マス高々1駒） -/
def BoardWF (b : Board) : Prop :=
  b.Pairwise fun a b => a.1.toNat < b.1.toNat

theorem boardWF_nil : BoardWF [] := List.Pairwise.nil

private theorem board_set_mem_lt {b : Board} {s t : Square} {op : Option Piece} {q : Piece}
    (h : (t, q) ∈ Board.set b s op) :
    t = s ∨ ∃ q', (t, q') ∈ b := by
  induction b with
  | nil =>
    cases op with
    | none => simp [Board.set] at h
    | some p =>
      simp only [Board.set, List.mem_singleton, Prod.mk.injEq] at h
      exact Or.inl h.1
  | cons hd tl ih =>
    rcases hd with ⟨s', p'⟩
    simp only [Board.set] at h
    by_cases heq : s == s'
    · simp only [heq, ↓reduceIte] at h
      cases op with
      | none => exact Or.inr ⟨q, List.mem_cons_of_mem _ h⟩
      | some p =>
        rcases List.mem_cons.mp h with h1 | h2
        · exact Or.inl (Prod.mk.inj h1).1
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ h2⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : s.toNat < s'.toNat
      · simp only [hlt, ↓reduceIte] at h
        cases op with
        | none => exact Or.inr ⟨q, h⟩
        | some p =>
          rcases List.mem_cons.mp h with h1 | h2
          · exact Or.inl (Prod.mk.inj h1).1
          · exact Or.inr ⟨q, h2⟩
      · simp only [hlt, ↓reduceIte] at h
        rcases List.mem_cons.mp h with h1 | h2
        · exact Or.inr ⟨p', by cases h1; exact List.mem_cons_self⟩
        · rcases ih h2 with rfl | ⟨q', hq'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq'⟩

theorem boardWF_set {b : Board} (hwf : BoardWF b) (s : Square) (op : Option Piece) :
    BoardWF (Board.set b s op) := by
  induction b with
  | nil =>
    cases op <;> simp [Board.set, BoardWF]
  | cons hd tl ih =>
    rcases hd with ⟨s', p'⟩
    rcases List.pairwise_cons.mp hwf with ⟨hhead, htl⟩
    simp only [Board.set]
    by_cases heq : s == s'
    · have hs : s = s' := eq_of_beq heq
      subst hs
      simp only [beq_self_eq_true, ↓reduceIte]
      cases op with
      | none => exact htl
      | some p => exact List.pairwise_cons.mpr ⟨hhead, htl⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hne : s ≠ s' := fun h => heq (by simp [h])
      by_cases hlt : s.toNat < s'.toNat
      · simp only [hlt, ↓reduceIte]
        cases op with
        | none => exact List.pairwise_cons.mpr ⟨hhead, htl⟩
        | some p =>
          refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hhead, htl⟩⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hlt
          · exact Nat.lt_trans hlt (hhead x hx')
      · simp only [hlt, ↓reduceIte]
        have hgt : s'.toNat < s.toNat := by
          have := square_toNat_ne hne; omega
        refine List.pairwise_cons.mpr ⟨?_, ih htl⟩
        intro ⟨t, q⟩ hm
        rcases board_set_mem_lt hm with rfl | ⟨q', hq'⟩
        · exact hgt
        · exact hhead (t, q') hq'

theorem boardWF_ofList (xs : List (Square × Piece)) : BoardWF (Board.ofList xs) := by
  unfold Board.ofList
  suffices ∀ (acc : Board), BoardWF acc → BoardWF (xs.foldl (fun acc (s, p) => Board.set acc s (some p)) acc) from
    this [] boardWF_nil
  induction xs with
  | nil => intro acc h; exact h
  | cons hd tl ih =>
    intro acc h
    exact ih _ (boardWF_set h hd.1 (some hd.2))

theorem board_get_eq_some_iff {b : Board} (hwf : BoardWF b) {s : Square} {p : Piece} :
    Board.get b s = some p ↔ (s, p) ∈ b := by
  constructor
  · exact board_get_mem
  · intro hmem
    induction b with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨s', p'⟩
      rcases List.pairwise_cons.mp hwf with ⟨hhead, htl⟩
      simp only [Board.get]
      rcases List.mem_cons.mp hmem with h1 | h2
      · cases h1; simp
      · have hgt : s'.toNat < s.toNat := hhead (s, p) h2
        have hne : (s == s') = false := beq_false_of_ne (fun h => by subst h; omega)
        have hnotlt : ¬ s.toNat < s'.toNat := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hnotlt]
        exact ih htl h2

theorem board_mem_unique {b : Board} (hwf : BoardWF b) {s : Square} {p q : Piece}
    (hp : (s, p) ∈ b) (hq : (s, q) ∈ b) : p = q := by
  have h1 := (board_get_eq_some_iff hwf).mpr hp
  have h2 := (board_get_eq_some_iff hwf).mpr hq
  rw [h1] at h2
  exact Option.some.inj h2

theorem board_get_eq_none_iff {b : Board} (hwf : BoardWF b) {s : Square} :
    Board.get b s = none ↔ ∀ p, (s, p) ∉ b := by
  constructor
  · intro h p hp
    have := (board_get_eq_some_iff hwf).mpr hp
    rw [h] at this; cases this
  · intro h
    cases hg : Board.get b s with
    | none => rfl
    | some p => exact (h p (board_get_mem hg)).elim

theorem board_get_set_eq {b : Board} (hwf : BoardWF b) (s : Square) (op : Option Piece) :
    Board.get (Board.set b s op) s = op := by
  induction b with
  | nil =>
    cases op <;> simp [Board.set, Board.get]
  | cons hd tl ih =>
    rcases hd with ⟨s', p'⟩
    rcases List.pairwise_cons.mp hwf with ⟨hhead, htl⟩
    simp only [Board.set]
    by_cases heq : s == s'
    · have hs : s = s' := eq_of_beq heq
      subst hs
      simp only [beq_self_eq_true, ↓reduceIte]
      cases op with
      | none =>
        rw [board_get_eq_none_iff htl]
        intro p hp
        have := hhead (s, p) hp
        dsimp at this; omega
      | some p => simp [Board.get]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hne : s ≠ s' := fun h => heq (by simp [h])
      by_cases hlt : s.toNat < s'.toNat
      · simp only [hlt, ↓reduceIte]
        cases op with
        | none => simp [Board.get, heq, hlt]
        | some p => simp [Board.get]
      · simp only [hlt, ↓reduceIte, Board.get, heq]
        exact ih htl

theorem board_get_set_ne {b : Board} (hwf : BoardWF b) {s t : Square} (hne : t ≠ s)
    (op : Option Piece) :
    Board.get (Board.set b s op) t = Board.get b t := by
  induction b with
  | nil =>
    cases op with
    | none => rfl
    | some p =>
      simp only [Board.set, Board.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨s', p'⟩
    rcases List.pairwise_cons.mp hwf with ⟨hhead, htl⟩
    simp only [Board.set]
    by_cases heq : s == s'
    · have hs : s = s' := eq_of_beq heq
      subst hs
      simp only [beq_self_eq_true, ↓reduceIte]
      have htne : (t == s) = false := beq_false_of_ne hne
      cases op with
      | none =>
        simp only [Board.get, htne, Bool.false_eq_true, ↓reduceIte]
        by_cases htlt : t.toNat < s.toNat
        · simp only [htlt, ↓reduceIte]
          rw [board_get_eq_none_iff htl]
          intro p hp
          have := hhead (t, p) hp
          dsimp at this; omega
        · simp [htlt]
      | some p => simp [Board.get, htne]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : s.toNat < s'.toNat
      · simp only [hlt, ↓reduceIte]
        cases op with
        | none => rfl
        | some p =>
          simp only [Board.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          by_cases htlt : t.toNat < s.toNat
          · have htlt' : t.toNat < s'.toNat := Nat.lt_trans htlt hlt
            have hts' : (t == s') = false := beq_false_of_ne (fun h => by subst h; omega)
            simp [htlt, hts', htlt']
          · simp [htlt]
      · simp only [hlt, ↓reduceIte, Board.get]
        by_cases hts' : t == s'
        · simp [hts']
        · simp only [hts', Bool.false_eq_true, ↓reduceIte]
          by_cases htlt : t.toNat < s'.toNat
          · simp [htlt]
          · simp only [htlt, ↓reduceIte]
            exact ih htl

theorem boardWF_applyRawMove {pos : Position} (hwf : BoardWF pos.board) (actor : Player) (m : RawMove) :
    BoardWF (applyRawMove pos actor m).board := by
  cases m with
  | move f t pr =>
    simp only [applyRawMove]
    cases Board.get pos.board f with
    | none => exact hwf
    | some p => exact boardWF_set (boardWF_set hwf f none) t _
  | drop k t =>
    exact boardWF_set hwf t _

/-! ## `countP` の `Board.set` による変化公式 -/

private theorem countP_zero_of_all_gt {b : Board} (_hwf : BoardWF b) {s : Square}
    (hgt : ∀ x ∈ b, s.toNat < x.1.toNat) :
    (∀ p, (s, p) ∉ b) := by
  intro p hp
  have := hgt (s, p) hp
  dsimp at this; omega

theorem countP_set {b : Board} (hwf : BoardWF b) (s : Square) (op : Option Piece)
    (P : Square × Piece → Bool) :
    (Board.set b s op).countP P + (match Board.get b s with | some p => if P (s, p) then 1 else 0 | none => 0) =
    b.countP P + (match op with | some p => if P (s, p) then 1 else 0 | none => 0) := by
  induction b with
  | nil =>
    cases op <;> simp [Board.set, Board.get] <;> split <;> omega
  | cons hd tl ih =>
    rcases hd with ⟨s', p'⟩
    rcases List.pairwise_cons.mp hwf with ⟨hhead, htl⟩
    simp only [Board.set, Board.get]
    by_cases heq : s == s'
    · have hs : s = s' := eq_of_beq heq
      subst hs
      simp only [beq_self_eq_true, ↓reduceIte, List.countP_cons]
      cases op <;> simp [List.countP_cons] <;> split <;> split <;> omega
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : s.toNat < s'.toNat
      · simp only [hlt, ↓reduceIte]
        cases op <;> simp [List.countP_cons] <;> split <;> omega
      · simp only [hlt, ↓reduceIte, List.countP_cons]
        have hih := ih htl
        omega

/-! ## 駒数・玉数と正規将棋局面 `ValidPos` -/

def kingCount (b : Board) (pl : Player) : Nat :=
  b.countP fun (_, p) => p.owner == pl && p.kind == .king

def boardKindCount (b : Board) (k : PieceKind) : Nat :=
  b.countP fun (_, p) => p.kind == k

def totalKindCount (pos : Position) (k : PieceKind) : Nat :=
  boardKindCount pos.board k + pos.senteHand.count k + pos.goteHand.count k

/-- 正規の将棋局面が満たす最小条件：盤面重複なし、先後玉各1枚、玉・金の不正成なし、飛2枚以下、角2枚以下 -/
structure ValidPos (pos : Position) : Prop where
  wf : BoardWF pos.board
  senteKing : kingCount pos.board .sente = 1
  goteKing : kingCount pos.board .gote = 1
  noBadPromo : ∀ s p, (s, p) ∈ pos.board → p.promoted = true → p.kind.canPromote = true
  rooks : totalKindCount pos .rook ≤ 2
  bishops : totalKindCount pos .bishop ≤ 2

theorem kingCount_of_mem_unique {b : Board} (hwf : BoardWF b) {pl : Player}
    (hk : kingCount b pl = 1) {s t : Square} {ps pt : Piece}
    (hs : Board.get b s = some ps) (hps : ps.owner = pl ∧ ps.kind = .king)
    (ht : Board.get b t = some pt) (hpt : pt.owner = pl ∧ pt.kind = .king) :
    s = t := by
  by_cases heq : s = t
  · exact heq
  · exfalso
    have h1 : (Board.set b s none).countP (fun (_, p) => p.owner == pl && p.kind == .king) + 1 =
        b.countP (fun (_, p) => p.owner == pl && p.kind == .king) := by
      have hc := countP_set hwf s none (fun (_, p) => p.owner == pl && p.kind == .king)
      simpa [hs, hps.1, hps.2] using hc
    have hzero : (Board.set b s none).countP (fun (_, p) => p.owner == pl && p.kind == .king) = 0 := by
      unfold kingCount at hk; omega
    have hget : Board.get (Board.set b s none) t = some pt := by
      rw [board_get_set_ne hwf (Ne.symm heq) none]; exact ht
    have hmem : (t, pt) ∈ Board.set b s none := board_get_mem hget
    rw [List.countP_eq_zero] at hzero
    have := hzero (t, pt) hmem
    simp [hpt.1, hpt.2] at this

theorem kingSquare_eq_some_of_mem {b : Board} (hwf : BoardWF b) {pl : Player}
    (hk : kingCount b pl = 1) {s : Square} {p : Piece}
    (hs : Board.get b s = some p) (hp : p.owner = pl ∧ p.kind = .king) :
    kingSquare b pl = some s := by
  unfold kingSquare
  cases hf : b.find? (fun (_, x) => x.owner == pl && x.kind == .king) with
  | none =>
    exfalso
    have hmem := board_get_mem hs
    have := (List.find?_eq_none.mp hf) (s, p) hmem
    simp [hp.1, hp.2] at this
  | some pair =>
    rcases pair with ⟨t, q⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hgt := (board_get_eq_some_iff hwf).mpr hmem
    have hts : t = s := kingCount_of_mem_unique hwf hk hgt hpred hs hp
    simp [hts]

theorem kingSquare_some_of_count {b : Board} (hwf : BoardWF b) {pl : Player}
    (hk : kingCount b pl = 1) :
    ∃ s p, Board.get b s = some p ∧ p.owner = pl ∧ p.kind = .king ∧ kingSquare b pl = some s := by
  have hne : b.countP (fun (_, p) => p.owner == pl && p.kind == .king) ≠ 0 := by
    unfold kingCount at hk; omega
  have hex : ∃ x ∈ b, (x.2.owner == pl && x.2.kind == .king) = true := by
    cases hfind : b.find? (fun (_, p) => p.owner == pl && p.kind == .king) with
    | none =>
      exfalso
      have hz : b.countP (fun (_, p) => p.owner == pl && p.kind == .king) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have := (List.find?_eq_none.mp hfind) x hx
        simpa using this
      exact hne hz
    | some x =>
      have hx := List.find?_some hfind
      exact ⟨x, List.mem_of_find?_eq_some hfind, by simpa using hx⟩
  rcases hex with ⟨⟨s, p⟩, hmem, hpred⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  have hget := (board_get_eq_some_iff hwf).mpr hmem
  exact ⟨s, p, hget, hpred.1, hpred.2, kingSquare_eq_some_of_mem hwf hk hget hpred⟩

theorem hand_count_add_same (h : Hand) (k : PieceKind) (hk : k ≠ .king) :
    (h.add k).count k = h.count k + 1 := by
  cases k <;> simp [Hand.add, Hand.count] at hk ⊢

theorem hand_count_add_ne (h : Hand) {k k' : PieceKind} (hne : k ≠ k') :
    (h.add k).count k' = h.count k' := by
  cases k <;> cases k' <;> simp [Hand.add, Hand.count] at hne ⊢

theorem hand_count_sub_same (h : Hand) (k : PieceKind) (hk : k ≠ .king) :
    (h.sub k).count k = h.count k - 1 := by
  cases k <;> simp [Hand.sub, Hand.count] at hk ⊢

theorem hand_count_sub_ne (h : Hand) {k k' : PieceKind} (hne : k ≠ k') :
    (h.sub k).count k' = h.count k' := by
  cases k <;> cases k' <;> simp [Hand.sub, Hand.count] at hne ⊢

theorem totalKindCount_applyRawMove {pos : Position} (hwf : BoardWF pos.board)
    {m : RawMove} (hleg : isBasicLegal pos m = true)
    {k : PieceKind} (hk : k ≠ .king) :
    totalKindCount (applyRawMove pos pos.turn m) k = totalKindCount pos k := by
  cases m with
  | move f t pr =>
    simp only [isBasicLegal] at hleg
    cases hf : Board.get pos.board f with
    | none => simp [hf] at hleg
    | some mp =>
      simp only [hf] at hleg
      have hne_ft : f ≠ t := by
        intro heq; subst heq
        have : mp.owner == pos.turn := by
          by_cases h : mp.owner != pos.turn
          · simp [h] at hleg
          · simpa using h
        simp [hf, eq_of_beq this] at hleg
      have hwf1 := boardWF_set hwf f none
      have hget1_t : Board.get (Board.set pos.board f none) t = Board.get pos.board t :=
        board_get_set_ne hwf (Ne.symm hne_ft) none
      have hc1 := countP_set hwf f none (fun (_, p) => p.kind == k)
      have hc2 := countP_set hwf1 t (some { mp with promoted := if pr then true else mp.promoted })
        (fun (_, p) => p.kind == k)
      rw [hf] at hc1
      rw [hget1_t] at hc2
      simp only [totalKindCount, boardKindCount, applyRawMove, hf]
      cases ht : Board.get pos.board t with
      | none =>
        rw [ht] at hc2
        cases hturn : pos.turn <;> simp [Position.setHand, Position.handOf, hturn] at hc1 hc2 ⊢ <;> omega
      | some cap =>
        rw [ht] at hc2
        have hcap_own : cap.owner ≠ pos.turn := by
          by_cases hown : mp.owner != pos.turn
          · simp [hown] at hleg
          · simp only [hown, Bool.false_eq_true, ↓reduceIte, ht] at hleg
            by_cases hc : cap.owner != pos.turn
            · exact fun heq => by simp [heq] at hc
            · simp [hc] at hleg
        have hcap_bne : (cap.owner != pos.turn) = true := by
          simp [bne_iff_ne, hcap_own]
        simp only [hcap_bne, ↓reduceIte]
        by_cases hck : cap.kind = k
        · subst hck
          cases hturn : pos.turn
          · simp only [Position.setHand, Position.handOf, hturn, hand_count_add_same _ _ hk] at hc1 hc2 ⊢
            simp only [beq_self_eq_true, ↓reduceIte] at hc2; omega
          · simp only [Position.setHand, Position.handOf, hturn, hand_count_add_same _ _ hk] at hc1 hc2 ⊢
            simp only [beq_self_eq_true, ↓reduceIte] at hc2; omega
        · have hck_f : (cap.kind == k) = false := beq_false_of_ne hck
          cases hturn : pos.turn
          · simp only [Position.setHand, Position.handOf, hturn, hand_count_add_ne _ hck] at hc1 hc2 ⊢
            simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at hc2; omega
          · simp only [Position.setHand, Position.handOf, hturn, hand_count_add_ne _ hck] at hc1 hc2 ⊢
            simp only [hck_f, Bool.false_eq_true, ↓reduceIte] at hc2; omega
  | drop dk t =>
    simp only [isBasicLegal] at hleg
    have hdk_ne : dk ≠ .king := by
      intro heq; subst heq; simp at hleg
    have hcnt_pos : (pos.handOf pos.turn).count dk ≥ 1 := by
      by_cases h0 : (pos.handOf pos.turn).count dk == 0
      · simp [beq_false_of_ne hdk_ne, h0] at hleg
      · have : (pos.handOf pos.turn).count dk ≠ 0 := by simpa using h0
        omega
    have ht_none : Board.get pos.board t = none := by
      cases ht : Board.get pos.board t with
      | none => rfl
      | some _ =>
        have h0 : ((pos.handOf pos.turn).count dk == 0) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp [beq_false_of_ne hdk_ne, h0, ht] at hleg
    have hc := countP_set hwf t (some { owner := pos.turn, kind := dk, promoted := false })
      (fun (_, p) => p.kind == k)
    rw [ht_none] at hc
    simp only [totalKindCount, boardKindCount, applyRawMove]
    by_cases hdk : dk = k
    · subst hdk
      cases hturn : pos.turn
      · simp only [Position.setHand, Position.handOf, hturn, hand_count_sub_same _ _ hk] at hc hcnt_pos ⊢
        simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
      · simp only [Position.setHand, Position.handOf, hturn, hand_count_sub_same _ _ hk] at hc hcnt_pos ⊢
        simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
    · have hdk_f : (dk == k) = false := beq_false_of_ne hdk
      cases hturn : pos.turn
      · simp only [Position.setHand, Position.handOf, hturn, hand_count_sub_ne _ hdk] at hc ⊢
        simp only [hdk_f, Bool.false_eq_true, ↓reduceIte] at hc; omega
      · simp only [Position.setHand, Position.handOf, hturn, hand_count_sub_ne _ hdk] at hc ⊢
        simp only [hdk_f, Bool.false_eq_true, ↓reduceIte] at hc; omega

theorem kingCount_applyRawMove {pos : Position} (hv : ValidPos pos)
    {m : RawMove} (hleg : isBasicLegal pos m = true)
    (hnoOppCheck : inCheck pos pos.turn.opponent = false) (pl : Player) :
    kingCount (applyRawMove pos pos.turn m).board pl = 1 := by
  have hkpl : kingCount pos.board pl = 1 := by
    cases pl
    · exact hv.senteKing
    · exact hv.goteKing
  cases m with
  | move f t pr =>
    simp only [isBasicLegal] at hleg
    cases hf : Board.get pos.board f with
    | none => simp [hf] at hleg
    | some mp =>
      simp only [hf] at hleg
      have hmp_own : mp.owner = pos.turn := by
        by_cases h : mp.owner != pos.turn
        · simp [h] at hleg
        · simpa using h
      have hne_ft : f ≠ t := by
        intro heq; subst heq; simp [hf, hmp_own] at hleg
      have hatt : pieceAttacks pos.board mp f t = true := by
        by_cases hpa : pieceAttacks pos.board mp f t = true
        · exact hpa
        · have hpa_f : pieceAttacks pos.board mp f t = false := Bool.eq_false_iff.mpr hpa
          cases ht : Board.get pos.board t <;> simp [hmp_own, ht, hpa_f] at hleg
      have hcap_not_king : ∀ cap, Board.get pos.board t = some cap → cap.kind ≠ .king := by
        intro cap ht hck
        have hcap_own : cap.owner = pos.turn.opponent := by
          have hne : cap.owner ≠ pos.turn := by
            by_cases hc : cap.owner != pos.turn
            · exact fun h => by simp [h] at hc
            · simp [hmp_own, ht, hc] at hleg
          cases h1 : pos.turn <;> cases h2 : cap.owner <;> simp_all [Player.opponent]
        have hkopp : kingCount pos.board pos.turn.opponent = 1 := by
          cases hpt : pos.turn with
          | sente => exact hv.goteKing
          | gote => exact hv.senteKing
        have hks : kingSquare pos.board pos.turn.opponent = some t :=
          kingSquare_eq_some_of_mem hv.wf hkopp ht ⟨hcap_own, hck⟩
        have hchk : inCheck pos pos.turn.opponent = true := by
          unfold inCheck
          rw [hks]
          unfold isAttackedBy
          rw [List.any_eq_true]
          refine ⟨(f, mp), board_get_mem hf, ?_⟩
          simp [hmp_own, Player.opponent_opponent, hatt]
        rw [hnoOppCheck] at hchk; cases hchk
      have hwf1 := boardWF_set hv.wf f none
      have hget1_t : Board.get (Board.set pos.board f none) t = Board.get pos.board t :=
        board_get_set_ne hv.wf (Ne.symm hne_ft) none
      have hc1 := countP_set hv.wf f none (fun (_, p) => p.owner == pl && p.kind == .king)
      have hc2 := countP_set hwf1 t (some { mp with promoted := if pr then true else mp.promoted })
        (fun (_, p) => p.owner == pl && p.kind == .king)
      rw [hf] at hc1
      rw [hget1_t] at hc2
      simp only [kingCount, applyRawMove, hf]
      cases ht : Board.get pos.board t with
      | none =>
        rw [ht] at hc2
        simp only [Nat.add_zero] at hc1 hc2
        have h1 : (Board.set pos.board f none).countP (fun (_, p) => p.owner == pl && p.kind == .king) +
            (if (mp.owner == pl && mp.kind == .king) = true then 1 else 0) =
            pos.board.countP (fun (_, p) => p.owner == pl && p.kind == .king) := hc1
        have h2 : ((Board.set pos.board f none).set t
            (some { mp with promoted := if pr then true else mp.promoted })).countP
            (fun (_, p) => p.owner == pl && p.kind == .king) =
            (Board.set pos.board f none).countP (fun (_, p) => p.owner == pl && p.kind == .king) +
            (if (mp.owner == pl && mp.kind == .king) = true then 1 else 0) := hc2
        unfold kingCount at hkpl; exact h2.trans (h1.trans hkpl)
      | some cap =>
        rw [ht] at hc2
        have hnk := beq_false_of_ne (hcap_not_king cap ht)
        simp only [hnk, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2
        have h1 : (Board.set pos.board f none).countP (fun (_, p) => p.owner == pl && p.kind == .king) +
            (if (mp.owner == pl && mp.kind == .king) = true then 1 else 0) =
            pos.board.countP (fun (_, p) => p.owner == pl && p.kind == .king) := hc1
        have h2 : ((Board.set pos.board f none).set t
            (some { mp with promoted := if pr then true else mp.promoted })).countP
            (fun (_, p) => p.owner == pl && p.kind == .king) =
            (Board.set pos.board f none).countP (fun (_, p) => p.owner == pl && p.kind == .king) +
            (if (mp.owner == pl && mp.kind == .king) = true then 1 else 0) := hc2
        unfold kingCount at hkpl; exact h2.trans (h1.trans hkpl)
  | drop dk t =>
    simp only [isBasicLegal] at hleg
    have hdk_ne : dk ≠ .king := by intro h; subst h; simp at hleg
    have ht_none : Board.get pos.board t = none := by
      cases ht : Board.get pos.board t with
      | none => rfl
      | some _ =>
        by_cases h0 : (pos.handOf pos.turn).count dk == 0
        · simp [beq_false_of_ne hdk_ne, h0] at hleg
        · simp [beq_false_of_ne hdk_ne, h0, ht] at hleg
    have hc := countP_set hv.wf t (some { owner := pos.turn, kind := dk, promoted := false })
      (fun (_, p) => p.owner == pl && p.kind == .king)
    rw [ht_none] at hc
    simp only [kingCount, applyRawMove]
    simp only [beq_false_of_ne hdk_ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
    unfold kingCount at hkpl; exact hc.trans hkpl

theorem noBadPromo_applyRawMove {pos : Position} (hv : ValidPos pos)
    {m : RawMove} (hleg : isBasicLegal pos m = true) :
    ∀ s p, (s, p) ∈ (applyRawMove pos pos.turn m).board → p.promoted = true → p.kind.canPromote = true := by
  intro s p hmem hprom
  have hwf' := boardWF_applyRawMove hv.wf pos.turn m
  have hget := (board_get_eq_some_iff hwf').mpr hmem
  cases m with
  | move f t pr =>
    simp only [applyRawMove] at hget
    cases hf : Board.get pos.board f with
    | none => simp [isBasicLegal, hf] at hleg
    | some mp =>
      rw [hf] at hget
      have hwf1 := boardWF_set hv.wf f none
      by_cases hst : s = t
      · subst hst
        rw [board_get_set_eq hwf1 s] at hget
        have hpeq := Option.some.inj hget
        cases pr with
        | false =>
          have hmp_p : mp.promoted = true := by rw [← hpeq] at hprom; simpa using hprom
          have hk : p.kind = mp.kind := by rw [← hpeq]
          rw [hk]
          exact hv.noBadPromo f mp (board_get_mem hf) hmp_p
        | true =>
          simp only [isBasicLegal, hf] at hleg
          have hcan : mp.kind.canPromote = true := by
            by_cases hc : mp.kind.canPromote = true
            · exact hc
            · have hcf : mp.kind.canPromote = false := Bool.eq_false_iff.mpr hc
              cases h1 : mp.owner != pos.turn <;>
                cases ht : Board.get pos.board s <;>
                cases h2 : pieceAttacks pos.board mp f s <;>
                simp [hcf, h1, ht, h2] at hleg
          have hk : p.kind = mp.kind := by rw [← hpeq]
          rw [hk]; exact hcan
      · rw [board_get_set_ne hwf1 hst] at hget
        by_cases hsf : s = f
        · subst hsf; rw [board_get_set_eq hv.wf s none] at hget; cases hget
        · rw [board_get_set_ne hv.wf hsf none] at hget
          exact hv.noBadPromo s p (board_get_mem hget) hprom
  | drop dk t =>
    simp only [applyRawMove] at hget
    by_cases hst : s = t
    · subst hst
      rw [board_get_set_eq hv.wf s] at hget
      have hpeq := Option.some.inj hget
      rw [← hpeq] at hprom; cases hprom
    · rw [board_get_set_ne hv.wf hst] at hget
      exact hv.noBadPromo s p (board_get_mem hget) hprom

theorem validPos_applyRawMove {pos : Position} (hv : ValidPos pos)
    {m : RawMove} (hleg : isBasicLegal pos m = true)
    (hnoOppCheck : inCheck pos pos.turn.opponent = false) :
    ValidPos (applyRawMove pos pos.turn m) where
  wf := boardWF_applyRawMove hv.wf pos.turn m
  senteKing := kingCount_applyRawMove hv hleg hnoOppCheck .sente
  goteKing := kingCount_applyRawMove hv hleg hnoOppCheck .gote
  noBadPromo := noBadPromo_applyRawMove hv hleg
  rooks := by
    rw [totalKindCount_applyRawMove hv.wf hleg (by decide)]
    exact hv.rooks
  bishops := by
    rw [totalKindCount_applyRawMove hv.wf hleg (by decide)]
    exact hv.bishops

/-! ## 平手初期局面が `ValidPos` を満たすことの確認 -/

def hirateInit : Position :=
  { board := Board.ofList [
      -- 後手1段目
      (sq 1 1, ⟨.gote, .lance, false⟩), (sq 2 1, ⟨.gote, .knight, false⟩),
      (sq 3 1, ⟨.gote, .silver, false⟩), (sq 4 1, ⟨.gote, .gold, false⟩),
      (sq 5 1, ⟨.gote, .king, false⟩), (sq 6 1, ⟨.gote, .gold, false⟩),
      (sq 7 1, ⟨.gote, .silver, false⟩), (sq 8 1, ⟨.gote, .knight, false⟩),
      (sq 9 1, ⟨.gote, .lance, false⟩),
      -- 後手2段目
      (sq 2 2, ⟨.gote, .bishop, false⟩), (sq 8 2, ⟨.gote, .rook, false⟩),
      -- 後手3段目（歩）
      (sq 1 3, ⟨.gote, .pawn, false⟩), (sq 2 3, ⟨.gote, .pawn, false⟩),
      (sq 3 3, ⟨.gote, .pawn, false⟩), (sq 4 3, ⟨.gote, .pawn, false⟩),
      (sq 5 3, ⟨.gote, .pawn, false⟩), (sq 6 3, ⟨.gote, .pawn, false⟩),
      (sq 7 3, ⟨.gote, .pawn, false⟩), (sq 8 3, ⟨.gote, .pawn, false⟩),
      (sq 9 3, ⟨.gote, .pawn, false⟩),
      -- 先手7段目（歩）
      (sq 1 7, ⟨.sente, .pawn, false⟩), (sq 2 7, ⟨.sente, .pawn, false⟩),
      (sq 3 7, ⟨.sente, .pawn, false⟩), (sq 4 7, ⟨.sente, .pawn, false⟩),
      (sq 5 7, ⟨.sente, .pawn, false⟩), (sq 6 7, ⟨.sente, .pawn, false⟩),
      (sq 7 7, ⟨.sente, .pawn, false⟩), (sq 8 7, ⟨.sente, .pawn, false⟩),
      (sq 9 7, ⟨.sente, .pawn, false⟩),
      -- 先手8段目
      (sq 2 8, ⟨.sente, .rook, false⟩), (sq 8 8, ⟨.sente, .bishop, false⟩),
      -- 先手9段目
      (sq 1 9, ⟨.sente, .lance, false⟩), (sq 2 9, ⟨.sente, .knight, false⟩),
      (sq 3 9, ⟨.sente, .silver, false⟩), (sq 4 9, ⟨.sente, .gold, false⟩),
      (sq 5 9, ⟨.sente, .king, false⟩), (sq 6 9, ⟨.sente, .gold, false⟩),
      (sq 7 9, ⟨.sente, .silver, false⟩), (sq 8 9, ⟨.sente, .knight, false⟩),
      (sq 9 9, ⟨.sente, .lance, false⟩)
    ]
    senteHand := Hand.empty
    goteHand := Hand.empty
    turn := .sente }

theorem hirateInit_valid : ValidPos hirateInit where
  wf := boardWF_ofList _
  senteKing := by decide
  goteKing := by decide
  noBadPromo := by
    have hall : hirateInit.board.all (fun (_, p) => !p.promoted || p.kind.canPromote) = true := by decide
    intro s p hmem hprom
    have h := List.all_eq_true.mp hall (s, p) hmem
    simpa [hprom] using h
  rooks := by decide
  bishops := by decide

/-! ## 8方向線分 `betweenOpen` と `pathClear` / `pieceAttacks` の特徴付け -/

/-- `a` から `b` へのベクトルが8方向（縦・横・斜め）であること -/
def onEightRay (a b : Square) : Prop :=
  let dx : Int := (b.file.val : Int) - (a.file.val : Int)
  let dy : Int := (b.rank.val : Int) - (a.rank.val : Int)
  (dx = 0 ∨ dy = 0 ∨ dx.natAbs = dy.natAbs) ∧ a ≠ b

/-- `c` が `a` と `b` を結ぶ8方向線分の厳密な内部（端点を含まない）にあること -/
def betweenOpen (a b c : Square) : Prop :=
  let dx : Int := (b.file.val : Int) - (a.file.val : Int)
  let dy : Int := (b.rank.val : Int) - (a.rank.val : Int)
  let steps := max dx.natAbs dy.natAbs
  (dx = 0 ∨ dy = 0 ∨ dx.natAbs = dy.natAbs) ∧
  ∃ k : Nat, 1 ≤ k ∧ k < steps ∧
    (c.file.val : Int) = (a.file.val : Int) + (k : Int) * signInt dx ∧
    (c.rank.val : Int) = (a.rank.val : Int) + (k : Int) * signInt dy

theorem betweenOpen_symm {a b c : Square} (h : betweenOpen a b c) : betweenOpen b a c := by
  rcases h with ⟨hray, k, hk1, hklt, hcf, hcr⟩
  have hsteps_eq : max (((a.file.val : Int) - b.file.val).natAbs) (((a.rank.val : Int) - b.rank.val).natAbs) =
      max (((b.file.val : Int) - a.file.val).natAbs) (((b.rank.val : Int) - a.rank.val).natAbs) := by omega
  let steps := max (((b.file.val : Int) - a.file.val).natAbs) (((b.rank.val : Int) - a.rank.val).natAbs)
  refine ⟨by omega, steps - k, by omega, by omega, ?_, ?_⟩
  · have hcast : (↑(steps - k) : Int) = (steps : Int) - (k : Int) := by omega
    rw [hcast]
    by_cases h1 : (b.file.val : Int) - a.file.val > 0
    · have h2 : ¬ ((a.file.val : Int) - b.file.val > 0) := by omega
      have h3 : (a.file.val : Int) - b.file.val < 0 := by omega
      simp only [signInt, h1, h2, h3, ↓reduceIte] at hcf ⊢
      omega
    · by_cases h2 : (b.file.val : Int) - a.file.val < 0
      · have h3 : (a.file.val : Int) - b.file.val > 0 := by omega
        simp only [signInt, h1, h2, h3, ↓reduceIte] at hcf ⊢
        omega
      · have h3 : ¬ ((a.file.val : Int) - b.file.val > 0) := by omega
        have h4 : ¬ ((a.file.val : Int) - b.file.val < 0) := by omega
        simp only [signInt, h1, h2, h3, h4, ↓reduceIte] at hcf ⊢
        omega
  · have hcast : (↑(steps - k) : Int) = (steps : Int) - (k : Int) := by omega
    rw [hcast]
    by_cases h1 : (b.rank.val : Int) - a.rank.val > 0
    · have h2 : ¬ ((a.rank.val : Int) - b.rank.val > 0) := by omega
      have h3 : (a.rank.val : Int) - b.rank.val < 0 := by omega
      simp only [signInt, h1, h2, h3, ↓reduceIte] at hcr ⊢
      omega
    · by_cases h2 : (b.rank.val : Int) - a.rank.val < 0
      · have h3 : (a.rank.val : Int) - b.rank.val > 0 := by omega
        simp only [signInt, h1, h2, h3, ↓reduceIte] at hcr ⊢
        omega
      · have h3 : ¬ ((a.rank.val : Int) - b.rank.val > 0) := by omega
        have h4 : ¬ ((a.rank.val : Int) - b.rank.val < 0) := by omega
        simp only [signInt, h1, h2, h3, h4, ↓reduceIte] at hcr ⊢
        omega

private theorem pathClearAux_iff (b : Board) (f r df dr : Int) (fuel : Nat)
    (hbounds : ∀ j : Nat, 1 ≤ j → j ≤ fuel →
      0 ≤ f + j * df ∧ f + j * df < 9 ∧ 0 ≤ r + j * dr ∧ r + j * dr < 9) :
    pathClearAux b f r df dr fuel = true ↔
      ∀ (j : Nat), 1 ≤ j → j ≤ fuel → ∀ (c : Square),
        (c.file.val : Int) = f + j * df → (c.rank.val : Int) = r + j * dr →
        Board.get b c = none := by
  induction fuel generalizing f r with
  | zero =>
    simp only [pathClearAux, true_iff]
    intro j hj1 hj2; omega
  | succ fuel ih =>
    unfold pathClearAux
    have hb1 := hbounds 1 (by omega) (by omega)
    have hb1' : 0 ≤ f + df ∧ f + df < 9 ∧ 0 ≤ r + dr ∧ r + dr < 9 := by
      simpa using hb1
    simp only [hb1', and_self, ↓reduceDIte]
    let s1 : Square := ⟨⟨(f + df).toNat, by omega⟩, ⟨(r + dr).toNat, by omega⟩⟩
    have hs1f : (s1.file.val : Int) = f + df := by dsimp [s1]; omega
    have hs1r : (s1.rank.val : Int) = r + dr := by dsimp [s1]; omega
    have hbounds' : ∀ j : Nat, 1 ≤ j → j ≤ fuel →
        0 ≤ (f + df) + j * df ∧ (f + df) + j * df < 9 ∧
        0 ≤ (r + dr) + j * dr ∧ (r + dr) + j * dr < 9 := by
      intro j _hj1 _hj2
      have h := hbounds (j + 1) (by omega) (by omega)
      have h1 : (↑(j + 1) : Int) * df = (↑j : Int) * df + df := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      have h2 : (↑(j + 1) : Int) * dr = (↑j : Int) * dr + dr := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      omega
    cases hg : Board.get b s1 with
    | some p =>
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      have hnone := hall 1 (by omega) (by omega) s1 (by simpa using hs1f) (by simpa using hs1r)
      rw [hg] at hnone; cases hnone
    | none =>
      rw [ih (f + df) (r + dr) hbounds']
      constructor
      · intro hall j hj1 hj2 c hcf hcr
        by_cases hj : j = 1
        · subst hj
          have hceq : c = s1 := by
            rcases c with ⟨⟨cf, _⟩, ⟨cr, _⟩⟩
            dsimp [s1] at hs1f hs1r ⊢
            congr 1 <;> apply Fin.ext <;> dsimp at hcf hcr ⊢ <;> omega
          subst hceq; exact hg
        · have hj' : 1 ≤ j - 1 ∧ j - 1 ≤ fuel := by omega
          apply hall (j - 1) hj'.1 hj'.2 c
          · have : (↑(j - 1) : Int) * df = (↑j : Int) * df - df := by
              have : (↑(j - 1) : Int) = (↑j : Int) - 1 := by omega
              rw [this, Int.sub_mul, Int.one_mul]
            omega
          · have : (↑(j - 1) : Int) * dr = (↑j : Int) * dr - dr := by
              have : (↑(j - 1) : Int) = (↑j : Int) - 1 := by omega
              rw [this, Int.sub_mul, Int.one_mul]
            omega
      · intro hall j hj1 hj2 c hcf hcr
        apply hall (j + 1) (by omega) (by omega) c
        · have : (↑(j + 1) : Int) * df = (↑j : Int) * df + df := by
            rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
          omega
        · have : (↑(j + 1) : Int) * dr = (↑j : Int) * dr + dr := by
            rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
          omega

theorem pathClear_iff {b : Board} {a target : Square}
    (hray : let dx : Int := (target.file.val : Int) - (a.file.val : Int)
            let dy : Int := (target.rank.val : Int) - (a.rank.val : Int)
            dx = 0 ∨ dy = 0 ∨ dx.natAbs = dy.natAbs) :
    pathClear b a target = true ↔ ∀ c, betweenOpen a target c → Board.get b c = none := by
  unfold pathClear
  dsimp only at hray ⊢
  let dx : Int := (target.file.val : Int) - (a.file.val : Int)
  let dy : Int := (target.rank.val : Int) - (a.rank.val : Int)
  let steps := max dx.natAbs dy.natAbs
  by_cases hle : steps ≤ 1
  · simp only [dx, dy, steps] at hle
    simp only [hle, ↓reduceIte, true_iff]
    intro c ⟨_, k, hk1, hklt, _, _⟩
    omega
  · have hle' : ¬ (max (((target.file.val : Int) - a.file.val).natAbs)
                        (((target.rank.val : Int) - a.rank.val).natAbs) ≤ 1) := hle
    simp only [hle', ↓reduceIte]
    have hbounds : ∀ j : Nat, 1 ≤ j → j ≤ steps - 1 →
        0 ≤ (a.file.val : Int) + j * signInt dx ∧ (a.file.val : Int) + j * signInt dx < 9 ∧
        0 ≤ (a.rank.val : Int) + j * signInt dy ∧ (a.rank.val : Int) + j * signInt dy < 9 := by
      intro j _hj1 hj2
      have haf := a.file.isLt; have har := a.rank.isLt
      have htf := target.file.isLt; have htr := target.rank.isLt
      have hf : 0 ≤ (a.file.val : Int) + j * signInt dx ∧ (a.file.val : Int) + j * signInt dx < 9 := by
        by_cases hx1 : dx > 0
        · simp only [signInt, hx1, ↓reduceIte]; dsimp [dx, dy, steps] at hray hj2 ⊢; omega
        · by_cases hx2 : dx < 0
          · simp only [signInt, hx1, hx2, ↓reduceIte]; dsimp [dx, dy, steps] at hray hj2 ⊢; omega
          · simp only [signInt, hx1, hx2, ↓reduceIte]; omega
      have hr : 0 ≤ (a.rank.val : Int) + j * signInt dy ∧ (a.rank.val : Int) + j * signInt dy < 9 := by
        by_cases hy1 : dy > 0
        · simp only [signInt, hy1, ↓reduceIte]; dsimp [dx, dy, steps] at hray hj2 ⊢; omega
        · by_cases hy2 : dy < 0
          · simp only [signInt, hy1, hy2, ↓reduceIte]; dsimp [dx, dy, steps] at hray hj2 ⊢; omega
          · simp only [signInt, hy1, hy2, ↓reduceIte]; omega
      exact ⟨hf.1, hf.2, hr.1, hr.2⟩
    rw [pathClearAux_iff b a.file.val a.rank.val (signInt dx) (signInt dy) (steps - 1) hbounds]
    constructor
    · intro hall c ⟨_, k, hk1, hklt, hcf, hcr⟩
      exact hall k hk1 (by omega) c hcf hcr
    · intro hall j hj1 hj2 c hcf hcr
      exact hall c ⟨hray, j, hj1, by omega, hcf, hcr⟩

/-- 盤面 `b1` で `fromSq`〜`toSq` の内部が空であるマスが `b2` でも空なら、`pieceAttacks` は保存される -/
theorem pieceAttacks_mono {b1 b2 : Board} {p : Piece} {fromSq toSq : Square}
    (hclear : ∀ c, betweenOpen fromSq toSq c → Board.get b1 c = none → Board.get b2 c = none)
    (hatt : pieceAttacks b1 p fromSq toSq = true) :
    pieceAttacks b2 p fromSq toSq = true := by
  have hpc : (let dx : Int := (toSq.file.val : Int) - (fromSq.file.val : Int)
              let dy : Int := (toSq.rank.val : Int) - (fromSq.rank.val : Int)
              dx = 0 ∨ dy = 0 ∨ dx.natAbs = dy.natAbs) →
      pathClear b1 fromSq toSq = true → pathClear b2 fromSq toSq = true := by
    intro hray hp1
    rw [pathClear_iff hray] at hp1 ⊢
    intro c hc
    exact hclear c hc (hp1 c hc)
  unfold pieceAttacks at hatt ⊢
  dsimp only at hatt ⊢
  rcases p with ⟨own, kind, prom⟩
  cases prom with
  | true =>
    cases kind with
    | rook =>
      simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hatt ⊢
      rcases hatt with ⟨hdir, hp1⟩ | hstep
      · left; refine ⟨hdir, hpc ?_ hp1⟩
        simp only [beq_iff_eq, bne_iff_ne] at hdir
        omega
      · right; exact hstep
    | bishop =>
      simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hatt ⊢
      rcases hatt with ⟨hdir, hp1⟩ | hstep
      · left; refine ⟨hdir, hpc ?_ hp1⟩
        simp only [beq_iff_eq, bne_iff_ne] at hdir
        omega
      · right; exact hstep
    | _ => exact hatt
  | false =>
    cases kind with
    | rook =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hatt ⊢
      refine ⟨hatt.1, hpc ?_ hatt.2⟩
      have hdir := hatt.1
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hdir
      omega
    | bishop =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hatt ⊢
      refine ⟨hatt.1, hpc ?_ hatt.2⟩
      have hdir := hatt.1
      simp only [beq_iff_eq, bne_iff_ne] at hdir
      omega
    | lance =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hatt ⊢
      refine ⟨hatt.1, hpc ?_ hatt.2⟩
      have hdir := hatt.1
      simp only [beq_iff_eq] at hdir
      omega
    | _ => exact hatt

/-- 空盤面での利き `pieceAttacks []` が真かつ途中の内部マスが空なら、任意の盤面で利きが通る -/
theorem pieceAttacks_of_empty_and_clear {b : Board} {p : Piece} {fromSq toSq : Square}
    (hempty : pieceAttacks [] p fromSq toSq = true)
    (hclear : ∀ c, betweenOpen fromSq toSq c → Board.get b c = none) :
    pieceAttacks b p fromSq toSq = true :=
  pieceAttacks_mono (fun c hc _ => hclear c hc) hempty

/-- 任意の盤面で利きが通るなら、空盤面でも利きが通り、距離2以上の直線利きなら内部マスはすべて空 -/
theorem pieceAttacks_to_empty {b : Board} {p : Piece} {fromSq toSq : Square}
    (hatt : pieceAttacks b p fromSq toSq = true) :
    pieceAttacks [] p fromSq toSq = true :=
  pieceAttacks_mono (fun _ _ _ => rfl) hatt

theorem pieceAttacks_clear_of_ge_two {b : Board} {p : Piece} {fromSq toSq : Square}
    (hatt : pieceAttacks b p fromSq toSq = true)
    (hnotKnight : ¬ (p.kind = .knight ∧ p.promoted = false)) :
    ∀ c, betweenOpen fromSq toSq c → Board.get b c = none := by
  intro c hc
  rcases hc with ⟨hray, k, hk1, hklt, hcf, hcr⟩
  have hsteps : max (((toSq.file.val : Int) - fromSq.file.val).natAbs)
                    (((toSq.rank.val : Int) - fromSq.rank.val).natAbs) ≥ 2 := by omega
  have hpc_true : pathClear b fromSq toSq = true := by
    unfold pieceAttacks at hatt
    dsimp only at hatt
    rcases p with ⟨own, kind, prom⟩
    cases prom with
    | true =>
      cases kind with
      | rook =>
        simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hatt
        rcases hatt with ⟨_, hp⟩ | hstep
        · exact hp
        · omega
      | bishop =>
        simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hatt
        rcases hatt with ⟨_, hp⟩ | hstep
        · exact hp
        · omega
      | king | gold => simp at hatt
      | silver | knight | lance | pawn =>
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hatt
        omega
    | false =>
      cases kind with
      | rook | bishop | lance =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hatt
        exact hatt.2
      | knight => exact (hnotKnight ⟨rfl, rfl⟩).elim
      | king =>
        simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hatt
        omega
      | gold | silver | pawn =>
        cases own <;> simp at hatt <;> omega
  exact (pathClear_iff hray).mp hpc_true c ⟨hray, k, hk1, hklt, hcf, hcr⟩

end MutualCheck
