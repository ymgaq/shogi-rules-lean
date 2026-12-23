import ShogiRules.Clauses

namespace ShogiRules

/-!
# 盤面補助定理と「打ち歩詰め2手再帰の消滅定理」

1. `allCandidateMoves` の完全性：任意の `RawMove` について `isBasicLegal pos m = true` なら
   `m ∈ allCandidateMoves pos` となる。これにより `hasBasicLegalMove pos = false` から
   全称命題 `∀ m : RawMove, isBasicLegal pos m = false` を導ける。
2. 打ち歩詰め単独では2-ply循環が起きない定理：
   歩の王手は隣接王手であり、いかなる駒打ち（特に逆打ち歩詰め）でも解除できないため、
   歩打ちで王手された局面において相手の合法な駒打ちは存在せず、
   `hasNonUchifuzumeEscape pos = hasBasicLegalMove pos` が成り立つ。
-/

theorem mem_allSquares (s : Square) : s ∈ allSquares := by
  unfold allSquares
  rw [List.mem_flatMap]
  refine ⟨s.file, List.mem_finRange s.file, ?_⟩
  rw [List.mem_map]
  exact ⟨s.rank, List.mem_finRange s.rank, by cases s; rfl⟩

theorem mem_droppableKinds {k : PieceKind} (hk : k ≠ .king) : k ∈ droppableKinds := by
  cases k <;> simp [droppableKinds] at hk ⊢

theorem board_get_mem {b : Board} {s : Square} {p : Piece}
    (h : Board.get b s = some p) : (s, p) ∈ b := by
  induction b with
  | nil => simp [Board.get] at h
  | cons hd tl ih =>
    rcases hd with ⟨s', p'⟩
    simp only [Board.get] at h
    split at h
    · rename_i heq
      have hs : s = s' := eq_of_beq heq
      have hp : p' = p := Option.some.inj h
      subst hs; subst hp
      exact List.mem_cons_self
    · split at h
      · cases h
      · exact List.mem_cons_of_mem _ (ih h)

/-- `kingNeighborSquares` は近傍8マスをすべて含む -/
private theorem mem_kingNeighborSquares_of_step {fromSq toSq : Square}
    (hstep : max (((toSq.file.val : Int) - (fromSq.file.val : Int)).natAbs)
                 (((toSq.rank.val : Int) - (fromSq.rank.val : Int)).natAbs) = 1) :
    toSq ∈ kingNeighborSquares fromSq := by
  unfold kingNeighborSquares
  rw [List.mem_filterMap]
  let df : Int := (toSq.file.val : Int) - (fromSq.file.val : Int)
  let dr : Int := (toSq.rank.val : Int) - (fromSq.rank.val : Int)
  refine ⟨(df, dr), ?_, ?_⟩
  · have h1 : df = -1 ∨ df = 0 ∨ df = 1 := by omega
    have h2 : dr = -1 ∨ dr = 0 ∨ dr = 1 := by omega
    have h3 : ¬ (df = 0 ∧ dr = 0) := by omega
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      simp_all
  · have hbounds : 0 ≤ (fromSq.file.val : Int) + df ∧ (fromSq.file.val : Int) + df < 9 ∧
                   0 ≤ (fromSq.rank.val : Int) + dr ∧ (fromSq.rank.val : Int) + dr < 9 := by
      have := toSq.file.isLt; have := toSq.rank.isLt; omega
    simp only [hbounds, and_self, ↓reduceDIte]
    congr 1
    cases toSq with
    | mk tf tr =>
      congr 1 <;> apply Fin.ext <;> dsimp [df, dr] <;> omega

/-- 桂馬の移動先は `candidateTargets` に含まれる -/
private theorem mem_knightTargets {owner : Player} {fromSq toSq : Square}
    (h : (((toSq.rank.val : Int) - (fromSq.rank.val : Int)) *
          (if owner == .sente then (-1 : Int) else 1) == 2 &&
          ((toSq.file.val : Int) - (fromSq.file.val : Int)).natAbs == 1) = true) :
    toSq ∈ candidateTargets { owner := owner, kind := .knight, promoted := false } fromSq := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hr, hf⟩
  unfold candidateTargets
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.mem_filterMap]
  let df : Int := (toSq.file.val : Int) - (fromSq.file.val : Int)
  let dr : Int := (toSq.rank.val : Int) - (fromSq.rank.val : Int)
  refine ⟨(df, dr), ?_, ?_⟩
  · cases owner <;> simp at hr ⊢
    · have : df = -1 ∨ df = 1 := by omega
      have : dr = -2 := by omega
      rcases ‹df = -1 ∨ df = 1› with h1 | h1 <;> simp [h1, ‹dr = -2›]
    · have : df = -1 ∨ df = 1 := by omega
      have : dr = 2 := by omega
      rcases ‹df = -1 ∨ df = 1› with h1 | h1 <;> simp [h1, ‹dr = 2›]
  · have hbounds : 0 ≤ (fromSq.file.val : Int) + df ∧ (fromSq.file.val : Int) + df < 9 ∧
                   0 ≤ (fromSq.rank.val : Int) + dr ∧ (fromSq.rank.val : Int) + dr < 9 := by
      have := toSq.file.isLt; have := toSq.rank.isLt; omega
    simp only [hbounds, and_self, ↓reduceDIte]
    congr 1
    cases toSq with
    | mk tf tr =>
      congr 1 <;> apply Fin.ext <;> dsimp [df, dr] <;> omega

private theorem mem_lanceTargets {owner : Player} {fromSq toSq : Square}
    (hf : ((toSq.file.val : Int) - (fromSq.file.val : Int) == 0) = true)
    (hr : ((toSq.rank.val : Int) - (fromSq.rank.val : Int)) *
          (if owner == .sente then (-1 : Int) else 1) > 0) :
    toSq ∈ lanceTargets owner fromSq := by
  unfold lanceTargets
  rw [List.mem_filterMap]
  refine ⟨toSq.rank, List.mem_finRange toSq.rank, ?_⟩
  have hfeq : toSq.file = fromSq.file := by
    apply Fin.ext
    simp only [beq_iff_eq] at hf
    omega
  cases owner with
  | sente =>
    have hlt : toSq.rank.val < fromSq.rank.val := by simp at hr; omega
    simp only [hlt, ↓reduceIte]
    congr 1; cases toSq; simp only [Square.mk.injEq, and_true]; exact hfeq.symm
  | gote =>
    have hgt : toSq.rank.val > fromSq.rank.val := by simp at hr; omega
    simp only [hgt, ↓reduceIte]
    congr 1; cases toSq; simp only [Square.mk.injEq, and_true]; exact hfeq.symm

private theorem mem_rookTargets {fromSq toSq : Square}
    (h : (((toSq.file.val : Int) - (fromSq.file.val : Int) == 0 &&
           (toSq.rank.val : Int) - (fromSq.rank.val : Int) != 0) ||
          ((toSq.rank.val : Int) - (fromSq.rank.val : Int) == 0 &&
           (toSq.file.val : Int) - (fromSq.file.val : Int) != 0)) = true) :
    toSq ∈ rookTargets fromSq := by
  unfold rookTargets
  rw [List.mem_append]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨hf, hr⟩ | ⟨hr, hf⟩
  · right
    rw [List.mem_filterMap]
    refine ⟨toSq.rank, List.mem_finRange toSq.rank, ?_⟩
    have hrne : (toSq.rank != fromSq.rank) = true := by
      simp only [bne_iff_ne]; intro heq; exact hr (by rw [heq]; omega)
    have hfeq : fromSq.file = toSq.file := Fin.ext (by omega)
    simp only [hrne, ↓reduceIte]; congr 1; cases toSq; simp [hfeq]
  · left
    rw [List.mem_filterMap]
    refine ⟨toSq.file, List.mem_finRange toSq.file, ?_⟩
    have hfne : (toSq.file != fromSq.file) = true := by
      simp only [bne_iff_ne]; intro heq; exact hf (by rw [heq]; omega)
    have hreq : fromSq.rank = toSq.rank := Fin.ext (by omega)
    simp only [hfne, ↓reduceIte]; congr 1; cases toSq; simp [hreq]

private theorem mem_bishopTargets {fromSq toSq : Square}
    (h : ((((toSq.file.val : Int) - (fromSq.file.val : Int)).natAbs ==
           ((toSq.rank.val : Int) - (fromSq.rank.val : Int)).natAbs) &&
          ((toSq.file.val : Int) - (fromSq.file.val : Int) != 0)) = true) :
    toSq ∈ bishopTargets fromSq := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨habs, hne⟩
  unfold bishopTargets
  rw [List.mem_flatMap]
  let df : Int := (toSq.file.val : Int) - (fromSq.file.val : Int)
  let dr : Int := (toSq.rank.val : Int) - (fromSq.rank.val : Int)
  let k : Nat := df.natAbs
  let sf : Int := if df > 0 then 1 else -1
  let sr : Int := if dr > 0 then 1 else -1
  have hk_range : 1 ≤ k ∧ k ≤ 8 := by
    have := toSq.file.isLt; have := fromSq.file.isLt; dsimp [k, df] at *; omega
  refine ⟨(sf, sr), ?_, ?_⟩
  · dsimp [sf, sr]; split <;> split <;> simp
  · rw [List.mem_filterMap]
    refine ⟨k, ?_, ?_⟩
    · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> simp [h]
    · have hfn : (fromSq.file.val : Int) + sf * Int.ofNat k = (toSq.file.val : Int) := by
        dsimp [sf, k, df]; split <;> omega
      have hrn : (fromSq.rank.val : Int) + sr * Int.ofNat k = (toSq.rank.val : Int) := by
        dsimp [sr, k, df, dr] at habs ⊢; split <;> omega
      have hbounds : 0 ≤ (fromSq.file.val : Int) + sf * Int.ofNat k ∧
                     (fromSq.file.val : Int) + sf * Int.ofNat k < 9 ∧
                     0 ≤ (fromSq.rank.val : Int) + sr * Int.ofNat k ∧
                     (fromSq.rank.val : Int) + sr * Int.ofNat k < 9 := by
        have := toSq.file.isLt; have := toSq.rank.isLt; omega
      simp only [hbounds, and_self, ↓reduceDIte]
      congr 1; cases toSq with
      | mk tf tr => congr 1 <;> (apply Fin.ext; dsimp only at hfn hrn ⊢; omega)

theorem mem_candidateTargets_of_attacks {b : Board} {piece : Piece} {fromSq toSq : Square}
    (hatt : pieceAttacks b piece fromSq toSq = true) :
    toSq ∈ candidateTargets piece fromSq := by
  rcases piece with ⟨owner, kind, promoted⟩
  cases promoted with
  | true =>
    cases kind with
    | rook =>
      simp only [candidateTargets, ↓reduceIte, List.mem_append]
      unfold pieceAttacks at hatt
      simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hatt
      rcases hatt with ⟨horth, _⟩ | hstep
      · left; exact mem_rookTargets (by simpa [Bool.or_eq_true, Bool.and_eq_true] using horth)
      · right; exact mem_kingNeighborSquares_of_step (by simpa using hstep)
    | bishop =>
      simp only [candidateTargets, ↓reduceIte, List.mem_append]
      unfold pieceAttacks at hatt
      simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hatt
      rcases hatt with ⟨hdiag, _⟩ | hstep
      · left; exact mem_bishopTargets (by simpa [Bool.and_eq_true] using hdiag)
      · right; exact mem_kingNeighborSquares_of_step (by simpa using hstep)
    | king | gold => simp [pieceAttacks] at hatt
    | silver | knight | lance | pawn =>
      simp only [candidateTargets]
      apply mem_kingNeighborSquares_of_step
      simp [pieceAttacks] at hatt
      omega
  | false =>
    cases kind with
    | rook =>
      simp only [candidateTargets, Bool.false_eq_true, ↓reduceIte]
      unfold pieceAttacks at hatt
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hatt
      exact mem_rookTargets (by simpa [Bool.or_eq_true, Bool.and_eq_true] using hatt.1)
    | bishop =>
      simp only [candidateTargets, Bool.false_eq_true, ↓reduceIte]
      unfold pieceAttacks at hatt
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hatt
      exact mem_bishopTargets (by simpa [Bool.and_eq_true] using hatt.1)
    | lance =>
      simp only [candidateTargets, Bool.false_eq_true, ↓reduceIte]
      unfold pieceAttacks at hatt
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hatt
      exact mem_lanceTargets hatt.1.1 hatt.1.2
    | knight =>
      exact mem_knightTargets (by simpa [pieceAttacks] using hatt)
    | king =>
      simp only [candidateTargets]
      apply mem_kingNeighborSquares_of_step
      simp [pieceAttacks] at hatt
      exact hatt
    | gold | silver | pawn =>
      simp only [candidateTargets]
      apply mem_kingNeighborSquares_of_step
      cases owner <;> simp [pieceAttacks] at hatt <;> omega

/-- `allCandidateMoves` の完全性定理 -/
theorem isBasicLegal_mem_allCandidateMoves {pos : Position} {m : RawMove}
    (hl : isBasicLegal pos m = true) : m ∈ allCandidateMoves pos := by
  cases m with
  | move fromSq toSq promote =>
    unfold allCandidateMoves
    rw [List.mem_append]; left
    rw [List.mem_flatMap]
    simp only [isBasicLegal] at hl
    cases hget : Board.get pos.board fromSq with
    | none => simp [hget] at hl
    | some piece =>
      simp only [hget] at hl
      by_cases hown : piece.owner == pos.turn
      · have hnot : (piece.owner != pos.turn) = false := by simp [bne, hown]
        simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hl
        have hatt : pieceAttacks pos.board piece fromSq toSq = true := by
          cases hpa : pieceAttacks pos.board piece fromSq toSq
          · simp [hpa] at hl
          · rfl
        refine ⟨(fromSq, piece), board_get_mem hget, ?_⟩
        simp only [hown, ↓reduceIte]
        rw [List.mem_flatMap]
        refine ⟨toSq, mem_candidateTargets_of_attacks hatt, ?_⟩
        cases promote <;> simp
      · have hnot : (piece.owner != pos.turn) = true := by simp [bne, hown]
        simp [hnot] at hl
  | drop kind toSq =>
    unfold allCandidateMoves
    rw [List.mem_append]; right
    rw [List.mem_flatMap]
    simp only [isBasicLegal] at hl
    by_cases hking : kind == .king
    · simp [hking] at hl
    · have hk_ne : kind ≠ .king := by intro heq; subst heq; simp at hking
      simp only [hking, Bool.false_eq_true, ↓reduceIte] at hl
      by_cases hcnt : (pos.handOf pos.turn).count kind == 0
      · simp [hcnt] at hl
      · simp only [hcnt, Bool.false_eq_true, ↓reduceIte] at hl
        have hpos : (pos.handOf pos.turn).count kind > 0 := by
          have : (pos.handOf pos.turn).count kind ≠ 0 := by simpa using hcnt
          omega
        refine ⟨kind, mem_droppableKinds hk_ne, ?_⟩
        simp only [hpos, ↓reduceIte]
        by_cases hall : (kind == .pawn && (List.finRange 9).all (hasUnpromotedPawnOnFile pos.board pos.turn)) = true
        · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hall
          rcases hall with ⟨hpawn, hallf⟩
          have hf := hallf toSq.file (List.mem_finRange toSq.file)
          subst hpawn
          simp [hf] at hl
        · simp only [hall, Bool.false_eq_true, ↓reduceIte]
          rw [List.mem_map]
          exact ⟨toSq, mem_allSquares toSq, rfl⟩

/-- `hasBasicLegalMove pos` と `allCandidateMoves` 上の `any` は同値である -/
theorem hasBasicLegalMove_eq_any (pos : Position) :
    hasBasicLegalMove pos = (allCandidateMoves pos).any (isBasicLegal pos) := by
  unfold hasBasicLegalMove allCandidateMoves
  dsimp only
  rw [List.any_append]
  congr 1
  · rw [List.any_flatMap]
    apply List.any_congr rfl; intro ⟨fromSq, piece⟩
    by_cases hown : piece.owner == pos.turn
    · simp only [hown, Bool.true_and, ↓reduceIte, List.any_flatMap]
      apply List.any_congr rfl; intro toSq
      simp
    · simp [hown]
  · rw [List.any_flatMap]
    apply List.any_congr rfl; intro k
    by_cases hcnt : (pos.handOf pos.turn).count k > 0
    · simp only [hcnt, decide_true, Bool.true_and, ↓reduceIte]
      by_cases hall : (k == .pawn && (List.finRange 9).all (hasUnpromotedPawnOnFile pos.board pos.turn)) = true
      · simp [hall]
      · simp only [hall, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.any_map]
        rfl
    · simp [hcnt]

/-- `hasBasicLegalMove pos = false` なら、あらゆる `RawMove` は基礎非合法である -/
theorem no_basic_legal_move_of_false {pos : Position}
    (h : hasBasicLegalMove pos = false) (m : RawMove) :
    isBasicLegal pos m = false := by
  rw [hasBasicLegalMove_eq_any] at h
  cases hm : isBasicLegal pos m with
  | false => rfl
  | true =>
    exfalso
    have hmem := isBasicLegal_mem_allCandidateMoves hm
    rw [List.any_eq_false] at h
    exact (h m hmem) hm

/-!
## 打ち歩詰めの2手再帰消滅定理

歩の利きは盤上の他駒に依存しない隣接1マスのみであるため、
歩による王手がかかっている局面では、空マスへの駒打ち（特に逆打ち歩詰め）によって
その王手を解除することは絶対にできない。
-/

theorem mem_board_set_some_of_ne {b : Board} {s t : Square} {p q : Piece}
    (hmem : (s, q) ∈ b) (hne : s ≠ t) :
    (s, q) ∈ Board.set b t (some p) := by
  induction b with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨s', p'⟩
    simp only [Board.set]
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      have ht : (t == s) = false := beq_false_of_ne (Ne.symm hne)
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : t.toNat < s.toNat
      · simp [hlt]
      · simp [hlt]
    · by_cases ht : t == s'
      · simp [ht, htl]
      · by_cases hlt : t.toNat < s'.toNat
        · simp [ht, hlt, htl]
        · simp [ht, hlt, ih htl]

theorem kingSquare_set_non_king {b : Board} {t : Square} {p : Piece} {pl : Player}
    (hnotKing : p.kind ≠ .king)
    (hfree : Board.get b t = none) :
    kingSquare (Board.set b t (some p)) pl = kingSquare b pl := by
  unfold kingSquare
  suffices h : (Board.set b t (some p)).find? (fun (_, x) => x.owner == pl && x.kind == .king) =
               b.find? (fun (_, x) => x.owner == pl && x.kind == .king) by
    rw [h]
  have hpfalse : (p.owner == pl && p.kind == .king) = false := by
    have : (p.kind == .king) = false := beq_false_of_ne hnotKing
    simp [this]
  induction b with
  | nil =>
    simp [Board.set, List.find?, hpfalse]
  | cons hd tl ih =>
    rcases hd with ⟨s', p'⟩
    simp only [Board.get] at hfree
    by_cases ht : t == s'
    · simp [ht] at hfree
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hfree
      simp only [Board.set, ht, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : t.toNat < s'.toNat
      · simp only [hlt, ↓reduceIte, List.find?, hpfalse]
      · simp only [hlt, ↓reduceIte] at hfree ⊢
        simp only [List.find?]
        cases hpred : (p'.owner == pl && p'.kind == .king)
        · exact ih hfree
        · rfl

/-- 歩による王手を受けている局面では、いかなる駒打ち（`RawMove.drop`）も基礎非合法である -/
theorem drop_illegal_under_pawn_check {pos : Position} {ks ps : Square}
    (hking : kingSquare pos.board pos.turn = some ks)
    (hpawn : Board.get pos.board ps = some { owner := pos.turn.opponent, kind := .pawn, promoted := false })
    (hatt : pieceAttacks pos.board
              { owner := pos.turn.opponent, kind := .pawn, promoted := false } ps ks = true)
    (k : PieceKind) (toSq : Square) :
    isBasicLegal pos (.drop k toSq) = false := by
  unfold isBasicLegal
  by_cases hkingk : k == .king
  · simp [hkingk]
  · simp only [hkingk, Bool.false_eq_true, ↓reduceIte]
    by_cases hcnt : (pos.handOf pos.turn).count k == 0
    · simp [hcnt]
    · simp only [hcnt, Bool.false_eq_true, ↓reduceIte]
      cases hfree : Board.get pos.board toSq with
      | some _ => simp
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        by_cases himm : isImmobileSquare pos.turn k false toSq
        · simp [himm]
        · simp only [himm, Bool.false_eq_true, ↓reduceIte]
          by_cases hnifu : (k == .pawn && hasUnpromotedPawnOnFile pos.board pos.turn toSq.file)
          · simp [hnifu]
          · simp only [hnifu, Bool.false_eq_true, ↓reduceIte]
            suffices hchk : inCheck (applyRawMove pos pos.turn (.drop k toSq)) pos.turn = true by
              simp [hchk]
            unfold inCheck applyRawMove
            have hk_ne : k ≠ .king := by intro h; subst h; simp at hkingk
            have hks' : kingSquare (Board.set pos.board toSq
                          (some { owner := pos.turn, kind := k, promoted := false })) pos.turn = some ks := by
              rw [kingSquare_set_non_king hk_ne hfree, hking]
            rw [hks']
            unfold isAttackedBy
            rw [List.any_eq_true]
            have hps_ne : ps ≠ toSq := by
              intro heq; subst heq; rw [hfree] at hpawn; cases hpawn
            refine ⟨(ps, { owner := pos.turn.opponent, kind := .pawn, promoted := false }),
              mem_board_set_some_of_ne (board_get_mem hpawn) hps_ne, ?_⟩
            simpa [pieceAttacks] using hatt

/--
  歩の王手を受けている局面では、どの基礎合法手も打ち歩詰め（歩打ち）ではないため、
  2-ply 判定 `hasNonUchifuzumeEscape` は 1-ply 判定 `hasBasicLegalMove` と完全に一致する。
  つまり、純粋な打ち歩詰め単独では「打ち歩詰めでしか回避できない打ち歩」は実盤面で発生しない。
-/
theorem pawn_check_no_2ply_circularity {pos : Position} {ks ps : Square}
    (hking : kingSquare pos.board pos.turn = some ks)
    (hpawn : Board.get pos.board ps = some { owner := pos.turn.opponent, kind := .pawn, promoted := false })
    (hatt : pieceAttacks pos.board
              { owner := pos.turn.opponent, kind := .pawn, promoted := false } ps ks = true) :
    hasNonUchifuzumeEscape pos = hasBasicLegalMove pos := by
  rw [hasBasicLegalMove_eq_any]
  unfold hasNonUchifuzumeEscape
  have hEq : ∀ m, (isBasicLegal pos m && !isUchifuzume1Ply pos m) = isBasicLegal pos m := by
    intro m
    cases m with
    | move f t pr => simp [isUchifuzume1Ply]
    | drop k t =>
      have hfalse := drop_illegal_under_pawn_check hking hpawn hatt k t
      simp [hfalse]
  induction (allCandidateMoves pos) with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.any_cons, hEq]

end ShogiRules
