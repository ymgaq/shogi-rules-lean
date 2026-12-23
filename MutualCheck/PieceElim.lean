import MutualCheck.Geometry

namespace MutualCheck

open ShogiRules

/-!
# 全駒種の排除と双方連続王手閉路の不可能性（第5章）

1. 非睨み駒の移動は必ず相手玉からの異なる8方向半直線間で行われ、
   移動元の背後と移動先の背後に**同じ時点の盤面上**で2つの相異なる味方睨み飛び駒が存在する
   (`disc_move_two_distinct_sliders`)。
2. **歩・香・桂・金・成駒（と・成香・成桂・成銀）の排除**：
   すべての非睨み移動が段（rank）を相手陣側へ真に1以上進めるため、段総和の単調性から不可能。
3. **銀の排除（補題 5.1）**：
   可能な移動は `(±1, 0) ↔ (0, forward)` に限られ、飛車2枚消費と王手回避制約の有限全数検査
   (`decide`) により不可能。
4. **飛・龍の排除（補題 5.2）**：
   角・馬2枚を消費した瞬間に相手側も命題 4.1 から飛・龍の動く非睨み駒を持たざるを得ず、
   角・馬3枚以上となり矛盾。
5. **角・馬の排除（最終ケース）**：
   先後1枚ずつ角・馬が動く非睨み駒となり睨み角・馬が 0 枚になる。
   半径不変性・各半径最大2マス・飛車枚数・進路遮蔽・開半平面不変量 `|disc H|`（命題 3.8）
   を組み合わせた有限全数検査 (`decide`) により全配置が排除される。
6. 結論：`theorem no_mutual_check_cycle (c : MutualCheckCycle) : False`。
-/

/-! ## 補助：盤面上の駒数上界（2枚 / 3枚の相異なるマス） -/

theorem countP_ge_of_mem {α : Type} [DecidableEq α] {l : List α} {p : α → Bool}
    {x : α} (hmem : x ∈ l) (hp : p x = true) : l.countP p ≥ 1 := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.countP_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [hp]
    · have := ih htl; omega

theorem board_countP_ge_two {b : Board} (hwf : BoardWF b) {p : Square × Piece → Bool}
    {s1 s2 : Square} {x1 x2 : Piece} (hne : s1 ≠ s2)
    (h1 : Board.get b s1 = some x1) (h2 : Board.get b s2 = some x2)
    (hp1 : p (s1, x1) = true) (hp2 : p (s2, x2) = true) :
    b.countP p ≥ 2 := by
  have hc1 := countP_set hwf s1 none p
  rw [h1] at hc1; dsimp only at hc1
  simp only [hp1, ↓reduceIte, Nat.add_zero] at hc1
  have h2' : Board.get (Board.set b s1 none) s2 = some x2 := by
    rw [board_get_set_ne hwf hne.symm none]; exact h2
  have hge1 : (Board.set b s1 none).countP p ≥ 1 :=
    countP_ge_of_mem (board_get_mem h2') hp2
  omega

theorem board_countP_ge_three {b : Board} (hwf : BoardWF b) {p : Square × Piece → Bool}
    {s1 s2 s3 : Square} {x1 x2 x3 : Piece}
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (h1 : Board.get b s1 = some x1) (h2 : Board.get b s2 = some x2) (h3 : Board.get b s3 = some x3)
    (hp1 : p (s1, x1) = true) (hp2 : p (s2, x2) = true) (hp3 : p (s3, x3) = true) :
    b.countP p ≥ 3 := by
  have hc1 := countP_set hwf s1 none p
  rw [h1] at hc1; dsimp only at hc1
  simp only [hp1, ↓reduceIte, Nat.add_zero] at hc1
  have h2' : Board.get (Board.set b s1 none) s2 = some x2 := by
    rw [board_get_set_ne hwf h12.symm none]; exact h2
  have h3' : Board.get (Board.set b s1 none) s3 = some x3 := by
    rw [board_get_set_ne hwf h13.symm none]; exact h3
  have hge2 := board_countP_ge_two (boardWF_set hwf s1 none) h23 h2' h3' hp2 hp3
  omega

theorem board_rooks_le_two {pos : Position} (hv : ValidPos pos) :
    pos.board.countP (fun x => x.2.kind == .rook) ≤ 2 := by
  have h := hv.rooks
  unfold totalKindCount at h
  have h2 : boardKindCount pos.board .rook ≤ 2 := by omega
  have heq : pos.board.countP (fun x => x.2.kind == .rook) = boardKindCount pos.board .rook := by
    unfold boardKindCount; rfl
  rw [heq]; exact h2

theorem board_bishops_le_two {pos : Position} (hv : ValidPos pos) :
    pos.board.countP (fun x => x.2.kind == .bishop) ≤ 2 := by
  have h := hv.bishops
  unfold totalKindCount at h
  have h2 : boardKindCount pos.board .bishop ≤ 2 := by omega
  have heq : pos.board.countP (fun x => x.2.kind == .bishop) = boardKindCount pos.board .bishop := by
    unfold boardKindCount; rfl
  rw [heq]; exact h2

/-! ## 空盤面利きからの幾何・駒種分類補題 -/

/-- `betweenOpen q k s` かつ `pieceAttacks b q qSq k = true` なら、`q` は飛び駒であり、
    斜めなら角・馬、縦横なら飛・龍または正しい向きの未成香である -/
theorem slider_kind_of_betweenOpen {b : Board} {q : Piece} {qSq k s : Square}
    (hatt : pieceAttacks b q qSq k = true) (hbet : betweenOpen qSq k s) :
    ((qSq.file.val ≠ k.file.val ∧ qSq.rank.val ≠ k.rank.val) → q.kind = .bishop) ∧
    ((qSq.file.val = k.file.val ∨ qSq.rank.val = k.rank.val) →
      q.kind = .rook ∨
      (q.kind = .lance ∧ q.promoted = false ∧ qSq.file.val = k.file.val ∧
        (if q.owner == .sente then (qSq.rank.val : Int) > k.rank.val
         else (qSq.rank.val : Int) < k.rank.val))) := by
  have hge2 : max (((k.file.val : Int) - qSq.file.val).natAbs)
                  (((k.rank.val : Int) - qSq.rank.val).natAbs) ≥ 2 := by
    rcases hbet with ⟨_, m, hm1, hmlt, _, _⟩; omega
  have hray : (k.file.val : Int) - qSq.file.val = 0 ∨ (k.rank.val : Int) - qSq.rank.val = 0 ∨
      ((k.file.val : Int) - qSq.file.val).natAbs = ((k.rank.val : Int) - qSq.rank.val).natAbs :=
    hbet.1
  rcases q with ⟨owner, kind, prom⟩
  unfold pieceAttacks at hatt
  dsimp only at hatt ⊢
  constructor
  · rintro ⟨hfne, hrne⟩
    cases prom <;> cases kind <;> cases owner <;> simp at hatt ⊢ <;> omega
  · intro horth
    cases prom <;> cases kind <;> cases owner <;> simp at hatt ⊢ <;> omega

/-- `betweenOpen q k s` なら `s` と `k` は `q` と `k` と同じ向き（縦横か斜めか、および符号）を持つ -/
theorem betweenOpen_same_dir {q k s : Square} (hbet : betweenOpen q k s) :
    onEightRay k s ∧
    signInt ((s.file.val : Int) - k.file.val) = signInt ((q.file.val : Int) - k.file.val) ∧
    signInt ((s.rank.val : Int) - k.rank.val) = signInt ((q.rank.val : Int) - k.rank.val) := by
  rcases betweenOpen_symm hbet with ⟨hray, m, hm1, hmlt, hsf, hsr⟩
  have hne : k ≠ s := (betweenOpen_ne_right hbet).symm
  have hsf_eq : signInt ((s.file.val : Int) - k.file.val) = signInt ((q.file.val : Int) - k.file.val) := by
    rcases signInt_cases ((q.file.val : Int) - k.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    (rw [h] at hsf ⊢; rcases signInt_cases ((s.file.val : Int) - k.file.val) with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [hs] <;> omega)
  have hsr_eq : signInt ((s.rank.val : Int) - k.rank.val) = signInt ((q.rank.val : Int) - k.rank.val) := by
    rcases signInt_cases ((q.rank.val : Int) - k.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    (rw [h] at hsr ⊢; rcases signInt_cases ((s.rank.val : Int) - k.rank.val) with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [hs] <;> omega)
  have hray_s : (s.file.val : Int) - k.file.val = 0 ∨ (s.rank.val : Int) - k.rank.val = 0 ∨
      ((s.file.val : Int) - k.file.val).natAbs = ((s.rank.val : Int) - k.rank.val).natAbs := by
    rcases signInt_cases ((q.file.val : Int) - k.file.val) with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases signInt_cases ((q.rank.val : Int) - k.rank.val) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    (rw [h1] at hsf; rw [h2] at hsr; omega)
  exact ⟨⟨hray_s, hne⟩, hsf_eq, hsr_eq⟩

/-! ## 有限座標全数検査（`decide` 用・純粋 `Int` 幾何） -/

/-- 相対座標 `(ax, ay)` と `(bx_, by_)` の間の開線分上に `(cx, cy)` があるか（8方向） -/
def relBet (ax ay bx_ by_ cx cy : Int) : Bool :=
  let dx := bx_ - ax
  let dy := by_ - ay
  let sx := signInt dx
  let sy := signInt dy
  let s := max dx.natAbs dy.natAbs
  if (dx == 0 && dy == 0) || !(dx == 0 || dy == 0 || dx.natAbs == dy.natAbs) then false
  else
    (List.range s).any fun m =>
      m ≥ 1 && ax + (m : Int) * sx == cx && ay + (m : Int) * sy == cy

theorem relBet_of_betweenOpen {a b c : Square} (h : betweenOpen a b c) :
    relBet a.file.val a.rank.val b.file.val b.rank.val c.file.val c.rank.val = true := by
  rcases h with ⟨hray, m, hm1, hmlt, hcf, hcr⟩
  unfold relBet
  have hne_z : ((b.file.val : Int) - a.file.val == 0 && (b.rank.val : Int) - a.rank.val == 0) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
  have hray_b : ((b.file.val : Int) - a.file.val == 0 || (b.rank.val : Int) - a.rank.val == 0 ||
      ((b.file.val : Int) - a.file.val).natAbs == ((b.rank.val : Int) - a.rank.val).natAbs) = true := by
    rcases hray with h1 | h1 | h1 <;> simp [h1]
  dsimp only
  simp only [hne_z, hray_b, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
             List.any_eq_true, List.mem_range]
  refine ⟨m, hmlt, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨hm1, hcf.symm⟩, hcr.symm⟩

theorem relBet_shift (ox oy ax ay bx_ by_ cx cy : Int) :
    relBet (ax - ox) (ay - oy) (bx_ - ox) (by_ - oy) (cx - ox) (cy - oy) =
    relBet ax ay bx_ by_ cx cy := by
  unfold relBet
  have hdx : (bx_ - ox) - (ax - ox) = bx_ - ax := by omega
  have hdy : (by_ - oy) - (ay - oy) = by_ - ay := by omega
  dsimp only
  rw [hdx, hdy]
  split
  · rfl
  · congr 1; funext m
    congr 1
    · congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
    · apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega

theorem relBet_shift_zero_r (ox oy ax ay bx_ by_ : Int) :
    relBet (ax - ox) (ay - oy) (bx_ - ox) (by_ - oy) 0 0 =
    relBet ax ay bx_ by_ ox oy := by
  have := relBet_shift ox oy ax ay bx_ by_ ox oy
  simpa using this

theorem relBet_shift_zero_m (ox oy ax ay cx cy : Int) :
    relBet (ax - ox) (ay - oy) 0 0 (cx - ox) (cy - oy) =
    relBet ax ay ox oy cx cy := by
  have := relBet_shift ox oy ax ay ox oy cx cy
  simpa using this

theorem relBet_neg (ax ay bx_ by_ cx cy : Int) :
    relBet (-ax) (-ay) (-bx_) (-by_) (-cx) (-cy) =
    relBet ax ay bx_ by_ cx cy := by
  unfold relBet
  have hdx : -bx_ - -ax = -(bx_ - ax) := by omega
  have hdy : -by_ - -ay = -(by_ - ay) := by omega
  have hneg_sign : ∀ z : Int, signInt (-z) = -signInt z := fun z => by
    rcases signInt_cases z with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;>
    (rcases signInt_cases (-z) with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> omega)
  have hneg_beq : ∀ z : Int, (-z == 0) = (z == 0) := fun z => by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
  dsimp only
  rw [hdx, hdy]
  simp only [Int.natAbs_neg, hneg_beq, hneg_sign]
  split
  · rfl
  · congr 1; funext m
    congr 1
    · congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; rw [Int.mul_neg]; omega
    · apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; rw [Int.mul_neg]; omega

def relBetClosed (ax ay bx_ by_ cx cy : Int) : Bool :=
  (cx == ax && cy == ay) || (cx == bx_ && cy == by_) || relBet ax ay bx_ by_ cx cy

def relOnEightRay (dx dy : Int) : Bool :=
  !(dx == 0 && dy == 0) && (dx == 0 || dy == 0 || dx.natAbs == dy.natAbs)

theorem relOnEightRay_of_onEightRay {a b : Square} (h : onEightRay a b) :
    relOnEightRay ((b.file.val : Int) - a.file.val) ((b.rank.val : Int) - a.rank.val) = true := by
  unfold relOnEightRay
  have hne := square_ne_iff.mp h.2.symm
  have hr := h.1
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true,
             beq_eq_false_iff_ne, beq_iff_eq]
  omega

theorem pathClear_nil {a b : Square}
    (hray : (b.file.val : Int) - a.file.val = 0 ∨ (b.rank.val : Int) - a.rank.val = 0 ∨
            ((b.file.val : Int) - a.file.val).natAbs = ((b.rank.val : Int) - a.rank.val).natAbs) :
    pathClear [] a b = true := by
  rw [pathClear_iff hray]; intro _ _; rfl

def relCross (lx ly x y : Int) : Int :=
  lx * y - ly * x

def range17 : List Int :=
  [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8]

theorem mem_range17 {x : Int} (hlo : -8 ≤ x) (hhi : x ≤ 8) : x ∈ range17 := by
  have h : x = -8 ∨ x = -7 ∨ x = -6 ∨ x = -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨
           x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

/-! ### 銀（補題 5.1）用の有限全数検査（`decide`） -/

/-- 先手視点（`K = (0,0)`, 先手前進 `dy = -1`, 後手前進 `dy = +1`）で、
    銀が `(1, 0) ↔ (0, -1)` を往復するとき、後手飛車（敵飛車）を使わずに `L = (lx, ly)` への王手を
    `A` で回避できるか（`A` と `other` が `L` からの王手を遮らないことも含む） -/
def silverCanResolveNoEnemyRook (lx ly ax ay ox oy : Int) : Bool :=
  let dx := ax - lx
  let dy := ay - ly
  -- other が A と L の間にあると A への移動前に王手が遮られてしまう
  if relBet ax ay lx ly ox oy then false
  -- 距離1なら近接駒で王手可能
  else if max dx.natAbs dy.natAbs == 1 then true
  -- 桂馬王手（後手桂馬は (lx ± 1, ly - 2) から (lx, ly) に利く）
  else if dx.natAbs == 1 && dy == -2 then true
  -- 距離2以上の8方向なら、K=(0,0) が間にあってはならない
  else if !relOnEightRay dx dy || relBet ax ay lx ly 0 0 then false
  -- 斜めなら角・馬で王手可能（飛車不要）
  else if dx != 0 && dy != 0 then true
  -- 縦横距離2以上では、後手香車の向き (dx == 0 && dy < 0) のみ飛車不要
  else dx == 0 && dy < 0

/-- 銀の往復 `(sx, 0) ↔ (0, -1)` に対して有効な `L = (lx, ly)` が存在しないことの有限検証 -/
def silverCheckAll : Bool :=
  range17.all fun lx =>
    range17.all fun ly =>
      if max lx.natAbs ly.natAbs < 2 then true
      else
        ([-1, 1] : List Int).all fun sx =>
          -- 命題 3.5: 両端点とも KL 上にない
          if relCross lx ly sx 0 == 0 || relCross lx ly 0 (-1) == 0 then true
          else
            !(silverCanResolveNoEnemyRook lx ly sx 0 0 (-1) &&
              silverCanResolveNoEnemyRook lx ly 0 (-1) sx 0)

theorem silverCheckAll_eq_true : silverCheckAll = true := by decide

/-! ### 角・馬（最終ケース）用の有限全数検査（`decide`） -/

/-- 睨み角・馬が 0 枚のとき、`X = (x, y)` が `K_own = (ox, oy)` への王手を回避できるか
    （`K_opp = (px, py)`, `enemyFwd = +1`（敵が後手）or `-1`（敵が先手）） -/
def canResolveNoBishop (ox oy px py x y enemyFwd : Int) : Bool :=
  let dx := x - ox
  let dy := y - oy
  if (dx == 0 && dy == 0) || (x == px && y == py) then false
  else if max dx.natAbs dy.natAbs == 1 then true
  else if dx.natAbs == 1 && dy == -2 * enemyFwd then true
  else (dx == 0 || dy == 0) && !relBet x y ox oy px py

/-- 直交半直線上の点 `(x, y)` の背後（`(px, py)` 視点）に飛車・龍が必須か（香車で代用不可か） -/
def needsRookBehind (px py x y ownFwd : Int) : Bool :=
  let dx := x - px
  let dy := y - py
  -- 香車が背後から (px, py) を睨めるのは dx == 0 かつ ownFwd = -1 なら dy > 0, ownFwd = 1 なら dy < 0 のみ
  !(dx == 0 && ((ownFwd == -1 && dy > 0) || (ownFwd == 1 && dy < 0)))

/-- `(bx_, by_)` が `(px, py) → (x, y)` のちょうど 1 マス背後にあるか -/
def isNextBehind (px py x y bx_ by_ : Int) : Bool :=
  bx_ == x + signInt (x - px) && by_ == y + signInt (y - py)

def validPMove (lx ly afx afy atx aty bx_ by_ : Int) : Bool :=
  !relBetClosed afx afy atx aty bx_ by_ &&
  !relBet atx aty lx ly bx_ by_ &&
  !relBet afx afy 0 0 bx_ by_ &&
  !isNextBehind 0 0 afx afy bx_ by_ &&
  ((if needsRookBehind 0 0 afx afy (-1) then 1 else 0) +
   (if needsRookBehind 0 0 atx aty (-1) then 1 else 0) +
   (if needsRookBehind lx ly bx_ by_ 1 then 1 else 0) ≤ 2)

def validQMove (lx ly bfx bfy btx bty ax ay : Int) : Bool :=
  !relBetClosed bfx bfy btx bty ax ay &&
  !relBet btx bty 0 0 ax ay &&
  !relBet bfx bfy lx ly ax ay &&
  !isNextBehind lx ly bfx bfy ax ay &&
  ((if needsRookBehind lx ly bfx bfy 1 then 1 else 0) +
   (if needsRookBehind lx ly btx bty 1 then 1 else 0) +
   (if needsRookBehind 0 0 ax ay (-1) then 1 else 0) ≤ 2)

def range17pos : List Int := [1, 2, 3, 4, 5, 6, 7]

theorem mem_range17pos {d : Int} (hlo : 1 ≤ d) (hhi : d ≤ 7) : d ∈ range17pos := by
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- 任意の `L` と半径 `d ∈ 1..7` に対して、直交4点 `{(±d,0), (0,±d)}` のうち
    先手角・馬が占め得るマスは高々2個（同様に後手も高々2個） -/
def bishopAtMostTwoCheck : Bool :=
  range17.all fun lx =>
    range17.all fun ly =>
      if max lx.natAbs ly.natAbs < 2 then true
      else
        range17pos.all fun d =>
          let candsP : List (Int × Int) := [(d, 0), (-d, 0), (0, d), (0, -d)]
          let cntP := candsP.countP fun (ax, ay) =>
            relCross lx ly ax ay != 0 && canResolveNoBishop lx ly 0 0 ax ay 1
          let candsQ : List (Int × Int) := [(lx + d, ly), (lx - d, ly), (lx, ly + d), (lx, ly - d)]
          let cntQ := candsQ.countP fun (bx_, by_) =>
            relCross lx ly bx_ by_ != 0 && canResolveNoBishop 0 0 lx ly bx_ by_ (-1)
          cntP ≤ 2 && cntQ ≤ 2

theorem bishopAtMostTwoCheck_eq_true : bishopAtMostTwoCheck = true := by decide

/-- すべての `(L, (A1, A2), (B1, B2))` に対して、4種の移動すべてを同一の不変量 `H` で
    同時に成立させる角・馬配置が存在しないことの有限検証 -/
def bishopNoConfigCheck : Bool :=
  range17.all fun lx =>
    range17.all fun ly =>
      if max lx.natAbs ly.natAbs < 2 then true
      else
        let pPairs : List (Int × Int × Int × Int) :=
          range17pos.flatMap fun dS =>
            ([-1, 1] : List Int).flatMap fun sx =>
              ([-1, 1] : List Int).filterMap fun sy =>
                let a1x := sx * dS; let a1y := (0 : Int)
                let a2x := (0 : Int); let a2y := sy * dS
                if relCross lx ly a1x a1y != 0 && relCross lx ly a2x a2y != 0 &&
                   canResolveNoBishop lx ly 0 0 a1x a1y 1 &&
                   canResolveNoBishop lx ly 0 0 a2x a2y 1 &&
                   !relBetClosed a1x a1y a2x a2y lx ly then
                  some (a1x, a1y, a2x, a2y)
                else none
        if pPairs.isEmpty then true
        else
          let qPairs : List (Int × Int × Int × Int) :=
            range17pos.flatMap fun dG =>
              ([-1, 1] : List Int).flatMap fun tx =>
                ([-1, 1] : List Int).filterMap fun ty =>
                  let b1x := lx + tx * dG; let b1y := ly
                  let b2x := lx; let b2y := ly + ty * dG
                  if relCross lx ly b1x b1y != 0 && relCross lx ly b2x b2y != 0 &&
                     canResolveNoBishop 0 0 lx ly b1x b1y (-1) &&
                     canResolveNoBishop 0 0 lx ly b2x b2y (-1) &&
                     !relBetClosed b1x b1y b2x b2y 0 0 then
                    some (b1x, b1y, b2x, b2y)
                  else none
          pPairs.all fun (a1x, a1y, a2x, a2y) =>
            qPairs.all fun (b1x, b1y, b2x, b2y) =>
              let hA1 : Nat := if relCross lx ly a1x a1y > 0 then 1 else 0
              let hA2 : Nat := if relCross lx ly a2x a2y > 0 then 1 else 0
              let hB1 : Nat := if relCross lx ly b1x b1y > 0 then 1 else 0
              let hB2 : Nat := if relCross lx ly b2x b2y > 0 then 1 else 0
              ([0, 1, 2, 3] : List Nat).all fun H =>
                let okP12 :=
                  (validPMove lx ly a1x a1y a2x a2y b1x b1y && hA1 + hA2 + hB1 == H) ||
                  (validPMove lx ly a1x a1y a2x a2y b2x b2y && hA1 + hA2 + hB2 == H)
                let okP21 :=
                  (validPMove lx ly a2x a2y a1x a1y b1x b1y && hA1 + hA2 + hB1 == H) ||
                  (validPMove lx ly a2x a2y a1x a1y b2x b2y && hA1 + hA2 + hB2 == H)
                let okQ12 :=
                  (validQMove lx ly b1x b1y b2x b2y a1x a1y && hB1 + hB2 + hA1 == H) ||
                  (validQMove lx ly b1x b1y b2x b2y a2x a2y && hB1 + hB2 + hA2 == H)
                let okQ21 :=
                  (validQMove lx ly b2x b2y b1x b1y a1x a1y && hB1 + hB2 + hA1 == H) ||
                  (validQMove lx ly b2x b2y b1x b1y a2x a2y && hB1 + hB2 + hA2 == H)
                !(okP12 && okP21 && okQ12 && okQ21)

theorem bishopNoConfigCheck_eq_true : bishopNoConfigCheck = true := by decide

namespace MutualCheckCycle

variable (c : MutualCheckCycle)

/-! ## 非睨み移動の基本性質：相異なる半直線・2つの背後飛び駒・空盤面非利き -/

/-- 動く非睨み駒のマス `s` では、空盤面でも相手玉に利いていない（背後の飛び駒が不動駒盤面で通るため） -/
theorem disc_not_attacks_empty {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    pieceAttacks [] p s (c.kingOf p.owner.opponent) = false := by
  have hns : c.stares p s = false := by
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov; exact hmov.1
  obtain ⟨qSq, q, _, _, _, hqbet, hqimm⟩ := c.disc_has_staring_slider_behind hs hmov
  cases h : pieceAttacks [] p s (c.kingOf p.owner.opponent) with
  | false => rfl
  | true =>
    exfalso
    have hnotK := not_unprom_knight_of_betweenOpen hqimm hqbet
    have hst_true : c.stares p s = true := by
      unfold stares
      apply pieceAttacks_of_empty_and_clear h
      intro u hub
      exact pieceAttacks_clear_of_ge_two hqimm hnotK u (betweenOpen_trans_left hqbet hub)
    rw [hns] at hst_true; cases hst_true

/-- 非睨み移動 `f → t` では、`f` と `t` は相手玉から異なる半直線上にある -/
theorem disc_move_diff_rays {i : Fin c.len} {f t : Square} {mp : Piece}
    (hm : c.mv i = .move f t false)
    (hf : Board.get (c.pos i).board f = some mp)
    (hns : c.stares mp f = false) :
    let K := c.kingOf (c.pos i).turn.opponent
    ¬ (signInt ((f.file.val : Int) - K.file.val) = signInt ((t.file.val : Int) - K.file.val) ∧
       signInt ((f.rank.val : Int) - K.rank.val) = signInt ((t.rank.val : Int) - K.rank.val)) := by
  intro K hdir
  obtain ⟨mp0, hf0, hown, hne, hcap, hatt_ft⟩ := c.move_legal_info hm
  rw [hf] at hf0; have := Option.some.inj hf0; subst this
  obtain ⟨hmov_f, hmov_t⟩ := c.nonStaring_move_endpoints_movable hm hf hns
  have hgt_next : Board.get (c.pos (c.nextIdx i)).board t = some mp := by
    rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
    exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
  obtain ⟨q1Sq, q1, hq1g_next, hq1o, hq1a_next, hq1bet, hq1_ne_t, hq1_ne_f, hq1g_i, _⟩ :=
    c.nonStaring_move_unique_checker hm hf hns
  obtain ⟨q2Sq, q2, _, _, _, hq2bet, _⟩ :=
    c.disc_has_staring_slider_behind hgt_next hmov_t
  rw [hown] at hq2bet
  have hr1 : onEightRay K f := (betweenOpen_same_dir hq1bet).1
  have hr2 : onEightRay K t := (betweenOpen_same_dir hq2bet).1
  have hnotK_q1 := not_unprom_knight_of_betweenOpen hq1a_next hq1bet
  -- `betweenOpen f K t` なら `betweenOpen q1Sq K t` となり t が q1 の王手を遮る
  have hnot_fKt : ¬ betweenOpen f K t := by
    intro hft
    have hnone := pieceAttacks_clear_of_ge_two hq1a_next hnotK_q1 t (betweenOpen_trans_left hq1bet hft)
    rw [hgt_next] at hnone; cases hnone
  -- `betweenOpen t K f` なら t は q1Sq の先にあるしかないが、すると q1Sq が f〜t の間にあって移動できない
  have hnot_tKf : ¬ betweenOpen t K f := by
    intro htf
    -- t と q1Sq はどちらも betweenOpen _ K f なので同じ半直線上
    obtain ⟨hr_t, hr_q, hdf, hdr⟩ := same_ray_of_betweenOpen htf hq1bet
    -- t ≠ q1Sq (hq1_ne_t.symm)
    -- もし betweenOpen q1Sq K t なら t が q1 を遮って矛盾
    have hnot_qKt : ¬ betweenOpen q1Sq K t := by
      intro hqt
      have hnone := pieceAttacks_clear_of_ge_two hq1a_next hnotK_q1 t hqt
      rw [hgt_next] at hnone; cases hnone
    -- よって betweenOpen t K q1Sq が成立するしかない！
    have h_tKq : betweenOpen t K q1Sq := by
      by_cases h : betweenOpen t K q1Sq
      · exact h
      · exact (betweenOpen_of_same_ray h hnot_qKt hq1_ne_t.symm hr_t hr_q ⟨hdf, hdr⟩).elim
    -- すると f → q1Sq → t の順に並ぶので betweenOpen f t q1Sq が成立し、q1Sq が mp の移動を遮る！
    have h_ftq : betweenOpen f t q1Sq := by
      rcases betweenOpen_symm htf with ⟨hray_t, m1, hm1, hm1lt, hff, hfr⟩
      rcases betweenOpen_symm h_tKq with ⟨_, m2, hm2, hm2lt, hqf, hqr⟩
      -- f は距離 m1、q1Sq は距離 m2、t は距離 S で m1 < m2 < S
      have hm12 : m1 < m2 := by
        have hdist_of_bet : ∀ {a b u : Square} {m : Nat},
            1 ≤ m → m < max (((a.file.val : Int) - b.file.val).natAbs) (((a.rank.val : Int) - b.rank.val).natAbs) →
            (u.file.val : Int) = b.file.val + (m : Int) * signInt ((a.file.val : Int) - b.file.val) →
            (u.rank.val : Int) = b.rank.val + (m : Int) * signInt ((a.rank.val : Int) - b.rank.val) →
            max (((u.file.val : Int) - b.file.val).natAbs) (((u.rank.val : Int) - b.rank.val).natAbs) = m := by
          intro a b u m hm1' hmlt' huf hur
          have h1 : ((u.file.val : Int) - b.file.val).natAbs ≤ m := by
            rcases signInt_cases ((a.file.val : Int) - b.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at huf; omega)
          have h2 : ((u.rank.val : Int) - b.rank.val).natAbs ≤ m := by
            rcases signInt_cases ((a.rank.val : Int) - b.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at hur; omega)
          have h3 : ((u.file.val : Int) - b.file.val).natAbs = m ∨ ((u.rank.val : Int) - b.rank.val).natAbs = m := by
            by_cases hsf0 : signInt ((a.file.val : Int) - b.file.val) = 0
            · right
              have hne0 : signInt ((a.rank.val : Int) - b.rank.val) ≠ 0 := by
                intro hsr0
                have := (signInt_eq_zero_iff _).mp hsf0
                have := (signInt_eq_zero_iff _).mp hsr0
                omega
              rcases signInt_cases ((a.rank.val : Int) - b.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
                (rw [h] at hur hne0; omega)
            · left
              rcases signInt_cases ((a.file.val : Int) - b.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
                (rw [h] at huf hsf0; omega)
          omega
        change betweenOpen q1Sq K f at hq1bet
        rcases betweenOpen_symm hq1bet with ⟨_, m3, hm3, hm3lt, hff3, hfr3⟩
        have hstep_f := hdist_of_bet hm1 hm1lt hff hfr
        have hstep_q := hdist_of_bet hm2 hm2lt hqf hqr
        have hstep_f3 := hdist_of_bet hm3 hm3lt hff3 hfr3
        omega
      obtain ⟨htf_S, htr_S⟩ := ray_diff_eq_steps_mul_sign hray_t
      let S := max (((t.file.val : Int) - K.file.val).natAbs) (((t.rank.val : Int) - K.rank.val).natAbs)
      let sf := signInt ((t.file.val : Int) - K.file.val)
      let sr := signInt ((t.rank.val : Int) - K.rank.val)
      have hsf_c : sf = 1 ∨ sf = -1 ∨ sf = 0 := by
        rcases signInt_cases ((t.file.val : Int) - K.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [sf, h]
      have hsr_c : sr = 1 ∨ sr = -1 ∨ sr = 0 := by
        rcases signInt_cases ((t.rank.val : Int) - K.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [sr, h]
      have hne_s : ¬(sf = 0 ∧ sr = 0) := by
        rintro ⟨h1, h2⟩
        have := (signInt_eq_zero_iff _).mp h1; have := (signInt_eq_zero_iff _).mp h2; omega
      have htf_f : (t.file.val : Int) - f.file.val = ((S - m1 : Nat) : Int) * sf := by
        have hsm : ((S - m1 : Nat) : Int) = (S : Int) - (m1 : Int) := by omega
        rw [hsm, Int.sub_mul]; dsimp [S, sf] at htf_S ⊢; omega
      have htf_r : (t.rank.val : Int) - f.rank.val = ((S - m1 : Nat) : Int) * sr := by
        have hsm : ((S - m1 : Nat) : Int) = (S : Int) - (m1 : Int) := by omega
        rw [hsm, Int.sub_mul]; dsimp [S, sr] at htr_S ⊢; omega
      have hray_ft : (t.file.val : Int) - f.file.val = 0 ∨ (t.rank.val : Int) - f.rank.val = 0 ∨
          ((t.file.val : Int) - f.file.val).natAbs = ((t.rank.val : Int) - f.rank.val).natAbs := by
        rw [htf_f, htf_r]
        rcases hsf_c with h1 | h1 | h1 <;> rcases hsr_c with h2 | h2 | h2 <;> rw [h1, h2] <;> omega
      have hsign_ft_f : signInt ((t.file.val : Int) - f.file.val) = sf := by
        rw [htf_f]
        rcases hsf_c with h1 | h1 | h1 <;> rw [h1] <;>
        (rcases signInt_cases _ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega)
      have hsign_ft_r : signInt ((t.rank.val : Int) - f.rank.val) = sr := by
        rw [htf_r]
        rcases hsr_c with h2 | h2 | h2 <;> rw [h2] <;>
        (rcases signInt_cases _ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega)
      have hmax_ft : max (((t.file.val : Int) - f.file.val).natAbs) (((t.rank.val : Int) - f.rank.val).natAbs) = S - m1 := by
        rw [htf_f, htf_r]
        rcases hsf_c with h1 | h1 | h1 <;> rcases hsr_c with h2 | h2 | h2 <;>
        (try exact (hne_s ⟨h1, h2⟩).elim) <;> rw [h1, h2] <;> omega
      refine ⟨hray_ft, m2 - m1, by omega, by rw [hmax_ft]; omega, ?_, ?_⟩
      · rw [hsign_ft_f]
        have hm21 : ((m2 - m1 : Nat) : Int) = (m2 : Int) - (m1 : Int) := by omega
        rw [hm21, Int.sub_mul]; dsimp [sf]; omega
      · rw [hsign_ft_r]
        have hm21 : ((m2 - m1 : Nat) : Int) = (m2 : Int) - (m1 : Int) := by omega
        rw [hm21, Int.sub_mul]; dsimp [sr]; omega
    have hnotK_mp := not_unprom_knight_of_betweenOpen hatt_ft h_ftq
    have hnone := pieceAttacks_clear_of_ge_two hatt_ft hnotK_mp q1Sq h_ftq
    rw [hq1g_i] at hnone; cases hnone
  exact betweenOpen_of_same_ray hnot_fKt hnot_tKf hne hr1 hr2 hdir

/-- 非睨み移動 `f → t` の時点 `i` で、移動元 `f` の背後と移動先 `t` の背後に
    **相異なる2つのマス** `q1Sq ≠ q2Sq` に味方の睨み飛び駒が存在する -/
theorem disc_move_two_distinct_sliders {i : Fin c.len} {f t : Square} {mp : Piece}
    (hm : c.mv i = .move f t false)
    (hf : Board.get (c.pos i).board f = some mp)
    (hns : c.stares mp f = false) :
    ∃ q1Sq q1 q2Sq q2,
      q1Sq ≠ q2Sq ∧
      Board.get (c.pos i).board q1Sq = some q1 ∧
      Board.get (c.pos i).board q2Sq = some q2 ∧
      q1.owner = mp.owner ∧ q2.owner = mp.owner ∧
      c.stares q1 q1Sq = true ∧ c.stares q2 q2Sq = true ∧
      betweenOpen q1Sq (c.kingOf mp.owner.opponent) f ∧
      betweenOpen q2Sq (c.kingOf mp.owner.opponent) t ∧
      pieceAttacks c.immobileBoard q1 q1Sq (c.kingOf mp.owner.opponent) = true ∧
      pieceAttacks c.immobileBoard q2 q2Sq (c.kingOf mp.owner.opponent) = true := by
  obtain ⟨mp0, hf0, hown, hne, _, _⟩ := c.move_legal_info hm
  rw [hf] at hf0; have := Option.some.inj hf0; subst this
  obtain ⟨hmov_f, hmov_t⟩ := c.nonStaring_move_endpoints_movable hm hf hns
  have hgt_next : Board.get (c.pos (c.nextIdx i)).board t = some mp := by
    rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
    exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
  obtain ⟨q1Sq, q1, hq1g_i, hq1o, hq1st, hq1bet, hq1imm⟩ :=
    c.disc_has_staring_slider_behind hf hmov_f
  obtain ⟨q2Sq, q2, hq2g_next, hq2o, hq2st, hq2bet, hq2imm⟩ :=
    c.disc_has_staring_slider_behind hgt_next hmov_t
  -- q2Sq は nextIdx i に存在し、q2Sq ≠ t かつ q2Sq ≠ f なので時点 i にも存在する
  have hq2_ne_t : q2Sq ≠ t := (betweenOpen_ne_left hq2bet).symm
  have hq2_ne_f : q2Sq ≠ f := by
    intro heq
    have hf_next : Board.get (c.pos (c.nextIdx i)).board f = none := by
      rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
      rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hne]
      exact board_get_set_eq (c.valid i).wf f none
    rw [heq, hf_next] at hq2g_next; cases hq2g_next
  have hq2g_i : Board.get (c.pos i).board q2Sq = some q2 := by
    rw [c.step_eq i, hm] at hq2g_next; simp only [applyRawMove, hf] at hq2g_next
    rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hq2_ne_t] at hq2g_next
    rwa [board_get_set_ne (c.valid i).wf hq2_ne_f none] at hq2g_next
  have hq1_ne_q2 : q1Sq ≠ q2Sq := by
    intro heq; subst heq
    have hd1 := (betweenOpen_same_dir hq1bet).2
    have hd2 := (betweenOpen_same_dir hq2bet).2
    have hdiff := c.disc_move_diff_rays hm hf hns
    rw [← hown] at hdiff
    exact hdiff ⟨hd1.1.trans hd2.1.symm, hd1.2.trans hd2.2.symm⟩
  exact ⟨q1Sq, q1, q2Sq, q2, hq1_ne_q2, hq1g_i, hq2g_i, hq1o, hq2o, hq1st, hq2st, hq1bet, hq2bet, hq1imm, hq2imm⟩

/-! ## Step A：玉・歩・香・桂・金・成駒（と・成香・成桂・成銀）の一括排除 -/

/-- 非睨み移動で常に前進（先手は rank 減、後手は rank 増）する駒種か -/
def isForwardOnlyKind (p : Piece) : Bool :=
  if p.promoted then
    match p.kind with
    | .pawn | .lance | .knight | .silver => true
    | _ => false
  else
    match p.kind with
    | .pawn | .lance | .knight | .gold => true
    | _ => false

/-- 金型の非睨み異半直線移動は常に前進（`dir = -1` なら `ty < fy`、`dir = 1` なら `fy < ty`）であることの有限検証 -/
private def goldStrictRankCheck : Bool :=
  ([-1, 1] : List Int).all fun dir =>
    range17.all fun fx =>
      range17.all fun fy =>
        if !relOnEightRay fx fy || (max fx.natAbs fy.natAbs == 1 && !(-fy == -dir && fx.natAbs == 1)) then true
        else
          ([-1, 0, 1] : List Int).all fun df =>
            ([-1, 0, 1] : List Int).all fun dr =>
              if !(max df.natAbs dr.natAbs == 1 && !(dr == -dir && df.natAbs == 1)) then true
              else
                let tx := fx + df; let ty := fy + dr
                if !relOnEightRay tx ty || (max tx.natAbs ty.natAbs == 1 && !(-ty == -dir && tx.natAbs == 1)) then true
                else if signInt fx == signInt tx && signInt fy == signInt ty then true
                else if dir == -1 then ty < fy else fy < ty

private theorem goldStrictRankCheck_eq_true : goldStrictRankCheck = true := by decide

/-- 未成銀の非睨み異半直線移動は `{(±1, 0), (0, dir)}` の間に限られることの有限検証 -/
private def silverCoordsCheck : Bool :=
  ([-1, 1] : List Int).all fun dir =>
    range17.all fun fx =>
      range17.all fun fy =>
        let att_fK := ((-fx).natAbs == 1 && (-fy).natAbs == 1) || (-fx == 0 && -fy == dir)
        if !relOnEightRay fx fy || att_fK then true
        else
          ([-1, 0, 1] : List Int).all fun df =>
            ([-1, 0, 1] : List Int).all fun dr =>
              let att_ft := (df.natAbs == 1 && dr.natAbs == 1) || (df == 0 && dr == dir)
              if !att_ft then true
              else
                let tx := fx + df; let ty := fy + dr
                let att_tK := ((-tx).natAbs == 1 && (-ty).natAbs == 1) || (-tx == 0 && -ty == dir)
                if !relOnEightRay tx ty || att_tK then true
                else if signInt fx == signInt tx && signInt fy == signInt ty then true
                else
                  (((fx == 1 || fx == -1) && fy == 0 && tx == 0 && ty == dir) ||
                   (fx == 0 && fy == dir && (tx == 1 || tx == -1) && ty == 0))

private theorem silverCoordsCheck_eq_true : silverCoordsCheck = true := by decide

/-- 純粋幾何補題：金型・歩・香・桂の非睨み移動（相手玉から異なる半直線）は常に段を前進する -/
theorem forwardOnly_strict_rank {p : Piece} {k f t : Square}
    (hfwd : isForwardOnlyKind p = true)
    (hatt : pieceAttacks [] p f t = true)
    (hf_ray : onEightRay k f) (ht_ray : onEightRay k t)
    (hdiff : ¬ (signInt ((f.file.val : Int) - k.file.val) = signInt ((t.file.val : Int) - k.file.val) ∧
                signInt ((f.rank.val : Int) - k.rank.val) = signInt ((t.rank.val : Int) - k.rank.val)))
    (hf_no : pieceAttacks [] p f k = false)
    (ht_no : pieceAttacks [] p t k = false) :
    (if p.owner == .sente then t.rank.val < f.rank.val else f.rank.val < t.rank.val) := by
  have hgold_step : ∀ (pl : Player),
      let dir : Int := if pl == .sente then -1 else 1
      let df : Int := (t.file.val : Int) - f.file.val
      let dr : Int := (t.rank.val : Int) - f.rank.val
      (max df.natAbs dr.natAbs = 1 ∧ !(dr == -dir && df.natAbs == 1)) →
      ¬ (max (((k.file.val : Int) - f.file.val).natAbs) (((k.rank.val : Int) - f.rank.val).natAbs) = 1 ∧
         !((k.rank.val : Int) - f.rank.val == -dir && ((k.file.val : Int) - f.file.val).natAbs == 1)) →
      ¬ (max (((k.file.val : Int) - t.file.val).natAbs) (((k.rank.val : Int) - t.rank.val).natAbs) = 1 ∧
         !((k.rank.val : Int) - t.rank.val == -dir && ((k.file.val : Int) - t.file.val).natAbs == 1)) →
      (if pl == .sente then t.rank.val < f.rank.val else f.rank.val < t.rank.val) := by
    intro pl dir df dr hstep hfno htno
    let fx : Int := (f.file.val : Int) - k.file.val
    let fy : Int := (f.rank.val : Int) - k.rank.val
    have hdir_m : dir ∈ ([-1, 1] : List Int) := by cases pl <;> simp [dir]
    have hfx_m : fx ∈ range17 := mem_range17 (by dsimp [fx]; omega) (by dsimp [fx]; omega)
    have hfy_m : fy ∈ range17 := mem_range17 (by dsimp [fy]; omega) (by dsimp [fy]; omega)
    have hdf_m : df ∈ ([-1, 0, 1] : List Int) := by
      have : df = -1 ∨ df = 0 ∨ df = 1 := by omega
      rcases this with h | h | h <;> simp [h]
    have hdr_m : dr ∈ ([-1, 0, 1] : List Int) := by
      have : dr = -1 ∨ dr = 0 ∨ dr = 1 := by omega
      rcases this with h | h | h <;> simp [h]
    have hchk := goldStrictRankCheck_eq_true
    unfold goldStrictRankCheck at hchk
    simp only [List.all_eq_true] at hchk
    have h1 := hchk dir hdir_m fx hfx_m fy hfy_m
    have hrf : relOnEightRay fx fy = true := relOnEightRay_of_onEightRay hf_ray
    have hfn : (max fx.natAbs fy.natAbs == 1 && !(-fy == -dir && fx.natAbs == 1)) = false := by
      by_cases h : (max fx.natAbs fy.natAbs == 1 && !(-fy == -dir && fx.natAbs == 1)) = true
      · exfalso; apply hfno
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨?_, ?_⟩
        · dsimp [fx, fy] at h; omega
        · have h2 := h.2
          have hkf : ((k.file.val : Int) - f.file.val).natAbs = fx.natAbs := by dsimp [fx]; omega
          have hkr : (k.rank.val : Int) - f.rank.val = -fy := by dsimp [fy]; omega
          rw [hkf, hkr]; exact h2
      · exact Bool.eq_false_iff.mpr h
    simp only [hrf, hfn, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
    have h2 := h1 df hdf_m dr hdr_m
    have hst_b : (max df.natAbs dr.natAbs == 1 && !(dr == -dir && df.natAbs == 1)) = true := by
      simp [hstep.1, hstep.2]
    have htx_e : fx + df = (t.file.val : Int) - k.file.val := by dsimp [fx, df]; omega
    have hty_e : fy + dr = (t.rank.val : Int) - k.rank.val := by dsimp [fy, dr]; omega
    have hrt : relOnEightRay (fx + df) (fy + dr) = true := by
      rw [htx_e, hty_e]; exact relOnEightRay_of_onEightRay ht_ray
    have htn : (max (fx + df).natAbs (fy + dr).natAbs == 1 && !(-(fy + dr) == -dir && (fx + df).natAbs == 1)) = false := by
      rw [htx_e, hty_e]
      by_cases h : (max ((t.file.val : Int) - k.file.val).natAbs ((t.rank.val : Int) - k.rank.val).natAbs == 1 &&
                    !(-((t.rank.val : Int) - k.rank.val) == -dir && ((t.file.val : Int) - k.file.val).natAbs == 1)) = true
      · exfalso; apply htno
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨by omega, ?_⟩
        have hktf : ((k.file.val : Int) - t.file.val).natAbs = ((t.file.val : Int) - k.file.val).natAbs := by omega
        have hktr : (k.rank.val : Int) - t.rank.val = -((t.rank.val : Int) - k.rank.val) := by omega
        rw [hktf, hktr]; exact h.2
      · exact Bool.eq_false_iff.mpr h
    have hns_b : (signInt fx == signInt (fx + df) && signInt fy == signInt (fy + dr)) = false := by
      rw [htx_e, hty_e]; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases ha : signInt fx = signInt ((t.file.val : Int) - k.file.val)
      · right; intro hb; exact hdiff ⟨ha, hb⟩
      · left; exact ha
    simp only [hst_b, hrt, htn, hns_b, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h2
    rw [hty_e] at h2
    cases pl <;> simp [dir, fy] at h2 ⊢ <;> omega
  have hgold_from_att : ∀ (pl : Player) (a b : Square),
      let dir : Int := if pl == .sente then -1 else 1
      let df : Int := (b.file.val : Int) - a.file.val
      let dr : Int := (b.rank.val : Int) - a.rank.val
      (df.natAbs ≤ 1 && dr.natAbs ≤ 1 && !(df == 0 && dr == 0) && !(dr * dir == -1 && df.natAbs == 1)) = true ↔
      (max df.natAbs dr.natAbs = 1 ∧ !(dr == -dir && df.natAbs == 1)) := by
    intro pl a b
    cases pl <;> simp only [beq_self_eq_true, reduceCtorEq, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne] <;>
    constructor <;> intro h <;> (try rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) <;>
      (try rcases h with ⟨h1, h2⟩) <;> simp_all <;> omega
  rcases p with ⟨owner, kind, prom⟩
  dsimp only [isForwardOnlyKind] at hfwd
  cases prom with
  | true =>
    cases kind <;> simp at hfwd
    all_goals (
      unfold pieceAttacks at hatt hf_no ht_no
      dsimp only at hatt hf_no ht_no
      simp only [↓reduceIte] at hatt hf_no ht_no
      exact hgold_step owner
        ((hgold_from_att owner f t).mp hatt)
        (fun h => by have := (hgold_from_att owner f k).mpr h; rw [hf_no] at this; cases this)
        (fun h => by have := (hgold_from_att owner t k).mpr h; rw [ht_no] at this; cases this))
  | false =>
    cases kind with
    | king | rook | bishop | silver => simp at hfwd
    | gold =>
      unfold pieceAttacks at hatt hf_no ht_no
      dsimp only at hatt hf_no ht_no
      simp only [Bool.false_eq_true, ↓reduceIte] at hatt hf_no ht_no
      exact hgold_step owner
        ((hgold_from_att owner f t).mp hatt)
        (fun h => by have := (hgold_from_att owner f k).mpr h; rw [hf_no] at this; cases this)
        (fun h => by have := (hgold_from_att owner t k).mpr h; rw [ht_no] at this; cases this)
    | knight =>
      unfold pieceAttacks at hatt; dsimp only at hatt
      cases owner <;> simp only [beq_self_eq_true, reduceCtorEq, ↓reduceIte, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq, Int.mul_neg, Int.mul_one] at hatt ⊢ <;> omega
    | lance =>
      unfold pieceAttacks at hatt; dsimp only at hatt
      cases owner <;> simp only [beq_self_eq_true, reduceCtorEq, ↓reduceIte, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq, Int.mul_neg, Int.mul_one, decide_eq_true_eq] at hatt ⊢ <;> omega
    | pawn =>
      unfold pieceAttacks at hatt; dsimp only at hatt
      cases owner <;> simp only [beq_self_eq_true, reduceCtorEq, ↓reduceIte, Bool.false_eq_true,
        Bool.and_eq_true, beq_iff_eq, Int.mul_neg, Int.mul_one] at hatt ⊢ <;> omega

/-- 盤面上の自然数総和（段モノバリアント用） -/
def sumBoardNat (f : Square × Piece → Nat) : Board → Nat
  | [] => 0
  | x :: xs => f x + sumBoardNat f xs

theorem sumBoardNat_set {b : Board} (hwf : BoardWF b) (s : Square) (v : Option Piece)
    (f : Square × Piece → Nat) :
    sumBoardNat f (Board.set b s v) +
      (match Board.get b s with | some p => f (s, p) | none => 0) =
    sumBoardNat f b +
      (match v with | some p => f (s, p) | none => 0) := by
  induction b with
  | nil =>
    cases v <;> simp [Board.set, Board.get, sumBoardNat]
  | cons hd tl ih =>
    rcases hd with ⟨sq, p⟩
    have hwf_tl : BoardWF tl := (List.pairwise_cons.mp hwf).2
    by_cases heq : s == sq
    · have hsq : sq = s := (eq_of_beq heq).symm
      subst hsq
      cases v <;> simp [Board.set, Board.get, sumBoardNat] <;> omega
    · have heq_f : (s == sq) = false := Bool.eq_false_iff.mpr heq
      by_cases hlt : s.toNat < sq.toNat
      · simp only [Board.set, Board.get, heq_f, Bool.false_eq_true, ↓reduceIte, hlt]
        cases v <;> simp [sumBoardNat] <;> omega
      · simp only [Board.set, Board.get, heq_f, Bool.false_eq_true, ↓reduceIte, hlt, sumBoardNat]
        have hrec := ih hwf_tl
        omega

/-- 動く非睨み駒は玉・歩・香・桂・金・成駒（と・成香・成桂・成銀）になりえない -/
theorem disc_not_forwardOnly {i : Fin c.len} {f t : Square} {mp : Piece}
    (hm : c.mv i = .move f t false)
    (hf : Board.get (c.pos i).board f = some mp)
    (hns : c.stares mp f = false) :
    isForwardOnlyKind mp = false := by
  -- モノバリアント：非睨み forwardOnly 駒の「相手陣までの残り段数」総和
  let score : Square × Piece → Nat := fun x =>
    if !c.stares x.2 x.1 && isForwardOnlyKind x.2 then
      if x.2.owner == .sente then x.1.rank.val else 8 - x.1.rank.val
    else 0
  let total : Fin c.len → Nat := fun j => sumBoardNat score (c.pos j).board
  have hdec : ∀ j : Fin c.len, total (c.nextIdx j) ≤ total j := by
    intro j
    dsimp only [total]
    rw [c.step_eq j]
    cases hmj : c.mv j with
    | drop dk td =>
      have hst := (c.drop_direct_check hmj).2
      have hleg := c.legal j; rw [hmj] at hleg
      have ht_none : Board.get (c.pos j).board td = none := by
        simp only [isBasicLegal] at hleg
        cases ht : Board.get (c.pos j).board td with
        | none => rfl
        | some _ =>
          by_cases h1 : dk == .king
          · simp [h1] at hleg
          · by_cases h2 : ((c.pos j).handOf (c.pos j).turn).count dk == 0
            · simp [h1, h2] at hleg
            · simp [h1, h2, ht] at hleg
      simp only [applyRawMove]
      have hs := sumBoardNat_set (c.valid j).wf td
        (some { owner := (c.pos j).turn, kind := dk, promoted := false }) score
      rw [ht_none] at hs; dsimp only at hs
      have hsc0 : score (td, { owner := (c.pos j).turn, kind := dk, promoted := false }) = 0 := by
        simp [score, hst]
      rw [hsc0] at hs; omega
    | move fj tj prj =>
      obtain ⟨mpj, hfj, hownj, hnej, _, hattj⟩ := c.move_legal_info hmj
      simp only [applyRawMove, hfj]
      have hs1 := sumBoardNat_set (c.valid j).wf fj none score
      have hs2 := sumBoardNat_set (boardWF_set (c.valid j).wf fj none) tj
        (some { mpj with promoted := if prj then true else mpj.promoted }) score
      rw [hfj] at hs1
      rw [board_get_set_ne (c.valid j).wf (Ne.symm hnej) none] at hs2
      have hcap0 : (match Board.get (c.pos j).board tj with | some p => score (tj, p) | none => 0) = 0 := by
        cases htj : Board.get (c.pos j).board tj with
        | none => rfl
        | some cap => simp [score, c.nonStaring_never_captured hmj htj]
      rw [hcap0] at hs2; dsimp only at hs1 hs2
      cases hst : c.stares mpj fj with
      | true =>
        have hst' := (c.staring_move_direct_check hmj hfj hst).2
        have h1 : score (fj, mpj) = 0 := by simp [score, hst]
        have h2 : score (tj, { mpj with promoted := if prj then true else mpj.promoted }) = 0 := by
          simp only [score, hst', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [h1] at hs1; rw [h2] at hs2; omega
      | false =>
        have hpr := c.nonStaring_never_promotes hmj hfj hst
        subst hpr
        have hmp_id : ({ mpj with promoted := if false then true else mpj.promoted } : Piece) = mpj := by
          cases mpj; rfl
        rw [hmp_id] at hs2 ⊢
        have hns_t : c.stares mpj tj = false := by simpa using c.nonStaring_stays_nonStaring hmj hfj hst
        cases hfw : isForwardOnlyKind mpj with
        | false =>
          have h1 : score (fj, mpj) = 0 := by simp [score, hfw]
          have h2 : score (tj, mpj) = 0 := by simp [score, hfw]
          rw [h1] at hs1; rw [h2] at hs2; omega
        | true =>
          obtain ⟨hmov_f, hmov_t⟩ := c.nonStaring_move_endpoints_movable hmj hfj hst
          have hgt_next : Board.get (c.pos (c.nextIdx j)).board tj = some mpj := by
            rw [c.step_eq j, hmj]; simp only [applyRawMove, hfj]
            exact board_get_set_eq (boardWF_set (c.valid j).wf fj none) tj _
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbet1, hbet2, _, _⟩ :=
            c.disc_move_two_distinct_sliders hmj hfj hst
          have hdiff := c.disc_move_diff_rays hmj hfj hst
          rw [← hownj] at hdiff
          have hstrict := forwardOnly_strict_rank hfw
            (pieceAttacks_to_empty hattj)
            (betweenOpen_same_dir hbet1).1 (betweenOpen_same_dir hbet2).1 hdiff
            (c.disc_not_attacks_empty hfj hmov_f) (c.disc_not_attacks_empty hgt_next hmov_t)
          have h1 : score (fj, mpj) = if mpj.owner == .sente then fj.rank.val else 8 - fj.rank.val := by
            simp [score, hst, hfw]
          have h2 : score (tj, mpj) = if mpj.owner == .sente then tj.rank.val else 8 - tj.rank.val := by
            simp [score, hns_t, hfw]
          rw [h1] at hs1; rw [h2] at hs2
          have := fj.rank.isLt; have := tj.rank.isLt
          cases ho : mpj.owner <;> simp [ho] at hstrict hs1 hs2 <;> omega
  -- もし isForwardOnlyKind mp = true なら時点 i で真に減少し、cycle_const_of_le に矛盾
  cases hfw : isForwardOnlyKind mp with
  | false => rfl
  | true =>
    exfalso
    have heq := c.cycle_const_of_le total hdec i
    obtain ⟨mp0, hf0, hown, hne, _, hatt⟩ := c.move_legal_info hm
    rw [hf] at hf0; have := Option.some.inj hf0; subst this
    obtain ⟨hmov_f, hmov_t⟩ := c.nonStaring_move_endpoints_movable hm hf hns
    have hgt_next : Board.get (c.pos (c.nextIdx i)).board t = some mp := by
      rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
      exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbet1, hbet2, _, _⟩ :=
      c.disc_move_two_distinct_sliders hm hf hns
    have hdiff := c.disc_move_diff_rays hm hf hns
    rw [← hown] at hdiff
    have hstrict := forwardOnly_strict_rank hfw
      (pieceAttacks_to_empty hatt)
      (betweenOpen_same_dir hbet1).1 (betweenOpen_same_dir hbet2).1 hdiff
      (c.disc_not_attacks_empty hf hmov_f) (c.disc_not_attacks_empty hgt_next hmov_t)
    have hns_t : c.stares mp t = false := by simpa using c.nonStaring_stays_nonStaring hm hf hns
    dsimp only [total] at heq
    rw [c.step_eq i, hm] at heq; simp only [applyRawMove, hf] at heq
    have hmp_id : ({ mp with promoted := if false then true else mp.promoted } : Piece) = mp := by
      cases mp; rfl
    rw [hmp_id] at heq
    have hs1 := sumBoardNat_set (c.valid i).wf f none score
    have hs2 := sumBoardNat_set (boardWF_set (c.valid i).wf f none) t (some mp) score
    rw [hf] at hs1
    rw [board_get_set_ne (c.valid i).wf (Ne.symm hne) none] at hs2
    have hcap0 : (match Board.get (c.pos i).board t with | some p => score (t, p) | none => 0) = 0 := by
      cases ht : Board.get (c.pos i).board t with
      | none => rfl
      | some cap => simp [score, c.nonStaring_never_captured hm ht]
    rw [hcap0] at hs2; dsimp only at hs1 hs2
    have h1 : score (f, mp) = if mp.owner == .sente then f.rank.val else 8 - f.rank.val := by
      simp [score, hns, hfw]
    have h2 : score (t, mp) = if mp.owner == .sente then t.rank.val else 8 - t.rank.val := by
      simp [score, hns_t, hfw]
    rw [h1] at hs1; rw [h2] at hs2
    have := f.rank.isLt; have := t.rank.isLt
    cases ho : mp.owner <;> simp [ho] at hstrict hs1 hs2 <;> omega

/-- 任意の動く非睨み駒 `p` は「未成銀」「飛・龍」「角・馬」のいずれかに限られる -/
theorem disc_piece_kind_cases {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    (p.kind = .silver ∧ p.promoted = false) ∨ p.kind = .rook ∨ p.kind = .bishop := by
  have hns : c.stares p s = false := by
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov; exact hmov.1
  obtain ⟨m, _, hall, t, hm, hturn⟩ := c.movable_nonStaring_first_exit hs hmov
  have hks := hall m (Nat.le_refl m)
  have hnfw := c.disc_not_forwardOnly hm hks hns
  have hnotK : p.kind ≠ .king := by
    intro hk
    have hsq := c.kingSq_eq_of_mem hks rfl hk
    rw [c.kings_immobile (c.stepFwd i m)] at hsq
    exact c.king_never_moves (c.stepFwd i m) hm (by rw [hturn]; exact hsq)
  have hbp := (c.valid i).noBadPromo s p (board_get_mem hs)
  rcases p with ⟨owner, kind, prom⟩
  cases prom <;> cases kind <;> simp [isForwardOnlyKind, PieceKind.canPromote] at hnfw hnotK hbp ⊢

/-! ## Step B：銀の排除（補題 5.1） -/

/-- 純粋幾何補題：未成銀の非睨み移動は `{(±1, 0), (0, dir)}` の間の移動に限られる -/
theorem silver_nonStaring_move_coords {owner : Player} {k f t : Square}
    (hatt : pieceAttacks [] { owner := owner, kind := .silver, promoted := false } f t = true)
    (hf_ray : onEightRay k f) (ht_ray : onEightRay k t)
    (hdiff : ¬ (signInt ((f.file.val : Int) - k.file.val) = signInt ((t.file.val : Int) - k.file.val) ∧
                signInt ((f.rank.val : Int) - k.rank.val) = signInt ((t.rank.val : Int) - k.rank.val)))
    (hf_no : pieceAttacks [] { owner := owner, kind := .silver, promoted := false } f k = false)
    (ht_no : pieceAttacks [] { owner := owner, kind := .silver, promoted := false } t k = false) :
    let dir : Int := if owner == .sente then -1 else 1
    (((f.file.val : Int) - k.file.val = 1 ∨ (f.file.val : Int) - k.file.val = -1) ∧
     (f.rank.val : Int) - k.rank.val = 0 ∧
     (t.file.val : Int) - k.file.val = 0 ∧
     (t.rank.val : Int) - k.rank.val = dir) ∨
    ((f.file.val : Int) - k.file.val = 0 ∧
     (f.rank.val : Int) - k.rank.val = dir ∧
     ((t.file.val : Int) - k.file.val = 1 ∨ (t.file.val : Int) - k.file.val = -1) ∧
     (t.rank.val : Int) - k.rank.val = 0) := by
  intro dir
  let fx : Int := (f.file.val : Int) - k.file.val
  let fy : Int := (f.rank.val : Int) - k.rank.val
  let df : Int := (t.file.val : Int) - f.file.val
  let dr : Int := (t.rank.val : Int) - f.rank.val
  have hsilv_iff : ∀ (dx dy : Int),
      ((dy * dir == 1 && decide (dx.natAbs ≤ 1)) || (dy * dir == -1 && dx.natAbs == 1)) =
      ((dx.natAbs == 1 && dy.natAbs == 1) || (dx == 0 && dy == dir)) := by
    intro dx dy
    apply Bool.eq_iff_iff.mpr
    cases owner <;> simp only [dir, beq_self_eq_true, reduceCtorEq, ↓reduceIte, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Int.mul_neg, Int.mul_one] <;> omega
  have hatt' : ((df.natAbs == 1 && dr.natAbs == 1) || (df == 0 && dr == dir)) = true := by
    rw [← hsilv_iff df dr]; unfold pieceAttacks at hatt; simpa [dir, df, dr] using hatt
  have hfn' : (((-fx).natAbs == 1 && (-fy).natAbs == 1) || (-fx == 0 && -fy == dir)) = false := by
    rw [← hsilv_iff (-fx) (-fy)]; unfold pieceAttacks at hf_no
    have h1 : (k.file.val : Int) - f.file.val = -fx := by dsimp [fx]; omega
    have h2 : (k.rank.val : Int) - f.rank.val = -fy := by dsimp [fy]; omega
    simpa [dir, h1, h2] using hf_no
  have htx_e : fx + df = (t.file.val : Int) - k.file.val := by dsimp [fx, df]; omega
  have hty_e : fy + dr = (t.rank.val : Int) - k.rank.val := by dsimp [fy, dr]; omega
  have htn' : (((-(fx + df)).natAbs == 1 && (-(fy + dr)).natAbs == 1) || (-(fx + df) == 0 && -(fy + dr) == dir)) = false := by
    rw [← hsilv_iff (-(fx + df)) (-(fy + dr))]; unfold pieceAttacks at ht_no
    have h1 : (k.file.val : Int) - t.file.val = -(fx + df) := by rw [htx_e]; omega
    have h2 : (k.rank.val : Int) - t.rank.val = -(fy + dr) := by rw [hty_e]; omega
    simpa [dir, h1, h2] using ht_no
  have hdir_m : dir ∈ ([-1, 1] : List Int) := by cases owner <;> simp [dir]
  have hfx_m : fx ∈ range17 := mem_range17 (by dsimp [fx]; omega) (by dsimp [fx]; omega)
  have hfy_m : fy ∈ range17 := mem_range17 (by dsimp [fy]; omega) (by dsimp [fy]; omega)
  have hdf_m : df ∈ ([-1, 0, 1] : List Int) := by
    have : df = -1 ∨ df = 0 ∨ df = 1 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hatt'; cases owner <;> simp [dir] at hatt' <;> omega
    rcases this with h | h | h <;> simp [h]
  have hdr_m : dr ∈ ([-1, 0, 1] : List Int) := by
    have : dr = -1 ∨ dr = 0 ∨ dr = 1 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hatt'; cases owner <;> simp [dir] at hatt' <;> omega
    rcases this with h | h | h <;> simp [h]
  have hrf : relOnEightRay fx fy = true := relOnEightRay_of_onEightRay hf_ray
  have hrt : relOnEightRay (fx + df) (fy + dr) = true := by
    rw [htx_e, hty_e]; exact relOnEightRay_of_onEightRay ht_ray
  have hns_b : (signInt fx == signInt (fx + df) && signInt fy == signInt (fy + dr)) = false := by
    rw [htx_e, hty_e]; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases ha : signInt fx = signInt ((t.file.val : Int) - k.file.val)
    · right; intro hb; exact hdiff ⟨ha, hb⟩
    · left; exact ha
  have hchk := silverCoordsCheck_eq_true
  unfold silverCoordsCheck at hchk
  simp only [List.all_eq_true] at hchk
  have h1 := hchk dir hdir_m fx hfx_m fy hfy_m
  simp only [hrf, hfn', Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 df hdf_m dr hdr_m
  simp only [hatt', hrt, htn', hns_b, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h2
  rw [htx_e, hty_e] at h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  dsimp only [fx, fy] at h2
  rcases h2 with ⟨⟨⟨h1, h2'⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2'⟩, h3⟩, h4⟩
  · exact Or.inl ⟨h1, h2', h3, h4⟩
  · exact Or.inr ⟨h1, h2', h3, h4⟩

/-- 銀の移動時、盤上に味方飛車が 2 枚いるので敵の王手駒は飛車になれず、
    したがって `silverCanResolveNoEnemyRook` が成立しなければならない -/
theorem silver_resolve_no_enemy_rook {i : Fin c.len} {f t : Square} {mp : Piece}
    (hm : c.mv i = .move f t false)
    (hf : Board.get (c.pos i).board f = some mp)
    (hns : c.stares mp f = false)
    (hmp_s : mp.kind = .silver ∧ mp.promoted = false) :
    let K := c.kingOf mp.owner.opponent
    let L := c.kingOf mp.owner
    let sgn : Int := if mp.owner == .sente then 1 else -1
    silverCanResolveNoEnemyRook
      (sgn * ((L.file.val : Int) - K.file.val)) (sgn * ((L.rank.val : Int) - K.rank.val))
      (sgn * ((t.file.val : Int) - K.file.val)) (sgn * ((t.rank.val : Int) - K.rank.val))
      (sgn * ((f.file.val : Int) - K.file.val)) (sgn * ((f.rank.val : Int) - K.rank.val)) = true := by
  rcases mp with ⟨owner, kind, prom⟩
  dsimp only at hmp_s ⊢; rcases hmp_s with ⟨rfl, rfl⟩
  let K := c.kingOf owner.opponent
  let L := c.kingOf owner
  let sgn : Int := if owner == .sente then 1 else -1
  change silverCanResolveNoEnemyRook
      (sgn * ((L.file.val : Int) - K.file.val)) (sgn * ((L.rank.val : Int) - K.rank.val))
      (sgn * ((t.file.val : Int) - K.file.val)) (sgn * ((t.rank.val : Int) - K.rank.val))
      (sgn * ((f.file.val : Int) - K.file.val)) (sgn * ((f.rank.val : Int) - K.rank.val)) = true
  obtain ⟨mp0, hf0, hown, hne, _, hatt⟩ := c.move_legal_info hm
  rw [hf] at hf0; have := Option.some.inj hf0; subst this
  obtain ⟨hmov_f, hmov_t⟩ := c.nonStaring_move_endpoints_movable hm hf hns
  have hgt_next : Board.get (c.pos (c.nextIdx i)).board t = some { owner := owner, kind := .silver, promoted := false } := by
    rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
    exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
  -- 1. 時点 i で味方飛車が 2 枚盤上にある（f, t それぞれの背後が香車では睨めないため！）
  obtain ⟨q1Sq, q1, q2Sq, q2, hq12, hq1g, hq2g, hq1o, hq2o, _, _, hq1bet, hq2bet, hq1imm, hq2imm⟩ :=
    c.disc_move_two_distinct_sliders hm hf hns
  dsimp only at hq1o hq2o hq1bet hq2bet hq1imm hq2imm
  have hdiff := c.disc_move_diff_rays hm hf hns; dsimp only at hdiff; rw [← hown] at hdiff
  have hcoords := silver_nonStaring_move_coords (owner := owner)
    (pieceAttacks_to_empty hatt)
    (betweenOpen_same_dir hq1bet).1 (betweenOpen_same_dir hq2bet).1 hdiff
    (c.disc_not_attacks_empty hf hmov_f)
    (c.disc_not_attacks_empty hgt_next hmov_t)
  -- どちらも飛車・龍であることを確認
  have hq1_rook : q1.kind = .rook := by
    have hdir1 := betweenOpen_same_dir hq1bet
    have h1 := (slider_kind_of_betweenOpen hq1imm hq1bet).2
    have horth : q1Sq.file.val = (c.kingOf owner.opponent).file.val ∨ q1Sq.rank.val = (c.kingOf owner.opponent).rank.val := by
      rcases hcoords with ⟨hfx, hfy, _, _⟩ | ⟨hfx, hfy, _, _⟩
      · right
        have hsr := hdir1.2.2
        have h0 : signInt ((f.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = 0 := (signInt_eq_zero_iff _).mpr hfy
        have h0' := (signInt_eq_zero_iff _).mp (hsr.symm.trans h0); omega
      · left
        have hsf := hdir1.2.1
        have h0 : signInt ((f.file.val : Int) - (c.kingOf owner.opponent).file.val) = 0 := (signInt_eq_zero_iff _).mpr hfx
        have h0' := (signInt_eq_zero_iff _).mp (hsf.symm.trans h0); omega
    rcases h1 horth with hr | ⟨_, _, hfile, hlance⟩
    · exact hr
    · exfalso
      have hsr := hdir1.2.2
      rw [hq1o] at hlance
      rcases hcoords with ⟨hfx, hfy, _, _⟩ | ⟨hfx, hfy, _, _⟩
      · have hsf := hdir1.2.1
        have h0 : signInt ((q1Sq.file.val : Int) - (c.kingOf owner.opponent).file.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
        have h0' := (signInt_eq_zero_iff _).mp (hsf.trans h0); omega
      · cases hmo : owner <;> simp [hmo] at hfy hlance
        · have h1' : signInt ((f.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = -1 := (signInt_eq_neg_one_iff _).mpr (by rw [hmo]; omega)
          have h2' : signInt ((q1Sq.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = 1 := (signInt_eq_one_iff _).mpr (by rw [hmo]; omega)
          rw [h1', h2'] at hsr; omega
        · have h1' : signInt ((f.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = 1 := (signInt_eq_one_iff _).mpr (by rw [hmo]; omega)
          have h2' : signInt ((q1Sq.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = -1 := (signInt_eq_neg_one_iff _).mpr (by rw [hmo]; omega)
          rw [h1', h2'] at hsr; omega
  have hq2_rook : q2.kind = .rook := by
    have hdir2 := betweenOpen_same_dir hq2bet
    have h2 := (slider_kind_of_betweenOpen hq2imm hq2bet).2
    have horth : q2Sq.file.val = (c.kingOf owner.opponent).file.val ∨ q2Sq.rank.val = (c.kingOf owner.opponent).rank.val := by
      rcases hcoords with ⟨_, _, htx, hty⟩ | ⟨_, _, htx, hty⟩
      · left
        have hsf := hdir2.2.1
        have h0 : signInt ((t.file.val : Int) - (c.kingOf owner.opponent).file.val) = 0 := (signInt_eq_zero_iff _).mpr htx
        have h0' := (signInt_eq_zero_iff _).mp (hsf.symm.trans h0); omega
      · right
        have hsr := hdir2.2.2
        have h0 : signInt ((t.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = 0 := (signInt_eq_zero_iff _).mpr hty
        have h0' := (signInt_eq_zero_iff _).mp (hsr.symm.trans h0); omega
    rcases h2 horth with hr | ⟨_, _, hfile, hlance⟩
    · exact hr
    · exfalso
      have hsr := hdir2.2.2
      rw [hq2o] at hlance
      rcases hcoords with ⟨_, _, htx, hty⟩ | ⟨_, _, htx, hty⟩
      · cases hmo : owner <;> simp [hmo] at hty hlance
        · have h1' : signInt ((t.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = -1 := (signInt_eq_neg_one_iff _).mpr (by rw [hmo]; omega)
          have h2' : signInt ((q2Sq.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = 1 := (signInt_eq_one_iff _).mpr (by rw [hmo]; omega)
          rw [h1', h2'] at hsr; omega
        · have h1' : signInt ((t.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = 1 := (signInt_eq_one_iff _).mpr (by rw [hmo]; omega)
          have h2' : signInt ((q2Sq.rank.val : Int) - (c.kingOf owner.opponent).rank.val) = -1 := (signInt_eq_neg_one_iff _).mpr (by rw [hmo]; omega)
          rw [h1', h2'] at hsr; omega
      · have hsf := hdir2.2.1
        have h0 : signInt ((q2Sq.file.val : Int) - (c.kingOf owner.opponent).file.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
        have h0' := (signInt_eq_zero_iff _).mp (hsf.trans h0); omega
  -- 2. 時点 i の敵王手駒 e は飛車・龍になりえない（もしそうなら盤上に飛車が3枚で矛盾！）
  obtain ⟨e, heg, heo, hea, _⟩ := c.chkSq_spec i
  rw [← hown] at heo hea
  have he_not_rook : e.kind ≠ .rook := by
    intro her
    have he1 : c.chkSq i ≠ q1Sq := by
      intro heq; rw [heq, hq1g] at heg; have := Option.some.inj heg
      rw [← this, hq1o] at heo; exact Player.opponent_ne _ heo.symm
    have he2 : c.chkSq i ≠ q2Sq := by
      intro heq; rw [heq, hq2g] at heg; have := Option.some.inj heg
      rw [← this, hq2o] at heo; exact Player.opponent_ne _ heo.symm
    have hge3 := board_countP_ge_three (p := fun x => x.2.kind == .rook) (c.valid i).wf hq12 he1.symm he2.symm hq1g hq2g heg
      (by simp [hq1_rook]) (by simp [hq2_rook]) (by simp [her])
    have hle2 := board_rooks_le_two (c.valid i)
    omega
  -- 3. 系 3.4 より t = chkSq i ∨ betweenOpen (chkSq i) L t
  have hres := c.move_dest_resolves_check i
  dsimp only [moveDest] at hres; rw [hm, ← hown] at hres
  -- 変換（sgn による 180° 回転は relBet を保存する）
  have hrelBet_rot : ∀ a b u : Square,
      relBet (sgn * ((a.file.val : Int) - K.file.val)) (sgn * ((a.rank.val : Int) - K.rank.val))
             (sgn * ((b.file.val : Int) - K.file.val)) (sgn * ((b.rank.val : Int) - K.rank.val))
             (sgn * ((u.file.val : Int) - K.file.val)) (sgn * ((u.rank.val : Int) - K.rank.val)) =
      relBet a.file.val a.rank.val b.file.val b.rank.val u.file.val u.rank.val := by
    intro a b u
    cases hmo : owner
    · simp only [sgn, hmo, beq_self_eq_true, ↓reduceIte, Int.one_mul]
      exact relBet_shift K.file.val K.rank.val a.file.val a.rank.val b.file.val b.rank.val u.file.val u.rank.val
    · have hgf : (Player.gote == Player.sente) = false := rfl
      simp only [sgn, hmo, hgf, Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.one_mul]
      rw [relBet_neg]
      exact relBet_shift K.file.val K.rank.val a.file.val a.rank.val b.file.val b.rank.val u.file.val u.rank.val
  -- relBet t L f = false（もし true なら f の銀が e の王手を遮ってしまう）
  have hnot_bet_f : relBet (sgn * ((t.file.val : Int) - K.file.val)) (sgn * ((t.rank.val : Int) - K.rank.val))
                           (sgn * ((L.file.val : Int) - K.file.val)) (sgn * ((L.rank.val : Int) - K.rank.val))
                           (sgn * ((f.file.val : Int) - K.file.val)) (sgn * ((f.rank.val : Int) - K.rank.val)) = false := by
    rw [hrelBet_rot]
    cases hb : relBet t.file.val t.rank.val L.file.val L.rank.val f.file.val f.rank.val with
    | false => rfl
    | true =>
      exfalso
      -- relBet = true から betweenOpen t L f を復元
      have hbt : betweenOpen t L f := by
        unfold relBet at hb; dsimp only at hb
        split at hb
        · cases hb
        · rename_i hcond
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
                     not_or, not_and] at hcond
          rw [List.any_eq_true] at hb
          obtain ⟨m, hm_mem, hm_pred⟩ := hb
          rw [List.mem_range] at hm_mem
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
          have hray_tL : (L.file.val : Int) - t.file.val = 0 ∨ (L.rank.val : Int) - t.rank.val = 0 ∨
              ((L.file.val : Int) - t.file.val).natAbs = ((L.rank.val : Int) - t.rank.val).natAbs := by
            have := hcond.2
            by_cases h1 : (L.file.val : Int) - t.file.val = 0
            · exact Or.inl h1
            · by_cases h2 : (L.rank.val : Int) - t.rank.val = 0
              · exact Or.inr (Or.inl h2)
              · by_cases h3 : ((L.file.val : Int) - t.file.val).natAbs = ((L.rank.val : Int) - t.rank.val).natAbs
                · exact Or.inr (Or.inr h3)
                · exfalso; apply this; simp [h1, h2, h3]
          exact ⟨hray_tL, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
      have hbet_ef : betweenOpen (c.chkSq i) L f := by
        rcases hres with rfl | hbet_et
        · exact hbt
        · exact betweenOpen_trans_left hbet_et hbt
      have hnotK := not_unprom_knight_of_betweenOpen hea hbet_ef
      have hnone := pieceAttacks_clear_of_ge_two hea hnotK f hbet_ef
      rw [hf] at hnone; cases hnone
  -- 残りの silverCanResolveNoEnemyRook の条件を hea + hres + he_not_rook から確認
  unfold silverCanResolveNoEnemyRook
  dsimp only
  rw [hnot_bet_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  let dx := sgn * ((t.file.val : Int) - K.file.val) - sgn * ((L.file.val : Int) - K.file.val)
  let dy := sgn * ((t.rank.val : Int) - K.rank.val) - sgn * ((L.rank.val : Int) - K.rank.val)
  have hdx_eq : dx = sgn * ((t.file.val : Int) - L.file.val) := by
    dsimp only [dx, sgn]; cases owner <;> simp <;> omega
  have hdy_eq : dy = sgn * ((t.rank.val : Int) - L.rank.val) := by
    dsimp only [dy, sgn]; cases owner <;> simp <;> omega
  by_cases hd1 : (max dx.natAbs dy.natAbs == 1) = true
  · dsimp only [dx, dy] at hd1; simp only [hd1, ↓reduceIte]
  · dsimp only [dx, dy] at hd1; simp only [hd1, Bool.false_eq_true, ↓reduceIte]
    by_cases hkn : (dx.natAbs == 1 && dy == -2) = true
    · dsimp only [dx, dy] at hkn; simp only [hkn, ↓reduceIte]
    · dsimp only [dx, dy] at hkn; simp only [hkn, Bool.false_eq_true, ↓reduceIte]
      -- 距離1でも桂馬でもないので、t 〜 L は距離2以上の8方向、かつ K が間になく、縦横なら敵香車向き
      have hd_ge2 : max (((t.file.val : Int) - L.file.val).natAbs) (((t.rank.val : Int) - L.rank.val).natAbs) ≥ 2 := by
        have hne_tL : t ≠ L := by
          intro heq; dsimp only [L] at heq
          obtain ⟨kp, hgk, hok, _⟩ := c.kingOf_get i owner
          rw [← heq] at hgk
          obtain ⟨mp', hf', hown', _, hcap', _⟩ := c.move_legal_info hm
          have hne_o := hcap' kp hgk
          rw [hf] at hf'; have := Option.some.inj hf'; subst this
          rw [← hown', hok] at hne_o; exact Player.opponent_ne _ hne_o.symm
        have := square_ne_iff.mp hne_tL
        have hd1' : ¬ (max dx.natAbs dy.natAbs == 1) = true := hd1
        rw [hdx_eq, hdy_eq] at hd1'
        cases hmo : owner <;> simp [sgn, hmo] at hd1' <;> omega
      -- K が t〜L の間にないこと
      have hnot_bet_K : relBet (sgn * ((t.file.val : Int) - K.file.val)) (sgn * ((t.rank.val : Int) - K.rank.val))
                               (sgn * ((L.file.val : Int) - K.file.val)) (sgn * ((L.rank.val : Int) - K.rank.val)) 0 0 = false := by
        have hrotK : relBet (sgn * ((t.file.val : Int) - K.file.val)) (sgn * ((t.rank.val : Int) - K.rank.val))
                            (sgn * ((L.file.val : Int) - K.file.val)) (sgn * ((L.rank.val : Int) - K.rank.val)) 0 0 =
                     relBet t.file.val t.rank.val L.file.val L.rank.val K.file.val K.rank.val := by
          have := hrelBet_rot t L K; simpa using this
        rw [hrotK]
        cases hb : relBet t.file.val t.rank.val L.file.val L.rank.val K.file.val K.rank.val with
        | false => rfl
        | true =>
          exfalso
          have hbt : betweenOpen t L K := by
            unfold relBet at hb; dsimp only at hb
            split at hb
            · cases hb
            · rename_i hcond
              simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
                         not_or, not_and] at hcond
              rw [List.any_eq_true] at hb
              obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
              have hray_tL : (L.file.val : Int) - t.file.val = 0 ∨ (L.rank.val : Int) - t.rank.val = 0 ∨
                  ((L.file.val : Int) - t.file.val).natAbs = ((L.rank.val : Int) - t.rank.val).natAbs := by
                have := hcond.2
                by_cases h1 : (L.file.val : Int) - t.file.val = 0
                · exact Or.inl h1
                · by_cases h2 : (L.rank.val : Int) - t.rank.val = 0
                  · exact Or.inr (Or.inl h2)
                  · by_cases h3 : ((L.file.val : Int) - t.file.val).natAbs = ((L.rank.val : Int) - t.rank.val).natAbs
                    · exact Or.inr (Or.inr h3)
                    · exfalso; apply this; simp [h1, h2, h3]
              exact ⟨hray_tL, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
          have hbet_eK : betweenOpen (c.chkSq i) L K := by
            rcases hres with rfl | hbet_et
            · exact hbt
            · exact betweenOpen_trans_left hbet_et hbt
          have hnotK := not_unprom_knight_of_betweenOpen hea hbet_eK
          have hnone := pieceAttacks_clear_of_ge_two hea hnotK K hbet_eK
          obtain ⟨kp, hgk, _, _⟩ := c.kingOf_get i owner.opponent
          rw [hgk] at hnone; cases hnone
      -- t と L は 8 方向上にあり、縦横なら敵香車の向き（he_not_rook より！）
      have hray_and_lance : relOnEightRay dx dy = true ∧
          ((dx != 0 && dy != 0) = true ∨ (dx == 0 && dy < 0) = true) := by
        rcases hres with hteq | hbet_et
        · -- t = chkSq i で距離 ≥ 2、桂馬でもない（hkn = false）ので e は飛び駒で飛車でない → 角・馬か香車
          rw [← hteq] at hea
          change pieceAttacks (c.pos i).board e t L = true at hea
          have hkn' : ¬ (dx.natAbs == 1 && dy == -2) = true := hkn
          rw [hdx_eq, hdy_eq] at hkn'
          rcases e with ⟨eo, ek, ep⟩
          dsimp only at heo he_not_rook
          subst heo
          unfold pieceAttacks at hea; dsimp only at hea
          have hdiag_goal : ((t.file.val : Int) - L.file.val).natAbs = ((t.rank.val : Int) - L.rank.val).natAbs →
              relOnEightRay dx dy = true ∧ ((dx != 0 && dy != 0) = true ∨ (dx == 0 && dy < 0) = true) := by
            intro hdg
            rw [hdx_eq, hdy_eq]; unfold relOnEightRay
            cases hmo : owner <;> simp only [sgn, hmo, beq_self_eq_true, reduceCtorEq, ↓reduceIte,
              Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true,
              beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, decide_eq_true_eq] <;>
            exact ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
          have hlance_goal : (t.file.val : Int) - L.file.val = 0 →
              (if owner == .sente then (t.rank.val : Int) < L.rank.val else (t.rank.val : Int) > L.rank.val) →
              relOnEightRay dx dy = true ∧ ((dx != 0 && dy != 0) = true ∨ (dx == 0 && dy < 0) = true) := by
            intro hf0 hdir
            rw [hdx_eq, hdy_eq]; unfold relOnEightRay
            cases hmo : owner <;> simp only [sgn, hmo, beq_self_eq_true, reduceCtorEq, ↓reduceIte,
              Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true,
              beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, decide_eq_true_eq] at hdir ⊢ <;>
            exact ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
          cases ep
          · simp only [Bool.false_eq_true, ↓reduceIte] at hea
            cases ek with
            | rook => exact (he_not_rook rfl).elim
            | bishop =>
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hea
              exact hdiag_goal (by omega)
            | lance =>
              cases hmo : owner <;> simp only [hmo, Player.opponent, beq_self_eq_true, reduceCtorEq,
                ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Int.mul_neg, Int.mul_one] at hea
              · exact hlance_goal (by omega) (by simp [hmo]; omega)
              · exact hlance_goal (by omega) (by simp [hmo]; omega)
            | king | gold | silver | knight | pawn =>
              cases hmo : owner <;> simp only [hmo, Player.opponent, sgn, beq_self_eq_true, reduceCtorEq,
                ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq, Int.mul_neg, Int.mul_one] at hea hkn' hd_ge2 <;> omega
          · simp only [↓reduceIte] at hea
            cases ek with
            | rook => exact (he_not_rook rfl).elim
            | bishop =>
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hea
              rcases hea with ⟨⟨hdg, _⟩, _⟩ | h1
              · exact hdiag_goal (by omega)
              · omega
            | king | gold | silver | knight | lance | pawn =>
              cases hmo : owner <;> simp only [hmo, Player.opponent, beq_self_eq_true, reduceCtorEq,
                ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq, Int.mul_neg, Int.mul_one] at hea hd_ge2 <;> omega
        · -- betweenOpen (chkSq i) L t なので e は飛び駒かつ飛車でない → 角・馬か香車
          change betweenOpen (c.chkSq i) L t at hbet_et
          change pieceAttacks (c.pos i).board e (c.chkSq i) L = true at hea
          have hdir_et := betweenOpen_same_dir hbet_et
          have hray_t : (t.file.val : Int) - L.file.val = 0 ∨ (t.rank.val : Int) - L.rank.val = 0 ∨
              ((t.file.val : Int) - L.file.val).natAbs = ((t.rank.val : Int) - L.rank.val).natAbs :=
            hdir_et.1.1
          have hrel_ray : relOnEightRay dx dy = true := by
            unfold relOnEightRay
            rw [hdx_eq, hdy_eq]
            have hne := square_ne_iff.mp hdir_et.1.2.symm
            cases hmo : owner <;> simp only [sgn, hmo, beq_self_eq_true, reduceCtorEq, ↓reduceIte,
              Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true,
              beq_iff_eq, beq_eq_false_iff_ne] <;> omega
          refine ⟨hrel_ray, ?_⟩
          by_cases hdiag : (dx != 0 && dy != 0) = true
          · exact Or.inl hdiag
          · right
            have horth_t : t.file.val = L.file.val ∨ t.rank.val = L.rank.val := by
              by_cases hdx0 : dx = 0
              · left; rw [hdx_eq] at hdx0; cases hmo : owner <;> simp [sgn, hmo] at hdx0 <;> omega
              · by_cases hdy0 : dy = 0
                · right; rw [hdy_eq] at hdy0; cases hmo : owner <;> simp [sgn, hmo] at hdy0 <;> omega
                · exfalso; apply hdiag; simp [hdx0, hdy0]
            have horth_e : (c.chkSq i).file.val = L.file.val ∨ (c.chkSq i).rank.val = L.rank.val := by
              rcases horth_t with hf0 | hr0
              · left
                have hsf := hdir_et.2.1
                have : signInt ((t.file.val : Int) - L.file.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
                have := (signInt_eq_zero_iff _).mp (hsf.symm.trans this); omega
              · right
                have hsr := hdir_et.2.2
                have : signInt ((t.rank.val : Int) - L.rank.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
                have := (signInt_eq_zero_iff _).mp (hsr.symm.trans this); omega
            rcases (slider_kind_of_betweenOpen hea hbet_et).2 horth_e with hr | ⟨_, _, hfile, hlance⟩
            · exact (he_not_rook hr).elim
            · rw [heo] at hlance
              have hsf := hdir_et.2.1; have hsr := hdir_et.2.2
              have htf0 : (t.file.val : Int) - L.file.val = 0 := by
                have : signInt (((c.chkSq i).file.val : Int) - L.file.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
                exact (signInt_eq_zero_iff _).mp (hsf.trans this)
              cases hmo : owner <;> simp [hmo, Player.opponent] at hlance
              · have : signInt (((c.chkSq i).rank.val : Int) - L.rank.val) = -1 := (signInt_eq_neg_one_iff _).mpr (by omega)
                have htr_lt : (t.rank.val : Int) - L.rank.val < 0 := (signInt_eq_neg_one_iff _).mp (hsr.trans this)
                simp [hdx_eq, hdy_eq, sgn, hmo, htf0]; omega
              · have : signInt (((c.chkSq i).rank.val : Int) - L.rank.val) = 1 := (signInt_eq_one_iff _).mpr (by omega)
                have htr_gt : (t.rank.val : Int) - L.rank.val > 0 := (signInt_eq_one_iff _).mp (hsr.trans this)
                simp [hdx_eq, hdy_eq, sgn, hmo, htf0]; omega
      dsimp only [dx, dy] at hray_and_lance
      simp only [hray_and_lance.1, hnot_bet_K, Bool.not_true, Bool.or_self,
                 Bool.false_eq_true, ↓reduceIte]
      rcases hray_and_lance.2 with h1 | h2
      · simp [h1]
      · by_cases h1 : (dx != 0 && dy != 0) = true
        · dsimp only [dx, dy] at h1; simp [h1]
        · dsimp only [dx, dy] at h1; simp [h1, h2]

/-- **補題 5.1**：動く非睨み駒は未成銀になりえない -/
theorem disc_not_silver {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    ¬ (p.kind = .silver ∧ p.promoted = false) := by
  rintro ⟨hpk, hpp⟩
  rcases p with ⟨owner, kind, prom⟩
  dsimp only at hpk hpp; subst hpk; subst hpp
  have hns : c.stares { owner := owner, kind := .silver, promoted := false } s = false := by
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov; exact hmov.1
  obtain ⟨m1, _, hall1, t1, hm1, hturn1⟩ := c.movable_nonStaring_first_exit hs hmov
  let i1 := c.stepFwd i m1
  have hs1 : Board.get (c.pos i1).board s = some { owner := owner, kind := .silver, promoted := false } := hall1 m1 (Nat.le_refl m1)
  have hmov_t1 := (c.nonStaring_move_endpoints_movable hm1 hs1 hns).2
  have hgt1_next : Board.get (c.pos (c.nextIdx i1)).board t1 = some { owner := owner, kind := .silver, promoted := false } := by
    rw [c.step_eq i1, hm1]; simp only [applyRawMove, hs1]
    exact board_get_set_eq (boardWF_set (c.valid i1).wf s none) t1 _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbet_s, hbet_t1, _, _⟩ :=
    c.disc_move_two_distinct_sliders hm1 hs1 hns
  have hdiff1 := c.disc_move_diff_rays hm1 hs1 hns
  dsimp only [i1] at hdiff1; dsimp only at hturn1
  rw [hturn1] at hdiff1
  have hcoords1 := silver_nonStaring_move_coords (owner := owner)
    (by obtain ⟨mp1, hf1, _, _, _, ha1⟩ := c.move_legal_info hm1
        rw [hs1] at hf1; have := Option.some.inj hf1; subst this; exact pieceAttacks_to_empty ha1)
    (betweenOpen_same_dir hbet_s).1 (betweenOpen_same_dir hbet_t1).1 hdiff1
    (c.disc_not_attacks_empty hs1 hmov)
    (c.disc_not_attacks_empty hgt1_next hmov_t1)
  let K := c.kingOf owner.opponent
  let L := c.kingOf owner
  let sgn : Int := if owner == .sente then 1 else -1
  have hex_pair : ∃ (A1 A2 : Square) (j1 j2 : Fin c.len),
      ((A1.file.val : Int) - K.file.val = 1 ∨ (A1.file.val : Int) - K.file.val = -1) ∧
      (A1.rank.val : Int) - K.rank.val = 0 ∧
      (A2.file.val : Int) - K.file.val = 0 ∧
      (A2.rank.val : Int) - K.rank.val = (if owner == .sente then -1 else 1) ∧
      c.mv j1 = .move A1 A2 false ∧ Board.get (c.pos j1).board A1 = some { owner := owner, kind := .silver, promoted := false } ∧
      c.stares { owner := owner, kind := .silver, promoted := false } A1 = false ∧
      c.mv j2 = .move A2 A1 false ∧ Board.get (c.pos j2).board A2 = some { owner := owner, kind := .silver, promoted := false } ∧
      c.stares { owner := owner, kind := .silver, promoted := false } A2 = false := by
    rcases hcoords1 with ⟨hfx, hfy, htx, hty⟩ | ⟨hfx, hfy, htx, hty⟩
    · obtain ⟨j2, f2, hm2, hf2, hturn2, hj2_after⟩ := c.movable_nonStaring_exists_entry hs1 hmov
      have hns_f2 : c.stares { owner := owner, kind := .silver, promoted := false } f2 = false := by
        cases h : c.stares { owner := owner, kind := .silver, promoted := false } f2 with
        | false => rfl
        | true =>
          have hst := (c.staring_move_direct_check hm2 hf2 h).2
          simp only [Bool.false_eq_true, ↓reduceIte] at hst
          rw [hns] at hst; cases hst
      obtain ⟨hmov_f2, _⟩ := c.nonStaring_move_endpoints_movable hm2 hf2 hns_f2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbet_f2, hbet_s2, _, _⟩ :=
        c.disc_move_two_distinct_sliders hm2 hf2 hns_f2
      have hdiff2 := c.disc_move_diff_rays hm2 hf2 hns_f2
      dsimp only at hdiff2 hturn2
      have hturn2' : (c.pos j2).turn = owner := hturn2
      rw [hturn2'] at hdiff2
      have hcoords2 := silver_nonStaring_move_coords (owner := owner)
        (by obtain ⟨mp2, hfg2, _, _, _, ha2⟩ := c.move_legal_info hm2
            rw [hf2] at hfg2; have := Option.some.inj hfg2; subst this; exact pieceAttacks_to_empty ha2)
        (betweenOpen_same_dir hbet_f2).1 (betweenOpen_same_dir hbet_s2).1 hdiff2
        (c.disc_not_attacks_empty hf2 hmov_f2)
        (c.disc_not_attacks_empty hj2_after hmov)
      have hf2_eq : f2 = t1 := by
        rcases hcoords2 with ⟨_, _, h1, h2⟩ | ⟨h1, h2, _, _⟩
        · cases owner <;> simp at hfy h2 <;> omega
        · apply square_ext <;> omega
      rw [hf2_eq] at hm2 hf2 hns_f2
      exact ⟨s, t1, i1, j2, hfx, hfy, htx, hty, hm1, hs1, hns, hm2, hf2, hns_f2⟩
    · have hns_t1 : c.stares { owner := owner, kind := .silver, promoted := false } t1 = false := by
        simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov_t1; exact hmov_t1.1
      obtain ⟨m2, _, hall2, t2, hm2, hturn2⟩ := c.movable_nonStaring_first_exit hgt1_next hmov_t1
      let j1 := c.stepFwd (c.nextIdx i1) m2
      have hj1_t1 : Board.get (c.pos j1).board t1 = some { owner := owner, kind := .silver, promoted := false } := hall2 m2 (Nat.le_refl m2)
      have hmov_t2 := (c.nonStaring_move_endpoints_movable hm2 hj1_t1 hns_t1).2
      have hgt2_next : Board.get (c.pos (c.nextIdx j1)).board t2 = some { owner := owner, kind := .silver, promoted := false } := by
        rw [c.step_eq j1, hm2]; simp only [applyRawMove, hj1_t1]
        exact board_get_set_eq (boardWF_set (c.valid j1).wf t1 none) t2 _
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbet_t1', hbet_t2, _, _⟩ :=
        c.disc_move_two_distinct_sliders hm2 hj1_t1 hns_t1
      have hdiff2 := c.disc_move_diff_rays hm2 hj1_t1 hns_t1
      dsimp only [j1] at hdiff2; dsimp only at hturn2
      rw [hturn2] at hdiff2
      have hcoords2 := silver_nonStaring_move_coords (owner := owner)
        (by obtain ⟨mp2, hfg2, _, _, _, ha2⟩ := c.move_legal_info hm2
            rw [hj1_t1] at hfg2; have := Option.some.inj hfg2; subst this; exact pieceAttacks_to_empty ha2)
        (betweenOpen_same_dir hbet_t1').1 (betweenOpen_same_dir hbet_t2).1 hdiff2
        (c.disc_not_attacks_empty hj1_t1 hmov_t1)
        (c.disc_not_attacks_empty hgt2_next hmov_t2)
      have ht2_eq : t2 = s := by
        rcases hcoords2 with ⟨_, _, h1, h2⟩ | ⟨h1, h2, _, _⟩
        · apply square_ext <;> omega
        · cases owner <;> simp at hty h2 <;> omega
      rw [ht2_eq] at hm2
      exact ⟨t1, s, j1, i1, htx, hty, hfx, hfy, hm2, hj1_t1, hns_t1, hm1, hs1, hns⟩
  obtain ⟨A1, A2, j1, j2, hA1x, hA1y, hA2x, hA2y, hmj1, hgj1, hns1, hmj2, hgj2, hns2⟩ := hex_pair
  have hres1 := c.silver_resolve_no_enemy_rook hmj1 hgj1 hns1 ⟨rfl, rfl⟩
  have hres2 := c.silver_resolve_no_enemy_rook hmj2 hgj2 hns2 ⟨rfl, rfl⟩
  let lx := sgn * ((L.file.val : Int) - K.file.val)
  let ly := sgn * ((L.rank.val : Int) - K.rank.val)
  let sx := sgn * ((A1.file.val : Int) - K.file.val)
  have hlx_mem : lx ∈ range17 := mem_range17 (by dsimp [lx, sgn]; cases owner <;> simp <;> omega)
                                             (by dsimp [lx, sgn]; cases owner <;> simp <;> omega)
  have hly_mem : ly ∈ range17 := mem_range17 (by dsimp [ly, sgn]; cases owner <;> simp <;> omega)
                                             (by dsimp [ly, sgn]; cases owner <;> simp <;> omega)
  have hsx_mem : sx ∈ ([-1, 1] : List Int) := by
    have : sx = -1 ∨ sx = 1 := by dsimp [sx, sgn]; cases owner <;> simp <;> omega
    rcases this with h | h <;> simp [h]
  have hA1y' : sgn * ((A1.rank.val : Int) - K.rank.val) = 0 := by dsimp [sgn]; rw [hA1y]; simp
  have hA2x' : sgn * ((A2.file.val : Int) - K.file.val) = 0 := by dsimp [sgn]; rw [hA2x]; simp
  have hA2y' : sgn * ((A2.rank.val : Int) - K.rank.val) = -1 := by
    dsimp [sgn]; cases hmo : owner <;> simp [hmo] at hA2y ⊢ <;> omega
  have hdist : ¬ (max lx.natAbs ly.natAbs < 2) := by
    have hd := c.kings_dist_ge_two owner
    dsimp [lx, ly, sgn, L, K]; cases hmo : owner <;> simp [hmo] at hd ⊢ <;> omega
  have hcr1 : relCross lx ly sx 0 ≠ 0 := by
    have hne := c.disc_not_on_king_line hgj1 (c.nonStaring_move_endpoints_movable hmj1 hgj1 hns1).1
    have hca := c.cross_A_ne_zero (A := owner) hne
    dsimp [relCross, lx, ly, sx, sgn, L, K] at hA1y hca ⊢
    rw [hA1y] at hca
    cases owner
    · simp only [beq_self_eq_true, ↓reduceIte, Int.one_mul] at hca ⊢; exact hca
    · have hgf : (Player.gote == Player.sente) = false := rfl
      simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hca ⊢
      have heq : ∀ x y z : Int, ((-1 : Int) * x) * 0 - ((-1 : Int) * y) * ((-1 : Int) * z) = x * 0 - y * z := fun x y z => by
        have hy : (-1 : Int) * y = -y := by omega
        have hz : (-1 : Int) * z = -z := by omega
        rw [Int.mul_zero, Int.mul_zero, hy, hz, Int.neg_mul_neg]
      rw [heq]; exact hca
  have hcr2 : relCross lx ly 0 (-1) ≠ 0 := by
    have hne := c.disc_not_on_king_line hgj2 (c.nonStaring_move_endpoints_movable hmj2 hgj2 hns2).1
    have hca := c.cross_A_ne_zero (A := owner) hne
    dsimp [relCross, lx, ly, sgn, L, K] at hA2x hA2y hca ⊢
    rw [hA2x] at hca
    cases hmo : owner <;> simp [hmo] at hA2y hca ⊢ <;> (rw [hA2y] at hca; omega)
  have hall := silverCheckAll_eq_true
  unfold silverCheckAll at hall
  simp only [List.all_eq_true] at hall
  have hbad := hall lx hlx_mem ly hly_mem
  simp only [hdist, ↓reduceIte, List.all_eq_true] at hbad
  have hbad' := hbad sx hsx_mem
  have hcr_b : (relCross lx ly sx 0 == 0 || relCross lx ly 0 (-1) == 0) = false := by
    simp [hcr1, hcr2]
  rw [hcr_b] at hbad'; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff] at hbad'
  dsimp only at hres1 hres2
  change silverCanResolveNoEnemyRook lx ly (sgn * ((A2.file.val : Int) - K.file.val)) (sgn * ((A2.rank.val : Int) - K.rank.val)) sx (sgn * ((A1.rank.val : Int) - K.rank.val)) = true at hres1
  change silverCanResolveNoEnemyRook lx ly sx (sgn * ((A1.rank.val : Int) - K.rank.val)) (sgn * ((A2.file.val : Int) - K.file.val)) (sgn * ((A2.rank.val : Int) - K.rank.val)) = true at hres2
  rw [hA1y', hA2x', hA2y'] at hres1 hres2
  rcases hbad' with h | h
  · rw [h] at hres2; cases hres2
  · rw [h] at hres1; cases hres1

/-! ## Step C：飛・龍の排除（補題 5.2） -/

/-- 各プレイヤーの動く非睨み駒の盤上個数は閉路全体で一定である -/
theorem movableNonStaring_count_const (pl : Player) (i j : Fin c.len) :
    (c.pos i).board.countP (fun x => x.2.owner == pl && c.isMovableNonStaring x.2 x.1) =
    (c.pos j).board.countP (fun x => x.2.owner == pl && c.isMovableNonStaring x.2 x.1) := by
  let pred : Square × Piece → Bool := fun x => x.2.owner == pl && c.isMovableNonStaring x.2 x.1
  have hstep : ∀ r : Fin c.len, (c.pos (c.nextIdx r)).board.countP pred = (c.pos r).board.countP pred := by
    intro r
    rw [c.step_eq r]
    cases hm : c.mv r with
    | drop dk t =>
      have hst := (c.drop_direct_check hm).2
      have hleg := c.legal r; rw [hm] at hleg
      have ht_none : Board.get (c.pos r).board t = none := by
        simp only [isBasicLegal] at hleg
        cases ht : Board.get (c.pos r).board t with
        | none => rfl
        | some _ =>
          by_cases h1 : dk == .king
          · simp [h1] at hleg
          · by_cases h2 : ((c.pos r).handOf (c.pos r).turn).count dk == 0
            · simp [h1, h2] at hleg
            · simp [h1, h2, ht] at hleg
      simp only [applyRawMove]
      have hc := countP_set (c.valid r).wf t
        (some { owner := (c.pos r).turn, kind := dk, promoted := false }) pred
      rw [ht_none] at hc; dsimp only [pred] at hc
      have h0 : c.isMovableNonStaring { owner := (c.pos r).turn, kind := dk, promoted := false } t = false := by
        simp [isMovableNonStaring, hst]
      simp only [h0, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
      exact hc
    | move f t pr =>
      obtain ⟨mp, hf, _, hne, _, _⟩ := c.move_legal_info hm
      simp only [applyRawMove, hf]
      have hc1 := countP_set (c.valid r).wf f none pred
      have hc2 := countP_set (boardWF_set (c.valid r).wf f none) t
        (some { mp with promoted := if pr then true else mp.promoted }) pred
      rw [hf] at hc1
      rw [board_get_set_ne (c.valid r).wf (Ne.symm hne) none] at hc2
      dsimp only [pred] at hc1 hc2 ⊢
      cases hst : c.stares mp f with
      | true =>
        have hst' := (c.staring_move_direct_check hm hf hst).2
        have h1 : c.isMovableNonStaring mp f = false := by simp [isMovableNonStaring, hst]
        have h2 : c.isMovableNonStaring { mp with promoted := if pr then true else mp.promoted } t = false := by
          simp only [isMovableNonStaring, hst', Bool.not_true, Bool.false_and]
        simp only [h1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1
        simp only [h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2
        cases ht : Board.get (c.pos r).board t with
        | none => rw [ht] at hc2; dsimp only at hc2; simp only [Nat.add_zero] at hc2; omega
        | some cap =>
          have hsc : c.isMovableNonStaring cap t = false := by
            simp [isMovableNonStaring, c.nonStaring_never_captured hm ht]
          rw [ht] at hc2; dsimp only at hc2
          simp only [hsc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2; omega
      | false =>
        have hpr := c.nonStaring_never_promotes hm hf hst
        subst hpr
        have hmp_id : ({ mp with promoted := if false then true else mp.promoted } : Piece) = mp := by cases mp; rfl
        simp only [hmp_id] at hc2 ⊢
        obtain ⟨hmov_f, hmov_t⟩ := c.nonStaring_move_endpoints_movable hm hf hst
        simp only [hmov_f, Bool.and_true, Nat.add_zero] at hc1
        simp only [hmov_t, Bool.and_true] at hc2
        cases ht : Board.get (c.pos r).board t with
        | none =>
          rw [ht] at hc2; dsimp only at hc1 hc2
          simp only [Nat.add_zero] at hc2
          cases hmp : mp.owner == pl <;> simp only [hmp, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hc1 hc2 <;> omega
        | some cap =>
          have hsc : c.isMovableNonStaring cap t = false := by
            simp [isMovableNonStaring, c.nonStaring_never_captured hm ht]
          rw [ht] at hc2; dsimp only at hc1 hc2
          simp only [hsc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc2
          cases hmp : mp.owner == pl <;> simp only [hmp, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hc1 hc2 <;> omega
  have hfwd : ∀ d, (c.pos (c.stepFwd i d)).board.countP pred = (c.pos i).board.countP pred := by
    intro d; induction d with
    | zero => rw [c.stepFwd_zero]
    | succ d ih => rw [c.stepFwd_succ, hstep, ih]
  obtain ⟨d, _, hdj⟩ := c.exists_stepFwd i j
  have h := hfwd d; rw [hdj] at h; exact h.symm

/-- 命題 4.1 の系：任意の時点 `i` で先後双方とも少なくとも1枚の動く非睨み駒を盤上に持つ -/
theorem exists_movable_nonStaring_at (i : Fin c.len) (pl : Player) :
    ∃ s p, Board.get (c.pos i).board s = some p ∧ p.owner = pl ∧ c.isMovableNonStaring p s = true := by
  obtain ⟨j, f, t, pr, mp, hturn, hm, hf, hns⟩ := c.both_sides_have_discovered_check pl
  have hown : mp.owner = pl := by
    obtain ⟨mp0, hf0, hown0, _, _, _⟩ := c.move_legal_info hm
    rw [hf] at hf0; have := Option.some.inj hf0; subst this; rw [hturn] at hown0; exact hown0
  have hmov := (c.nonStaring_move_endpoints_movable hm hf hns).1
  have hge1 : (c.pos j).board.countP (fun x => x.2.owner == pl && c.isMovableNonStaring x.2 x.1) ≥ 1 :=
    countP_ge_of_mem (board_get_mem hf) (by simp [hown, hmov])
  have hceq := c.movableNonStaring_count_const pl j i
  rw [hceq] at hge1
  have hpos : 0 < (c.pos i).board.countP (fun x => x.2.owner == pl && c.isMovableNonStaring x.2 x.1) := by omega
  rw [List.countP_pos_iff] at hpos
  obtain ⟨⟨s, p⟩, hmem, hpred⟩ := hpos
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  exact ⟨s, p, (board_get_eq_some_iff (c.valid i).wf).mpr hmem, hpred.1, hpred.2⟩

/-- 動く非睨み飛・龍は必ず相手玉から斜め半直線上にある -/
theorem disc_rook_on_diag {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) (hr : p.kind = .rook) :
    s.file.val ≠ (c.kingOf p.owner.opponent).file.val ∧
    s.rank.val ≠ (c.kingOf p.owner.opponent).rank.val := by
  have hno := c.disc_not_attacks_empty hs hmov
  obtain ⟨qSq, _, _, _, _, hqbet, _⟩ := c.disc_has_staring_slider_behind hs hmov
  have hne := square_ne_iff.mp (betweenOpen_ne_right hqbet)
  rcases p with ⟨owner, kind, prom⟩
  dsimp only at hr hqbet hne ⊢; subst hr
  have hpc : pathClear [] s (c.kingOf owner.opponent) = true :=
    pathClear_nil (by rcases (betweenOpen_same_dir hqbet).1.1 with h | h | h
                      · left; omega
                      · right; left; omega
                      · right; right; omega)
  unfold pieceAttacks at hno; dsimp only at hno
  cases prom
  · change (((((c.kingOf owner.opponent).file.val : Int) - s.file.val == 0 &&
              ((c.kingOf owner.opponent).rank.val : Int) - s.rank.val != 0) ||
             (((c.kingOf owner.opponent).rank.val : Int) - s.rank.val == 0 &&
              ((c.kingOf owner.opponent).file.val : Int) - s.file.val != 0)) &&
            pathClear [] s (c.kingOf owner.opponent)) = false at hno
    rw [hpc] at hno
    simp only [Bool.and_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hno
    rcases hne with hne | hne <;> rcases hno with ⟨h1 | h1, h2 | h2⟩ <;> (constructor <;> omega)
  · change ((((((c.kingOf owner.opponent).file.val : Int) - s.file.val == 0 &&
               ((c.kingOf owner.opponent).rank.val : Int) - s.rank.val != 0) ||
              (((c.kingOf owner.opponent).rank.val : Int) - s.rank.val == 0 &&
               ((c.kingOf owner.opponent).file.val : Int) - s.file.val != 0)) &&
             pathClear [] s (c.kingOf owner.opponent)) ||
            max (((c.kingOf owner.opponent).file.val : Int) - s.file.val).natAbs
                (((c.kingOf owner.opponent).rank.val : Int) - s.rank.val).natAbs == 1) = false at hno
    rw [hpc] at hno
    simp only [Bool.and_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hno
    rcases hne with hne | hne <;> rcases hno.1 with ⟨h1 | h1, h2 | h2⟩ <;> (constructor <;> omega)

/-- **補題 5.2**：動く非睨み駒は飛・龍になりえない -/
theorem disc_not_rook {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    p.kind ≠ .rook := by
  intro hr
  have hns : c.stares p s = false := by
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov; exact hmov.1
  obtain ⟨m, _, hall, t, hm, _⟩ := c.movable_nonStaring_first_exit hs hmov
  let j := c.stepFwd i m
  have hjs : Board.get (c.pos j).board s = some p := hall m (Nat.le_refl m)
  have hmov_t := (c.nonStaring_move_endpoints_movable hm hjs hns).2
  have hgt_next : Board.get (c.pos (c.nextIdx j)).board t = some p := by
    rw [c.step_eq j, hm]; simp only [applyRawMove, hjs]
    exact board_get_set_eq (boardWF_set (c.valid j).wf s none) t _
  -- 1. 時点 j で s, t の背後に2枚の相異なる味方角・馬 q1, q2 が存在する
  obtain ⟨q1Sq, q1, q2Sq, q2, hq12, hq1g, hq2g, hq1o, hq2o, _, _, hq1bet, hq2bet, hq1imm, hq2imm⟩ :=
    c.disc_move_two_distinct_sliders hm hjs hns
  have hd1 := c.disc_rook_on_diag hjs hmov hr
  have hd2 := c.disc_rook_on_diag hgt_next hmov_t hr
  have hq1_bish : q1.kind = .bishop := by
    apply (slider_kind_of_betweenOpen hq1imm hq1bet).1
    have hdir := betweenOpen_same_dir hq1bet
    constructor <;> intro heq
    · have : signInt ((q1Sq.file.val : Int) - (c.kingOf p.owner.opponent).file.val) = 0 :=
        (signInt_eq_zero_iff _).mpr (by omega)
      have := (signInt_eq_zero_iff _).mp (hdir.2.1.trans this); exact hd1.1 (by omega)
    · have : signInt ((q1Sq.rank.val : Int) - (c.kingOf p.owner.opponent).rank.val) = 0 :=
        (signInt_eq_zero_iff _).mpr (by omega)
      have := (signInt_eq_zero_iff _).mp (hdir.2.2.trans this); exact hd1.2 (by omega)
  have hq2_bish : q2.kind = .bishop := by
    apply (slider_kind_of_betweenOpen hq2imm hq2bet).1
    have hdir := betweenOpen_same_dir hq2bet
    constructor <;> intro heq
    · have : signInt ((q2Sq.file.val : Int) - (c.kingOf p.owner.opponent).file.val) = 0 :=
        (signInt_eq_zero_iff _).mpr (by omega)
      have := (signInt_eq_zero_iff _).mp (hdir.2.1.trans this); exact hd2.1 (by omega)
    · have : signInt ((q2Sq.rank.val : Int) - (c.kingOf p.owner.opponent).rank.val) = 0 :=
        (signInt_eq_zero_iff _).mpr (by omega)
      have := (signInt_eq_zero_iff _).mp (hdir.2.2.trans this); exact hd2.2 (by omega)
  -- 2. 同じ時点 j で相手側も動く非睨み駒 pB を持つ（命題 4.1）
  obtain ⟨sB, pB, hsBg, hpBo, hpBmov⟩ := c.exists_movable_nonStaring_at j p.owner.opponent
  -- pB は銀でない → 飛・龍か角・馬。角・馬なら q1, q2 と合わせて3枚で矛盾、よって pB は飛・龍！
  have hpB_rook : pB.kind = .rook := by
    rcases c.disc_piece_kind_cases hsBg hpBmov with hsilv | hrB | hbB
    · exact (c.disc_not_silver hsBg hpBmov hsilv).elim
    · exact hrB
    · exfalso
      have hs1 : sB ≠ q1Sq := by
        intro heq; rw [heq, hq1g] at hsBg; have := Option.some.inj hsBg
        rw [← this, hq1o] at hpBo; exact Player.opponent_ne _ hpBo.symm
      have hs2 : sB ≠ q2Sq := by
        intro heq; rw [heq, hq2g] at hsBg; have := Option.some.inj hsBg
        rw [← this, hq2o] at hpBo; exact Player.opponent_ne _ hpBo.symm
      have hge3 := board_countP_ge_three (p := fun x => x.2.kind == .bishop) (c.valid j).wf hq12 hs1.symm hs2.symm hq1g hq2g hsBg
        (by simp [hq1_bish]) (by simp [hq2_bish]) (by simp [hbB])
      have hle2 := board_bishops_le_two (c.valid j)
      omega
  -- 3. 飛・龍 pB の背後（同じ時点 j）にも相手側の角・馬 q3 が存在し、計3枚の角・馬で矛盾！
  obtain ⟨q3Sq, q3, hq3g, hq3o, _, hq3bet, hq3imm⟩ := c.disc_has_staring_slider_behind hsBg hpBmov
  have hdB := c.disc_rook_on_diag hsBg hpBmov hpB_rook
  have hq3_bish : q3.kind = .bishop := by
    apply (slider_kind_of_betweenOpen hq3imm hq3bet).1
    have hdir := betweenOpen_same_dir hq3bet
    constructor <;> intro heq
    · have : signInt ((q3Sq.file.val : Int) - (c.kingOf pB.owner.opponent).file.val) = 0 :=
        (signInt_eq_zero_iff _).mpr (by omega)
      have := (signInt_eq_zero_iff _).mp (hdir.2.1.trans this); exact hdB.1 (by omega)
    · have : signInt ((q3Sq.rank.val : Int) - (c.kingOf pB.owner.opponent).rank.val) = 0 :=
        (signInt_eq_zero_iff _).mpr (by omega)
      have := (signInt_eq_zero_iff _).mp (hdir.2.2.trans this); exact hdB.2 (by omega)
  have hq31 : q3Sq ≠ q1Sq := by
    intro heq; rw [heq, hq1g] at hq3g; have := Option.some.inj hq3g
    rw [← this, hq1o, hpBo] at hq3o; exact Player.opponent_ne _ hq3o.symm
  have hq32 : q3Sq ≠ q2Sq := by
    intro heq; rw [heq, hq2g] at hq3g; have := Option.some.inj hq3g
    rw [← this, hq2o, hpBo] at hq3o; exact Player.opponent_ne _ hq3o.symm
  have hge3 := board_countP_ge_three (p := fun x => x.2.kind == .bishop) (c.valid j).wf hq12 hq31.symm hq32.symm hq1g hq2g hq3g
    (by simp [hq1_bish]) (by simp [hq2_bish]) (by simp [hq3_bish])
  have hle2 := board_bishops_le_two (c.valid j)
  omega

/-! ## Step D：最終ケース（双方の動く非睨み駒は角・馬1枚ずつ）の完全排除 -/

/-- すべての動く非睨み駒は角・馬に限られる -/
theorem disc_must_be_bishop {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    p.kind = .bishop := by
  rcases c.disc_piece_kind_cases hs hmov with hsilv | hrook | hbish
  · exact (c.disc_not_silver hs hmov hsilv).elim
  · exact (c.disc_not_rook hs hmov hrook).elim
  · exact hbish

/-- 動く非睨み角・馬は必ず相手玉の縦横（直交）半直線上にある -/
theorem disc_bishop_on_orth {i : Fin c.len} {s : Square} {p : Piece}
    (hs : Board.get (c.pos i).board s = some p)
    (hmov : c.isMovableNonStaring p s = true) :
    let K := c.kingOf p.owner.opponent
    (s.file.val = K.file.val ∨ s.rank.val = K.rank.val) ∧ s ≠ K := by
  have hb := c.disc_must_be_bishop hs hmov
  have hno := c.disc_not_attacks_empty hs hmov
  obtain ⟨qSq, _, _, _, _, hqbet, _⟩ := c.disc_has_staring_slider_behind hs hmov
  have hray := (betweenOpen_same_dir hqbet).1
  rcases p with ⟨owner, kind, prom⟩
  dsimp only at hb hray ⊢; subst hb
  unfold pieceAttacks at hno
  refine ⟨?_, (betweenOpen_ne_right hqbet)⟩
  rcases hray.1 with hf | hr | hdiag
  · left; omega
  · right; omega
  · exfalso; have hne := square_ne_iff.mp (betweenOpen_ne_right hqbet)
    dsimp only at hne hdiag
    have hpc : pathClear [] s (c.kingOf owner.opponent) = true :=
      pathClear_nil (by rcases hray.1 with h | h | h
                        · left; omega
                        · right; left; omega
                        · right; right; omega)
    cases prom
    · change (((((c.kingOf owner.opponent).file.val : Int) - s.file.val).natAbs ==
               (((c.kingOf owner.opponent).rank.val : Int) - s.rank.val).natAbs &&
               ((c.kingOf owner.opponent).file.val : Int) - s.file.val != 0) &&
              pathClear [] s (c.kingOf owner.opponent)) = false at hno
      rw [hpc] at hno
      simp only [Bool.and_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hno
      rcases hne with hne | hne <;> rcases hno with h1 | h1 <;> omega
    · change ((((((c.kingOf owner.opponent).file.val : Int) - s.file.val).natAbs ==
                (((c.kingOf owner.opponent).rank.val : Int) - s.rank.val).natAbs &&
                ((c.kingOf owner.opponent).file.val : Int) - s.file.val != 0) &&
               pathClear [] s (c.kingOf owner.opponent)) ||
              max (((c.kingOf owner.opponent).file.val : Int) - s.file.val).natAbs
                  (((c.kingOf owner.opponent).rank.val : Int) - s.rank.val).natAbs == 1) = false at hno
      rw [hpc] at hno
      simp only [Bool.and_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hno
      rcases hne with hne | hne <;> rcases hno.1 with h1 | h1 <;> omega

/-- 任意の時点で各プレイヤーの動く非睨み駒は**ただ1マス**に一意であり、睨み角・馬は盤上に 0 枚 -/
theorem unique_movable_bishop_and_no_staring_bishop (i : Fin c.len) :
    (∀ pl : Player, ∃ s p,
      Board.get (c.pos i).board s = some p ∧ p.owner = pl ∧ p.kind = .bishop ∧
      c.isMovableNonStaring p s = true ∧
      (∀ s' p', Board.get (c.pos i).board s' = some p' → p'.owner = pl →
        c.isMovableNonStaring p' s' = true → s' = s)) ∧
    (∀ s p, Board.get (c.pos i).board s = some p → p.kind = .bishop →
      c.isMovableNonStaring p s = true) := by
  obtain ⟨sS, pS, hsSg, hpSo, hpSmov⟩ := c.exists_movable_nonStaring_at i .sente
  obtain ⟨sG, pG, hsGg, hpGo, hpGmov⟩ := c.exists_movable_nonStaring_at i .gote
  have hpSb := c.disc_must_be_bishop hsSg hpSmov
  have hpGb := c.disc_must_be_bishop hsGg hpGmov
  have hSG : sS ≠ sG := by
    intro heq; rw [heq, hsGg] at hsSg; have := Option.some.inj hsSg
    rw [← this, hpGo] at hpSo; cases hpSo
  -- 盤上の角・馬は sS と sG の 2 枚だけ（3枚目は board_bishops_le_two に矛盾）
  have hall_eq : ∀ s p, Board.get (c.pos i).board s = some p → p.kind = .bishop → s = sS ∨ s = sG := by
    intro s p hsg hpb
    by_cases h1 : s = sS
    · exact Or.inl h1
    · by_cases h2 : s = sG
      · exact Or.inr h2
      · exfalso
        have hge3 := board_countP_ge_three (p := fun x => x.2.kind == .bishop) (c.valid i).wf hSG (Ne.symm h1) (Ne.symm h2) hsSg hsGg hsg
          (by simp [hpSb]) (by simp [hpGb]) (by simp [hpb])
        have hle2 := board_bishops_le_two (c.valid i)
        omega
  constructor
  · intro pl
    cases pl
    · refine ⟨sS, pS, hsSg, hpSo, hpSb, hpSmov, fun s' p' hg' ho' hmov' => ?_⟩
      rcases hall_eq s' p' hg' (c.disc_must_be_bishop hg' hmov') with h | h
      · exact h
      · rw [h, hsGg] at hg'; have := Option.some.inj hg'; rw [← this, hpGo] at ho'; cases ho'
    · refine ⟨sG, pG, hsGg, hpGo, hpGb, hpGmov, fun s' p' hg' ho' hmov' => ?_⟩
      rcases hall_eq s' p' hg' (c.disc_must_be_bishop hg' hmov') with h | h
      · rw [h, hsSg] at hg'; have := Option.some.inj hg'; rw [← this, hpSo] at ho'; cases ho'
      · exact h
  · intro s p hsg hpb
    rcases hall_eq s p hsg hpb with rfl | rfl
    · rw [hsSg] at hsg; have := Option.some.inj hsg; subst this; exact hpSmov
    · rw [hsGg] at hsg; have := Option.some.inj hsg; subst this; exact hpGmov

/-- 各時点におけるプレイヤー `pl` の一意な動く非睨み角・馬の位置 -/
noncomputable def bishSq (i : Fin c.len) (pl : Player) : Square :=
  Classical.choose ((c.unique_movable_bishop_and_no_staring_bishop i).1 pl)

theorem bishSq_spec (i : Fin c.len) (pl : Player) :
    ∃ p, Board.get (c.pos i).board (c.bishSq i pl) = some p ∧
      p.owner = pl ∧ p.kind = .bishop ∧ c.isMovableNonStaring p (c.bishSq i pl) = true ∧
      (∀ s' p', Board.get (c.pos i).board s' = some p' → p'.owner = pl →
        c.isMovableNonStaring p' s' = true → s' = c.bishSq i pl) :=
  Classical.choose_spec ((c.unique_movable_bishop_and_no_staring_bishop i).1 pl)

private theorem signInt_eq_of_orth_kingStep {fx fy tx ty kx ky : Int}
    (hstep_f : (tx - fx).natAbs ≤ 1) (hstep_r : (ty - fy).natAbs ≤ 1)
    (hdf : max (fx - kx).natAbs (fy - ky).natAbs ≥ 2)
    (hdt : max (tx - kx).natAbs (ty - ky).natAbs ≥ 2)
    (horth_f : fx = kx ∨ fy = ky) (horth_t : tx = kx ∨ ty = ky) :
    signInt (fx - kx) = signInt (tx - kx) ∧ signInt (fy - ky) = signInt (ty - ky) := by
  have h1 : ∀ a b k : Int, (b - a).natAbs ≤ 1 →
      ((a = k ∧ b = k) ∨ ((a - k).natAbs ≥ 2 ∧ (b - k).natAbs ≥ 2)) →
      signInt (a - k) = signInt (b - k) := by
    intro a b k hs hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
    · rfl
    · unfold signInt; split <;> split <;> (try split) <;> (try split) <;> omega
  constructor
  · exact h1 fx tx kx hstep_f (by rcases horth_f with h | h <;> rcases horth_t with h' | h' <;> omega)
  · exact h1 fy ty ky hstep_r (by rcases horth_f with h | h <;> rcases horth_t with h' | h' <;> omega)

/-- 角・馬の非睨み移動 `f → t` では、相手玉からの半径 `max(|dx|, |dy|)` が等しく、
    一方が横半直線、他方が縦半直線上にある（馬の1マス移動でも異なる直交半直線には移れない） -/
theorem bishop_move_same_radius {i : Fin c.len} {f t : Square} {mp : Piece}
    (hm : c.mv i = .move f t false)
    (hf : Board.get (c.pos i).board f = some mp)
    (hns : c.stares mp f = false) :
    let K := c.kingOf mp.owner.opponent
    let df := max (((f.file.val : Int) - K.file.val).natAbs) (((f.rank.val : Int) - K.rank.val).natAbs)
    let dt := max (((t.file.val : Int) - K.file.val).natAbs) (((t.rank.val : Int) - K.rank.val).natAbs)
    1 ≤ df ∧ df ≤ 7 ∧ df = dt ∧
    ((f.rank.val = K.rank.val ∧ t.file.val = K.file.val) ∨
     (f.file.val = K.file.val ∧ t.rank.val = K.rank.val)) := by
  intro K df dt
  obtain ⟨mp0, hf0, hown, hne, _, hatt⟩ := c.move_legal_info hm
  rw [hf] at hf0; have := Option.some.inj hf0; subst this
  obtain ⟨hmov_f, hmov_t⟩ := c.nonStaring_move_endpoints_movable hm hf hns
  have hgt_next : Board.get (c.pos (c.nextIdx i)).board t = some mp := by
    rw [c.step_eq i, hm]; simp only [applyRawMove, hf]
    exact board_get_set_eq (boardWF_set (c.valid i).wf f none) t _
  have hbf := c.disc_bishop_on_orth hf hmov_f
  have hbt := c.disc_bishop_on_orth hgt_next hmov_t
  have hmb := c.disc_must_be_bishop hf hmov_f
  have hno_f := c.disc_not_attacks_empty hf hmov_f
  have hno_t := c.disc_not_attacks_empty hgt_next hmov_t
  have hatt_e := pieceAttacks_to_empty hatt
  -- df ≤ 7: 背後に飛び駒 q1Sq が 9×9 盤面上に存在する
  obtain ⟨q1Sq, _, _, _, _, hq1bet, _⟩ := c.disc_has_staring_slider_behind hf hmov_f
  have hdf_le7 : df ≤ 7 := by
    change betweenOpen q1Sq K f at hq1bet
    rcases betweenOpen_symm hq1bet with ⟨_, m, hm1, hmlt, hff, hfr⟩
    have h1 : ((f.file.val : Int) - K.file.val).natAbs ≤ m := by
      rcases signInt_cases ((q1Sq.file.val : Int) - K.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at hff; omega)
    have h2 : ((f.rank.val : Int) - K.rank.val).natAbs ≤ m := by
      rcases signInt_cases ((q1Sq.rank.val : Int) - K.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at hfr; omega)
    have hq_le8 : max (((q1Sq.file.val : Int) - K.file.val).natAbs) (((q1Sq.rank.val : Int) - K.rank.val).natAbs) ≤ 8 := by
      omega
    dsimp only [df]; omega
  have hdf_ge1 : 1 ≤ df := by
    have := square_ne_iff.mp hbf.2; dsimp only [df, K]; omega
  -- 馬でも距離1に置けないので、f → t は斜め移動（|t.f - f.f| = |t.r - f.r|）しかない
  have hdiag_ft : ((t.file.val : Int) - f.file.val).natAbs = ((t.rank.val : Int) - f.rank.val).natAbs := by
    rcases mp with ⟨owner, kind, prom⟩
    dsimp only at hmb; subst hmb
    unfold pieceAttacks at hatt_e hno_f hno_t; dsimp only at hatt_e hno_f hno_t
    cases prom
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hatt_e
      exact hatt_e.1.1
    · -- 馬：hno_f, hno_t から dist(K, f) ≥ 2, dist(K, t) ≥ 2。1マス移動では異なる直交軸に移れない
      simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                 Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hatt_e hno_f hno_t
      rcases hatt_e with ⟨⟨h2, _⟩, _⟩ | h1
      · exact h2
      · exfalso
        -- 1マス移動かつ直交軸上かつ dist ≥ 2 ⇒ 同じ直交半直線上に留まる（disc_move_diff_rays に矛盾）
        have hdiff := c.disc_move_diff_rays hm hf hns
        dsimp only at hdiff; rw [← hown] at hdiff
        dsimp only [K] at hno_f hno_t hbf hbt ⊢
        have hne_fK' := square_ne_iff.mp hbf.2
        have hne_tK' := square_ne_iff.mp hbt.2
        have hdf_ge2 : max (((f.file.val : Int) - (c.kingOf owner.opponent).file.val).natAbs)
                           (((f.rank.val : Int) - (c.kingOf owner.opponent).rank.val).natAbs) ≥ 2 := by
          have := hno_f.2; omega
        have hdt_ge2 : max (((t.file.val : Int) - (c.kingOf owner.opponent).file.val).natAbs)
                           (((t.rank.val : Int) - (c.kingOf owner.opponent).rank.val).natAbs) ≥ 2 := by
          have := hno_t.2; omega
        have hstep_f : ((t.file.val : Int) - f.file.val).natAbs ≤ 1 :=
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_eq h1)
        have hstep_r : ((t.rank.val : Int) - f.rank.val).natAbs ≤ 1 :=
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_eq h1)
        have hbf1 : (f.file.val : Int) = (c.kingOf owner.opponent).file.val ∨
                    (f.rank.val : Int) = (c.kingOf owner.opponent).rank.val := by
          rcases hbf.1 with h | h
          · left; exact congrArg Int.ofNat h
          · right; exact congrArg Int.ofNat h
        have hbt1 : (t.file.val : Int) = (c.kingOf owner.opponent).file.val ∨
                    (t.rank.val : Int) = (c.kingOf owner.opponent).rank.val := by
          rcases hbt.1 with h | h
          · left; exact congrArg Int.ofNat h
          · right; exact congrArg Int.ofNat h
        exact hdiff (signInt_eq_of_orth_kingStep hstep_f hstep_r hdf_ge2 hdt_ge2 hbf1 hbt1)
  have hne_ft := square_ne_iff.mp hne
  have hne_fK := square_ne_iff.mp hbf.2
  have hne_tK := square_ne_iff.mp hbt.2
  dsimp only [K, df, dt] at *
  refine ⟨hdf_ge1, hdf_le7, ?_, ?_⟩
  · rcases hbf.1 with hf1 | hf1 <;> rcases hbt.1 with ht1 | ht1 <;> omega
  · rcases hbf.1 with hf1 | hf1 <;> rcases hbt.1 with ht1 | ht1 <;> omega

/-- 動く非睨み角・馬の移動では `bishSq` の半径が不変、移動しない手では `bishSq` 自体が不変 -/
theorem bishSq_step (i : Fin c.len) (pl : Player) :
    let K := c.kingOf pl.opponent
    max (((c.bishSq (c.nextIdx i) pl).file.val : Int) - K.file.val).natAbs
        (((c.bishSq (c.nextIdx i) pl).rank.val : Int) - K.rank.val).natAbs =
    max (((c.bishSq i pl).file.val : Int) - K.file.val).natAbs
        (((c.bishSq i pl).rank.val : Int) - K.rank.val).natAbs ∧
    (c.bishSq (c.nextIdx i) pl ≠ c.bishSq i pl →
      ∃ p, c.mv i = .move (c.bishSq i pl) (c.bishSq (c.nextIdx i) pl) false ∧
           Board.get (c.pos i).board (c.bishSq i pl) = some p ∧ p.owner = pl ∧
           c.stares p (c.bishSq i pl) = false) := by
  obtain ⟨p, hpg, hpo, hpb, hpmov, _⟩ := c.bishSq_spec i pl
  have hpns : c.stares p (c.bishSq i pl) = false := by
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hpmov; exact hpmov.1
  -- もし時点 i の手が bishSq i pl からの移動でなければ、bishSq i pl に p が残るので bishSq (nextIdx i) pl = bishSq i pl
  by_cases hmoved : ∃ t, c.mv i = .move (c.bishSq i pl) t false
  · obtain ⟨t, hm⟩ := hmoved
    have hgt_next : Board.get (c.pos (c.nextIdx i)).board t = some p := by
      rw [c.step_eq i, hm]; simp only [applyRawMove, hpg]
      exact board_get_set_eq (boardWF_set (c.valid i).wf (c.bishSq i pl) none) t _
    have hmov_t := (c.nonStaring_move_endpoints_movable hm hpg hpns).2
    have ht_eq : t = c.bishSq (c.nextIdx i) pl :=
      (c.bishSq_spec (c.nextIdx i) pl).choose_spec.2.2.2.2 t p hgt_next hpo hmov_t
    subst ht_eq
    have hrad := c.bishop_move_same_radius hm hpg hpns
    rw [hpo] at hrad
    exact ⟨hrad.2.2.1.symm, fun _ => ⟨p, hm, hpg, hpo, hpns⟩⟩
  · -- bishSq i pl は動かない
    have hstays : Board.get (c.pos (c.nextIdx i)).board (c.bishSq i pl) = some p := by
      rw [c.step_eq i]
      cases hm : c.mv i with
      | drop dk td =>
        have hleg := c.legal i; rw [hm] at hleg
        have ht_none : Board.get (c.pos i).board td = none := by
          simp only [isBasicLegal] at hleg
          cases ht : Board.get (c.pos i).board td with
          | none => rfl
          | some _ =>
            by_cases h1 : dk == .king
            · simp [h1] at hleg
            · by_cases h2 : ((c.pos i).handOf (c.pos i).turn).count dk == 0
              · simp [h1, h2] at hleg
              · simp [h1, h2, ht] at hleg
        have hne : c.bishSq i pl ≠ td := by intro heq; rw [heq, ht_none] at hpg; cases hpg
        simp only [applyRawMove]
        rw [board_get_set_ne (c.valid i).wf hne]; exact hpg
      | move f td pr =>
        obtain ⟨mp, hf, _, _, _, _⟩ := c.move_legal_info hm
        have hne_f : c.bishSq i pl ≠ f := by
          intro heq; subst heq
          rw [hpg] at hf; have := Option.some.inj hf; subst this
          have hpr := c.nonStaring_never_promotes hm hpg hpns
          subst hpr
          exact hmoved ⟨td, hm⟩
        have hne_t : c.bishSq i pl ≠ td := by
          intro heq; rw [← heq] at hm
          have hsc := c.nonStaring_never_captured hm hpg
          rw [hpns] at hsc; cases hsc
        simp only [applyRawMove, hf]
        rw [board_get_set_ne (boardWF_set (c.valid i).wf f none) hne_t]
        rw [board_get_set_ne (c.valid i).wf hne_f none]; exact hpg
    have heq_sq : c.bishSq i pl = c.bishSq (c.nextIdx i) pl :=
      (c.bishSq_spec (c.nextIdx i) pl).choose_spec.2.2.2.2 (c.bishSq i pl) p hstays hpo hpmov
    rw [← heq_sq]
    exact ⟨rfl, fun h => (h rfl).elim⟩

/-- 睨み角・馬 0 枚の下で、王手回避先 `t` は `canResolveNoBishop` を満たす -/
theorem resolve_satisfies_canResolveNoBishop {i : Fin c.len} {t : Square}
    (ht : t = moveDest (c.mv i)) :
    let K := c.kingOf .gote
    let L := c.kingOf .sente
    let ox := if (c.pos i).turn == .sente then (L.file.val : Int) - K.file.val else 0
    let oy := if (c.pos i).turn == .sente then (L.rank.val : Int) - K.rank.val else 0
    let px := if (c.pos i).turn == .sente then 0 else (L.file.val : Int) - K.file.val
    let py := if (c.pos i).turn == .sente then 0 else (L.rank.val : Int) - K.rank.val
    let efwd : Int := if (c.pos i).turn == .sente then 1 else -1
    canResolveNoBishop ox oy px py ((t.file.val : Int) - K.file.val) ((t.rank.val : Int) - K.rank.val) efwd = true := by
  intro K L ox oy px py efwd
  have hres := c.move_dest_resolves_check i
  rw [← ht] at hres
  obtain ⟨e, heg, heo, hea, _⟩ := c.chkSq_spec i
  -- 王手駒 e は睨み駒なので角・馬になりえない！
  have he_not_bishop : e.kind ≠ .bishop := by
    intro heb
    have hmov_e := (c.unique_movable_bishop_and_no_staring_bishop i).2 (c.chkSq i) e heg heb
    have hst_e : c.stares e (c.chkSq i) = true :=
      c.stares_of_attacks (i := i) (by simpa [heo, Player.opponent_opponent] using hea)
    simp [isMovableNonStaring, hst_e] at hmov_e
  let Kown := c.kingOf (c.pos i).turn
  let Kopp := c.kingOf (c.pos i).turn.opponent
  have hox_eq : ox = (Kown.file.val : Int) - K.file.val := by
    dsimp [ox, Kown, K, L]; cases (c.pos i).turn <;> simp
  have hoy_eq : oy = (Kown.rank.val : Int) - K.rank.val := by
    dsimp [oy, Kown, K, L]; cases (c.pos i).turn <;> simp
  have hpx_eq : px = (Kopp.file.val : Int) - K.file.val := by
    dsimp [px, Kopp, K, L]; cases (c.pos i).turn <;> simp [Player.opponent]
  have hpy_eq : py = (Kopp.rank.val : Int) - K.rank.val := by
    dsimp [py, Kopp, K, L]; cases (c.pos i).turn <;> simp [Player.opponent]
  have ht_ne_Kown : t ≠ Kown := by
    rcases hres with rfl | hbet
    · intro heq; obtain ⟨kp, hgk, hok, _⟩ := c.kingOf_get i (c.pos i).turn
      rw [heq, hgk] at heg; have := Option.some.inj heg
      rw [← this, hok] at heo; exact Player.opponent_ne _ heo.symm
    · exact betweenOpen_ne_right hbet
  have ht_ne_Kopp : t ≠ Kopp := by
    intro heq
    obtain ⟨kp, hgk, hok, hkk⟩ := c.kingOf_get i (c.pos i).turn.opponent
    dsimp only [Kopp] at heq
    rw [← heq] at hgk
    -- t に敵玉がいる：move なら敵玉を取ることになるが not_inCheck_opp に矛盾、drop なら空マスでない
    cases hm : c.mv i with
    | drop dk td =>
      have hteq : td = t := by dsimp [moveDest] at ht; rw [hm] at ht; exact ht.symm
      have hleg := c.legal i; rw [hm, hteq] at hleg
      simp only [isBasicLegal] at hleg
      by_cases h1 : dk == .king
      · simp [h1] at hleg
      · by_cases h2 : ((c.pos i).handOf (c.pos i).turn).count dk == 0
        · simp [h1, h2] at hleg
        · simp [h1, h2, hgk] at hleg
    | move f td pr =>
      have hteq : td = t := by dsimp [moveDest] at ht; rw [hm] at ht; exact ht.symm
      obtain ⟨mp, hf, hown, _, _, hatt⟩ := c.move_legal_info hm
      rw [hteq, heq] at hatt
      have hchk : inCheck (c.pos i) (c.pos i).turn.opponent = true := by
        unfold inCheck; rw [c.kingSquare_const i]; unfold isAttackedBy; rw [List.any_eq_true]
        exact ⟨(f, mp), board_get_mem hf, by simp [hown, Player.opponent_opponent, hatt]⟩
      rw [c.not_inCheck_opp i] at hchk; cases hchk
  unfold canResolveNoBishop
  rw [hox_eq, hoy_eq, hpx_eq, hpy_eq]
  dsimp only
  have hdx_s : ((t.file.val : Int) - K.file.val) - ((Kown.file.val : Int) - K.file.val) =
               (t.file.val : Int) - Kown.file.val := by omega
  have hdy_s : ((t.rank.val : Int) - K.rank.val) - ((Kown.rank.val : Int) - K.rank.val) =
               (t.rank.val : Int) - Kown.rank.val := by omega
  rw [hdx_s, hdy_s]
  have hne_both : (((t.file.val : Int) - Kown.file.val == 0 && (t.rank.val : Int) - Kown.rank.val == 0) ||
      ((t.file.val : Int) - K.file.val == (Kopp.file.val : Int) - K.file.val &&
       (t.rank.val : Int) - K.rank.val == (Kopp.rank.val : Int) - K.rank.val)) = false := by
    have h1 := square_ne_iff.mp ht_ne_Kown
    have h2 := square_ne_iff.mp ht_ne_Kopp
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
  rw [hne_both]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hd1 : (max (((t.file.val : Int) - Kown.file.val).natAbs) (((t.rank.val : Int) - Kown.rank.val).natAbs) == 1) = true
  · simp [hd1]
  · simp only [hd1, Bool.false_eq_true, ↓reduceIte]
    by_cases hkn : ((((t.file.val : Int) - Kown.file.val).natAbs == 1 &&
                     (t.rank.val : Int) - Kown.rank.val == -2 * efwd) = true)
    · simp [hkn]
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte]
      have hd_ge2 : max (((t.file.val : Int) - Kown.file.val).natAbs) (((t.rank.val : Int) - Kown.rank.val).natAbs) ≥ 2 := by
        have := square_ne_iff.mp ht_ne_Kown; simp at hd1; omega
      -- Kopp は t〜Kown の間にない
      have hnbet_Kopp : relBet ((t.file.val : Int) - K.file.val) ((t.rank.val : Int) - K.rank.val)
                               ((Kown.file.val : Int) - K.file.val) ((Kown.rank.val : Int) - K.rank.val)
                               ((Kopp.file.val : Int) - K.file.val) ((Kopp.rank.val : Int) - K.rank.val) = false := by
        rw [relBet_shift]
        cases hb : relBet t.file.val t.rank.val Kown.file.val Kown.rank.val Kopp.file.val Kopp.rank.val with
        | false => rfl
        | true =>
          exfalso
          have hbt : betweenOpen t Kown Kopp := by
            unfold relBet at hb; dsimp only at hb
            split at hb
            · cases hb
            · rename_i hcond
              simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
              rw [List.any_eq_true] at hb
              obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
              have hray : (Kown.file.val : Int) - t.file.val = 0 ∨ (Kown.rank.val : Int) - t.rank.val = 0 ∨
                  ((Kown.file.val : Int) - t.file.val).natAbs = ((Kown.rank.val : Int) - t.rank.val).natAbs := by
                have := hcond.2
                by_cases h1 : (Kown.file.val : Int) - t.file.val = 0
                · exact Or.inl h1
                · by_cases h2 : (Kown.rank.val : Int) - t.rank.val = 0
                  · exact Or.inr (Or.inl h2)
                  · by_cases h3 : ((Kown.file.val : Int) - t.file.val).natAbs = ((Kown.rank.val : Int) - t.rank.val).natAbs
                    · exact Or.inr (Or.inr h3)
                    · exfalso; apply this; simp [h1, h2, h3]
              exact ⟨hray, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
          have hbet_eK : betweenOpen (c.chkSq i) Kown Kopp := by
            rcases hres with rfl | hbet_et
            · exact hbt
            · exact betweenOpen_trans_left hbet_et hbt
          have hnotK := not_unprom_knight_of_betweenOpen hea hbet_eK
          have hnone := pieceAttacks_clear_of_ge_two hea hnotK Kopp hbet_eK
          obtain ⟨kp, hgk, _, _⟩ := c.kingOf_get i (c.pos i).turn.opponent
          rw [hgk] at hnone; cases hnone
      -- 距離 ≥ 2 かつ桂馬でないかつ角・馬でない ⇒ 縦横（dx = 0 ∨ dy = 0）！
      have horth : (t.file.val : Int) - Kown.file.val = 0 ∨ (t.rank.val : Int) - Kown.rank.val = 0 := by
        rcases hres with rfl | hbet_et
        · rcases e with ⟨eo, ek, ep⟩
          dsimp only [Kown, efwd] at heo he_not_bishop hea hkn hd_ge2 ⊢
          subst heo
          unfold pieceAttacks at hea; dsimp only at hea
          cases ep <;> cases ek <;> cases htr : (c.pos i).turn <;>
            simp [htr, Player.opponent, Bool.and_eq_true, Bool.or_eq_true, Int.mul_neg, Int.mul_one] at he_not_bishop hea hkn hd_ge2 ⊢ <;> omega
        · have hdir := betweenOpen_same_dir hbet_et
          by_cases h1 : (c.chkSq i).file.val = Kown.file.val
          · left
            have : signInt (((c.chkSq i).file.val : Int) - Kown.file.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
            exact (signInt_eq_zero_iff _).mp (hdir.2.1.trans this)
          · by_cases h2 : (c.chkSq i).rank.val = Kown.rank.val
            · right
              have : signInt (((c.chkSq i).rank.val : Int) - Kown.rank.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
              exact (signInt_eq_zero_iff _).mp (hdir.2.2.trans this)
            · exfalso; exact he_not_bishop ((slider_kind_of_betweenOpen hea hbet_et).1 ⟨h1, h2⟩)
      rw [hnbet_Kopp]; simp only [Bool.not_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq]
      exact horth

set_option maxHeartbeats 600000 in
/-- **主定理（閉路版）**：双方連続王手の閉路は存在しない -/
theorem no_mutual_check_cycle (c : MutualCheckCycle) : False := by
  let K := c.kingOf .gote
  let L := c.kingOf .sente
  let lx : Int := (L.file.val : Int) - K.file.val
  let ly : Int := (L.rank.val : Int) - K.rank.val
  -- 1. 先手角・馬 P の初回の動き iP: A1 → A2、後手角・馬 Q の初回の動き iQ: B1 → B2 を取り出す
  have hex_move : ∀ pl : Player, ∃ (i : Fin c.len) (A1 A2 : Square) (p : Piece),
      c.mv i = .move A1 A2 false ∧
      Board.get (c.pos i).board A1 = some p ∧ p.owner = pl ∧
      c.stares p A1 = false ∧
      A1 = c.bishSq i pl ∧ A2 = c.bishSq (c.nextIdx i) pl ∧
      A1.rank.val = (c.kingOf pl.opponent).rank.val ∧
      A2.file.val = (c.kingOf pl.opponent).file.val ∧
      (∃ i' : Fin c.len, c.mv i' = .move A2 A1 false ∧
        Board.get (c.pos i').board A2 = some p ∧
        A2 = c.bishSq i' pl ∧ A1 = c.bishSq (c.nextIdx i') pl) ∧
      (∀ r : Fin c.len, c.bishSq r pl = A1 ∨ c.bishSq r pl = A2) := by
    intro pl
    let Kopp := c.kingOf pl.opponent
    -- 任意の時点 0 での bishSq から脱出する手 i0 を見つける
    let i0 : Fin c.len := ⟨0, by have := c.hlen; omega⟩
    obtain ⟨p0, hpg0, hpo0, _, hpmov0, _⟩ := c.bishSq_spec i0 pl
    obtain ⟨m0, _, hall0, t0, hm0, _⟩ := c.movable_nonStaring_first_exit hpg0 hpmov0
    let j0 := c.stepFwd i0 m0
    have hgj0 : Board.get (c.pos j0).board (c.bishSq i0 pl) = some p0 := hall0 m0 (Nat.le_refl m0)
    have hns0 : c.stares p0 (c.bishSq i0 pl) = false := by
      simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hpmov0; exact hpmov0.1
    have hsj0_eq : c.bishSq i0 pl = c.bishSq j0 pl :=
      (c.bishSq_spec j0 pl).choose_spec.2.2.2.2 _ p0 hgj0 hpo0 hpmov0
    have hgt0_next : Board.get (c.pos (c.nextIdx j0)).board t0 = some p0 := by
      rw [c.step_eq j0, hm0]; simp only [applyRawMove, hgj0]
      exact board_get_set_eq (boardWF_set (c.valid j0).wf _ none) t0 _
    have hmov_t0 := (c.nonStaring_move_endpoints_movable hm0 hgj0 hns0).2
    have ht0_eq : t0 = c.bishSq (c.nextIdx j0) pl :=
      (c.bishSq_spec (c.nextIdx j0) pl).choose_spec.2.2.2.2 t0 p0 hgt0_next hpo0 hmov_t0
    have hrad0 := c.bishop_move_same_radius hm0 hgj0 hns0
    rw [hpo0] at hrad0
    let d := max (((c.bishSq j0 pl).file.val : Int) - Kopp.file.val).natAbs
                 (((c.bishSq j0 pl).rank.val : Int) - Kopp.rank.val).natAbs
    have hd_ge1 : 1 ≤ d := by dsimp only [d]; rw [← hsj0_eq]; exact hrad0.1
    have hd_le7 : d ≤ 7 := by dsimp only [d]; rw [← hsj0_eq]; exact hrad0.2.1
    -- 全時点で bishSq r pl の半径は d で一定！
    have hrad_const : ∀ r : Fin c.len,
        max (((c.bishSq r pl).file.val : Int) - Kopp.file.val).natAbs
            (((c.bishSq r pl).rank.val : Int) - Kopp.rank.val).natAbs = d := by
      intro r
      have hfwd : ∀ k : Nat,
          max (((c.bishSq (c.stepFwd j0 k) pl).file.val : Int) - Kopp.file.val).natAbs
              (((c.bishSq (c.stepFwd j0 k) pl).rank.val : Int) - Kopp.rank.val).natAbs = d := by
        intro k; induction k with
        | zero => rw [c.stepFwd_zero]
        | succ k ih => rw [c.stepFwd_succ, (c.bishSq_step _ pl).1, ih]
      obtain ⟨k, _, hkr⟩ := c.exists_stepFwd j0 r
      rw [← hkr, hfwd k]
    -- 全時点で bishSq r pl は直交4点 {(±d,0),(0,±d)} のうち cross ≠ 0 かつ canResolveNoBishop の点に限られ、
    -- bishopAtMostTwoCheck により高々 2 点しかない → よって {bishSq j0 pl, t0} のみ！
    have hall_in_pair : ∀ r : Fin c.len, c.bishSq r pl = c.bishSq j0 pl ∨ c.bishSq r pl = t0 := by
      intro r
      by_cases h1 : c.bishSq r pl = c.bishSq j0 pl
      · exact Or.inl h1
      · by_cases h2 : c.bishSq r pl = t0
        · exact Or.inr h2
        · exfalso
          -- 3つの相異なる点 s1, s2, s3 がすべて半径 d の直交4点に含まれ、cross ≠ 0 & canResolveNoBishop!
          have hprop : ∀ u : Fin c.len,
              let s := c.bishSq u pl
              let dx : Int := (s.file.val : Int) - Kopp.file.val
              let dy : Int := (s.rank.val : Int) - Kopp.rank.val
              ((dx = d ∧ dy = 0) ∨ (dx = -d ∧ dy = 0) ∨ (dx = 0 ∧ dy = d) ∨ (dx = 0 ∧ dy = -d)) ∧
              relCross lx ly ((s.file.val : Int) - K.file.val) ((s.rank.val : Int) - K.rank.val) ≠ 0 ∧
              canResolveNoBishop
                (if pl == .sente then lx else 0) (if pl == .sente then ly else 0)
                (if pl == .sente then 0 else lx) (if pl == .sente then 0 else ly)
                ((s.file.val : Int) - K.file.val) ((s.rank.val : Int) - K.rank.val)
                (if pl == .sente then 1 else -1) = true := by
            intro u
            obtain ⟨pu, hpu_g, hpu_o, _, hpu_mov, _⟩ := c.bishSq_spec u pl
            have horth := c.disc_bishop_on_orth hpu_g hpu_mov
            rw [hpu_o] at horth
            have hru := hrad_const u
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [Kopp] at hru ⊢
              rcases horth.1 with hf0 | hr0 <;> omega
            · have hne := c.disc_not_on_king_line hpu_g hpu_mov
              have hca := c.cross_A_ne_zero (A := .sente) hne
              dsimp [relCross, lx, ly, L, K] at hca ⊢; exact hca
            · obtain ⟨j_in, f_in, hmin, _, hturn_in, _⟩ := c.movable_nonStaring_exists_entry hpu_g hpu_mov
              rw [hpu_o] at hturn_in
              have hres := c.resolve_satisfies_canResolveNoBishop (i := j_in) (t := c.bishSq u pl)
                (by simp [moveDest, hmin])
              simpa [hturn_in, lx, ly, L, K] using hres
          have hp1 := hprop j0
          have hp2 := hprop (c.nextIdx j0)
          have hp3 := hprop r
          rw [← ht0_eq] at hp2
          -- 3点に対応する (sx, sy) がすべて candsP/candsQ に含まれ、相異なるので countP ≥ 3 となり矛盾！
          have hchk := bishopAtMostTwoCheck_eq_true
          unfold bishopAtMostTwoCheck at hchk
          simp only [List.all_eq_true] at hchk
          have hlx_m : lx ∈ range17 := mem_range17 (by dsimp [lx]; omega) (by dsimp [lx]; omega)
          have hly_m : ly ∈ range17 := mem_range17 (by dsimp [ly]; omega) (by dsimp [ly]; omega)
          have hd_m : (d : Int) ∈ range17pos := mem_range17pos (by omega) (by omega)
          have hdist_KL : ¬ (max lx.natAbs ly.natAbs < 2) := by
            have := c.kings_dist_ge_two .sente; simp only [Player.opponent] at this; dsimp [lx, ly, L, K]; omega
          have h2le := hchk lx hlx_m ly hly_m
          simp only [hdist_KL, ↓reduceIte, List.all_eq_true] at h2le
          have hle := h2le (d : Int) hd_m
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
          -- 任意のリスト l に相異なる3要素 a, b, e がすべて pred = true で含まれるなら countP ≥ 3
          have hcount3_list : ∀ (l : List (Int × Int)) (pred : Int × Int → Bool)
              (a b e : Int × Int),
              a ≠ b → a ≠ e → b ≠ e → a ∈ l → b ∈ l → e ∈ l →
              pred a = true → pred b = true → pred e = true →
              l.countP pred ≥ 3 := by
            intro l pred a b e hab hae hbe ha hb he pa pb pe
            have hcount2 : ∀ (l' : List (Int × Int)) (u v : Int × Int),
                u ≠ v → u ∈ l' → v ∈ l' → pred u = true → pred v = true → l'.countP pred ≥ 2 := by
              intro l'
              induction l' with
              | nil => intro u v _ hu; cases hu
              | cons x xs ih =>
                intro u v huv hu hv pu pv
                rw [List.mem_cons] at hu hv
                rw [List.countP_cons]
                rcases hu with rfl | hux
                · rcases hv with rfl | hvx
                  · exact (huv rfl).elim
                  · have := countP_ge_of_mem hvx pv; simp only [pu, ↓reduceIte]; omega
                · rcases hv with rfl | hvx
                  · have := countP_ge_of_mem hux pu; simp only [pv, ↓reduceIte]; omega
                  · have := ih u v huv hux hvx pu pv; omega
            induction l with
            | nil => cases ha
            | cons x xs ih =>
              rw [List.mem_cons] at ha hb he
              rw [List.countP_cons]
              rcases ha with rfl | hax
              · rcases hb with rfl | hbx
                · exact (hab rfl).elim
                · rcases he with rfl | hex
                  · exact (hae rfl).elim
                  · have := hcount2 xs b e hbe hbx hex pb pe; simp [pa]; omega
              · rcases hb with rfl | hbx
                · rcases he with rfl | hex
                  · exact (hbe rfl).elim
                  · have := hcount2 xs a e hae hax hex pa pe; simp [pb]; omega
                · rcases he with rfl | hex
                  · have := hcount2 xs a b hab hax hbx pa pb; simp [pe]; omega
                  · have := ih hax hbx hex; omega
          have hcount4 : ∀ (x1 x2 x3 x4 : Int × Int) (pred : Int × Int → Bool)
              (a b e : Int × Int),
              a ≠ b → a ≠ e → b ≠ e →
              (a = x1 ∨ a = x2 ∨ a = x3 ∨ a = x4) →
              (b = x1 ∨ b = x2 ∨ b = x3 ∨ b = x4) →
              (e = x1 ∨ e = x2 ∨ e = x3 ∨ e = x4) →
              pred a = true → pred b = true → pred e = true →
              ([x1, x2, x3, x4].countP pred ≤ 2) → False := by
            intro x1 x2 x3 x4 pred a b e hab hae hbe ha hb he pa pb pe hle2
            have hge3 := hcount3_list [x1, x2, x3, x4] pred a b e hab hae hbe
              (by simpa using ha) (by simpa using hb) (by simpa using he) pa pb pe
            omega
          have hpair_ne : ∀ (u v : Square), u ≠ v →
              (((u.file.val : Int) - K.file.val, (u.rank.val : Int) - K.rank.val) : Int × Int) ≠
              (((v.file.val : Int) - K.file.val, (v.rank.val : Int) - K.rank.val) : Int × Int) := by
            intro u v huv heq
            apply huv; apply square_ext <;>
            (have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2; omega)
          have hj0_ne_t0 : c.bishSq j0 pl ≠ t0 := by
            rw [← hsj0_eq]; exact (c.move_legal_info hm0).choose_spec.2.2.1
          cases pl
          · -- Sente: candsP = [(d,0), (-d,0), (0,d), (0,-d)]
            dsimp only [Kopp, K, Player.opponent] at hp1 hp2 hp3
            refine hcount4 (d, 0) (-d, 0) (0, d) (0, -d)
              (fun x => relCross lx ly x.1 x.2 != 0 && canResolveNoBishop lx ly 0 0 x.1 x.2 1)
              (((c.bishSq j0 .sente).file.val : Int) - K.file.val, (c.bishSq j0 .sente).rank.val - K.rank.val)
              ((t0.file.val : Int) - K.file.val, t0.rank.val - K.rank.val)
              (((c.bishSq r .sente).file.val : Int) - K.file.val, (c.bishSq r .sente).rank.val - K.rank.val)
              (hpair_ne _ _ hj0_ne_t0) (hpair_ne _ _ (Ne.symm h1)) (hpair_ne _ _ (Ne.symm h2))
              ?_ ?_ ?_ ?_ ?_ ?_ hle.1
            · rcases hp1.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [K, a, b]
            · rcases hp2.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [K, a, b]
            · rcases hp3.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [K, a, b]
            · simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hp1.2.1, by simpa using hp1.2.2⟩
            · simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hp2.2.1, by simpa using hp2.2.2⟩
            · simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hp3.2.1, by simpa using hp3.2.2⟩
          · -- Gote: candsQ = [(lx+d,ly), (lx-d,ly), (lx,ly+d), (lx,ly-d)]
            dsimp only [Kopp, K, L, Player.opponent] at hp1 hp2 hp3
            refine hcount4 (lx + d, ly) (lx - d, ly) (lx, ly + d) (lx, ly - d)
              (fun x => relCross lx ly x.1 x.2 != 0 && canResolveNoBishop 0 0 lx ly x.1 x.2 (-1))
              (((c.bishSq j0 .gote).file.val : Int) - K.file.val, (c.bishSq j0 .gote).rank.val - K.rank.val)
              ((t0.file.val : Int) - K.file.val, t0.rank.val - K.rank.val)
              (((c.bishSq r .gote).file.val : Int) - K.file.val, (c.bishSq r .gote).rank.val - K.rank.val)
              (hpair_ne _ _ hj0_ne_t0) (hpair_ne _ _ (Ne.symm h1)) (hpair_ne _ _ (Ne.symm h2))
              ?_ ?_ ?_ ?_ ?_ ?_ hle.2
            · rcases hp1.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
                simp only [Prod.mk.injEq, K, L, lx, ly] at a b ⊢ <;> omega
            · rcases hp2.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
                simp only [Prod.mk.injEq, K, L, lx, ly] at a b ⊢ <;> omega
            · rcases hp3.1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
                simp only [Prod.mk.injEq, K, L, lx, ly] at a b ⊢ <;> omega
            · simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hp1.2.1, by simpa using hp1.2.2⟩
            · simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hp2.2.1, by simpa using hp2.2.2⟩
            · simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hp3.2.1, by simpa using hp3.2.2⟩
    -- t0 からの脱出ステップ j1 は必ず bishSq j0 pl に戻る！
    obtain ⟨m1, _, hall1, t1, hm1, _⟩ := c.movable_nonStaring_first_exit hgt0_next hmov_t0
    let j1 := c.stepFwd (c.nextIdx j0) m1
    have hgj1 : Board.get (c.pos j1).board t0 = some p0 := hall1 m1 (Nat.le_refl m1)
    have hns_t0 : c.stares p0 t0 = false := by
      simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hmov_t0; exact hmov_t0.1
    have ht0_j1 : t0 = c.bishSq j1 pl :=
      (c.bishSq_spec j1 pl).choose_spec.2.2.2.2 t0 p0 hgj1 hpo0 hmov_t0
    have hgt1_next : Board.get (c.pos (c.nextIdx j1)).board t1 = some p0 := by
      rw [c.step_eq j1, hm1]; simp only [applyRawMove, hgj1]
      exact board_get_set_eq (boardWF_set (c.valid j1).wf t0 none) t1 _
    have hmov_t1 := (c.nonStaring_move_endpoints_movable hm1 hgj1 hns_t0).2
    have ht1_sq : t1 = c.bishSq (c.nextIdx j1) pl :=
      (c.bishSq_spec (c.nextIdx j1) pl).choose_spec.2.2.2.2 t1 p0 hgt1_next hpo0 hmov_t1
    have ht1_eq : t1 = c.bishSq j0 pl := by
      rcases hall_in_pair (c.nextIdx j1) with h | h
      · exact ht1_sq.trans h
      · exfalso
        have hne_m1 := (c.move_legal_info hm1).choose_spec.2.2.1
        exact hne_m1 (ht1_sq.trans h).symm
    subst ht1_eq
    -- 横半直線側を A1、縦半直線側を A2 として返却
    rcases hrad0.2.2.2 with ⟨hr_f, hf_t⟩ | ⟨hf_f, hr_t⟩
    · exact ⟨j0, c.bishSq j0 pl, t0, p0, by rwa [← hsj0_eq], by rwa [← hsj0_eq], hpo0,
             by rwa [← hsj0_eq], rfl, ht0_eq, by rwa [← hsj0_eq], hf_t,
             ⟨j1, hm1, hgj1, ht0_j1, ht1_sq⟩, hall_in_pair⟩
    · exact ⟨j1, t0, c.bishSq j0 pl, p0, hm1, hgj1, hpo0, hns_t0,
             ht0_j1, ht1_sq, hr_t, by rwa [← hsj0_eq],
             ⟨j0, by rwa [← hsj0_eq], by rwa [← hsj0_eq], rfl, ht0_eq⟩,
             fun r => (hall_in_pair r).symm⟩
  -- 2. 先手 (A1, A2) と後手 (B1, B2) を取り出し、それぞれの移動が validPMove / validQMove + 共通 H を満たすことを示す
  obtain ⟨iP12, A1, A2, pP, hmP12, hgP12, hpPo, hnsP1, hA1_eq, hA2_eq, hA1_r, hA2_f,
          ⟨iP21, hmP21, hgP21, hA2_21, hA1_21⟩, hallP⟩ := hex_move .sente
  obtain ⟨iQ12, B1, B2, pQ, hmQ12, hgQ12, hpQo, hnsQ1, hB1_eq, hB2_eq, hB1_r, hB2_f,
          ⟨iQ21, hmQ21, hgQ21, hB2_21, hB1_21⟩, hallQ⟩ := hex_move .gote
  have hnsP2 : c.stares pP A2 = false := by
    have := (c.nonStaring_move_endpoints_movable hmP12 hgP12 hnsP1).2
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1
  have hnsQ2 : c.stares pQ B2 = false := by
    have := (c.nonStaring_move_endpoints_movable hmQ12 hgQ12 hnsQ1).2
    simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1
  -- 補助：任意の P 移動（af → at）時点で Q の位置 B は validPMove を満たし、discHCount (-1) = hA1+hA2+hB
  have hvalidP : ∀ (j : Fin c.len) (af at_ : Square),
      c.mv j = .move af at_ false →
      Board.get (c.pos j).board af = some pP →
      c.stares pP af = false →
      af = c.bishSq j .sente →
      let B := c.bishSq j .gote
      validPMove lx ly
        ((af.file.val : Int) - K.file.val) ((af.rank.val : Int) - K.rank.val)
        ((at_.file.val : Int) - K.file.val) ((at_.rank.val : Int) - K.rank.val)
        ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) = true ∧
      c.discHCount (-1) j =
        (if relCross lx ly ((af.file.val : Int) - K.file.val) ((af.rank.val : Int) - K.rank.val) > 0 then 1 else 0) +
        (if relCross lx ly ((at_.file.val : Int) - K.file.val) ((at_.rank.val : Int) - K.rank.val) > 0 then 1 else 0) +
        (if relCross lx ly ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) > 0 then 1 else 0) := by
    intro j af at_ hmj hgj hnsj haf_eq B
    obtain ⟨qB_p, hBg, hBo, _, hBmov, _⟩ := c.bishSq_spec j .gote
    have hBns : c.stares qB_p B = false := by
      simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hBmov; exact hBmov.1
    obtain ⟨mpj, h1, hown, hne_ft, _, hatt_ft⟩ := c.move_legal_info hmj
    rw [hgj] at h1; have hpeq := Option.some.inj h1; subst hpeq
    have hturn_j : (c.pos j).turn = .sente := by rw [← hown, hpPo]
    -- (a) B は [af, at_] 上にない
    have hB_ne_af : B ≠ af := by
      intro heq; dsimp only [B] at heq; rw [heq, hgj] at hBg; have := Option.some.inj hBg; rw [← this, hpPo] at hBo; cases hBo
    have hB_ne_at : B ≠ at_ := by
      intro heq; dsimp only [B] at heq hBns; rw [heq] at hBg hBns
      have hsc := c.nonStaring_never_captured hmj hBg; rw [hBns] at hsc; cases hsc
    have hnbet_ft : relBet ((af.file.val : Int) - K.file.val) ((af.rank.val : Int) - K.rank.val)
                           ((at_.file.val : Int) - K.file.val) ((at_.rank.val : Int) - K.rank.val)
                           ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) = false := by
      rw [relBet_shift]
      cases hb : relBet af.file.val af.rank.val at_.file.val at_.rank.val B.file.val B.rank.val with
      | false => rfl
      | true =>
        exfalso
        have hbt : betweenOpen af at_ B := by
          unfold relBet at hb; dsimp only at hb
          split at hb
          · cases hb
          · rename_i hcond
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
            rw [List.any_eq_true] at hb
            obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
            have hray : (at_.file.val : Int) - af.file.val = 0 ∨ (at_.rank.val : Int) - af.rank.val = 0 ∨
                ((at_.file.val : Int) - af.file.val).natAbs = ((at_.rank.val : Int) - af.rank.val).natAbs := by
              have := hcond.2
              by_cases h1 : (at_.file.val : Int) - af.file.val = 0
              · exact Or.inl h1
              · by_cases h2 : (at_.rank.val : Int) - af.rank.val = 0
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : ((at_.file.val : Int) - af.file.val).natAbs = ((at_.rank.val : Int) - af.rank.val).natAbs
                  · exact Or.inr (Or.inr h3)
                  · exfalso; apply this; simp [h1, h2, h3]
            exact ⟨hray, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
        have hnotK := not_unprom_knight_of_betweenOpen hatt_ft hbt
        have hnone := pieceAttacks_clear_of_ge_two hatt_ft hnotK B hbt
        rw [hBg] at hnone; cases hnone
    -- (b) B は betweenOpen at_ L B でない
    have hnbet_atL : relBet ((at_.file.val : Int) - K.file.val) ((at_.rank.val : Int) - K.rank.val)
                            lx ly
                            ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) = false := by
      dsimp only [lx, ly]; rw [relBet_shift]
      cases hb : relBet at_.file.val at_.rank.val L.file.val L.rank.val B.file.val B.rank.val with
      | false => rfl
      | true =>
        exfalso
        have hbt : betweenOpen at_ L B := by
          unfold relBet at hb; dsimp only at hb
          split at hb
          · cases hb
          · rename_i hcond
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
            rw [List.any_eq_true] at hb
            obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
            have hray : (L.file.val : Int) - at_.file.val = 0 ∨ (L.rank.val : Int) - at_.rank.val = 0 ∨
                ((L.file.val : Int) - at_.file.val).natAbs = ((L.rank.val : Int) - at_.rank.val).natAbs := by
              have := hcond.2
              by_cases h1 : (L.file.val : Int) - at_.file.val = 0
              · exact Or.inl h1
              · by_cases h2 : (L.rank.val : Int) - at_.rank.val = 0
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : ((L.file.val : Int) - at_.file.val).natAbs = ((L.rank.val : Int) - at_.rank.val).natAbs
                  · exact Or.inr (Or.inr h3)
                  · exfalso; apply this; simp [h1, h2, h3]
            exact ⟨hray, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
        have hres := c.move_dest_resolves_check j
        dsimp only [moveDest] at hres; rw [hmj, hturn_j] at hres
        obtain ⟨e, _, _, hea, _⟩ := c.chkSq_spec j; rw [hturn_j] at hea
        have hbet_eB : betweenOpen (c.chkSq j) L B := by
          rcases hres with rfl | hbet_e
          · exact hbt
          · exact betweenOpen_trans_left hbet_e hbt
        have hnotK := not_unprom_knight_of_betweenOpen hea hbet_eB
        have hnone := pieceAttacks_clear_of_ge_two hea hnotK B hbet_eB
        rw [hBg] at hnone; cases hnone
    -- (c) nextIdx j で q1 が af を通って K に王手し、B にはまだ qB_p がいる → betweenOpen af K B と isNextBehind はともに偽
    obtain ⟨q1Sq, q1, hq1g_next, hq1o, hq1a_next, hq1bet, _, _, _, _⟩ :=
      c.nonStaring_move_unique_checker hmj hgj hnsj
    rw [hturn_j] at hq1o hq1a_next hq1bet
    simp only [Player.opponent] at hq1a_next hq1bet
    change betweenOpen q1Sq K af at hq1bet
    have hBg_next : Board.get (c.pos (c.nextIdx j)).board B = some qB_p := by
      rw [c.step_eq j, hmj]; simp only [applyRawMove, hgj]
      rw [board_get_set_ne (boardWF_set (c.valid j).wf af none) hB_ne_at]
      rw [board_get_set_ne (c.valid j).wf hB_ne_af none]; exact hBg
    have hnotK_q1 := not_unprom_knight_of_betweenOpen hq1a_next hq1bet
    have hnbet_afK : relBet ((af.file.val : Int) - K.file.val) ((af.rank.val : Int) - K.rank.val)
                            0 0
                            ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) = false := by
      rw [relBet_shift_zero_m]
      cases hb : relBet af.file.val af.rank.val K.file.val K.rank.val B.file.val B.rank.val with
      | false => rfl
      | true =>
        exfalso
        have hbt : betweenOpen af K B := by
          unfold relBet at hb; dsimp only at hb
          split at hb
          · cases hb
          · rename_i hcond
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
            rw [List.any_eq_true] at hb
            obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
            have hray : (K.file.val : Int) - af.file.val = 0 ∨ (K.rank.val : Int) - af.rank.val = 0 ∨
                ((K.file.val : Int) - af.file.val).natAbs = ((K.rank.val : Int) - af.rank.val).natAbs := by
              have := hcond.2
              by_cases h1 : (K.file.val : Int) - af.file.val = 0
              · exact Or.inl h1
              · by_cases h2 : (K.rank.val : Int) - af.rank.val = 0
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : ((K.file.val : Int) - af.file.val).natAbs = ((K.rank.val : Int) - af.rank.val).natAbs
                  · exact Or.inr (Or.inr h3)
                  · exfalso; apply this; simp [h1, h2, h3]
            exact ⟨hray, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
        have hnone := pieceAttacks_clear_of_ge_two hq1a_next hnotK_q1 B (betweenOpen_trans_left hq1bet hbt)
        rw [hBg_next] at hnone; cases hnone
    have hnot_next_beh : isNextBehind 0 0 ((af.file.val : Int) - K.file.val) ((af.rank.val : Int) - K.rank.val)
                                          ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) = false := by
      cases hnb : isNextBehind 0 0 ((af.file.val : Int) - K.file.val) ((af.rank.val : Int) - K.rank.val)
                                   ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) with
      | false => rfl
      | true =>
        exfalso
        unfold isNextBehind at hnb
        simp only [Int.sub_zero, Bool.and_eq_true, beq_iff_eq] at hnb
        rcases betweenOpen_symm hq1bet with ⟨hray_q, m, hm1, hmlt, hff, hfr⟩
        have hdir_q := (betweenOpen_same_dir hq1bet).2
        have hB_eq : (B.file.val : Int) = K.file.val + (m + 1 : Nat) * signInt ((q1Sq.file.val : Int) - K.file.val) ∧
                     (B.rank.val : Int) = K.rank.val + (m + 1 : Nat) * signInt ((q1Sq.rank.val : Int) - K.rank.val) := by
          simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, ← hdir_q.1, ← hdir_q.2]
          rw [← hdir_q.1] at hff; rw [← hdir_q.2] at hfr
          exact ⟨by omega, by omega⟩
        by_cases hm1eq : m + 1 = max (((q1Sq.file.val : Int) - K.file.val).natAbs) (((q1Sq.rank.val : Int) - K.rank.val).natAbs)
        · -- B = q1Sq だが所有者が逆で矛盾
          obtain ⟨hqf_S, hqr_S⟩ := ray_diff_eq_steps_mul_sign hray_q
          have hBq : B = q1Sq := by
            apply square_ext
            · have : (q1Sq.file.val : Int) = K.file.val + (m + 1 : Nat) * signInt ((q1Sq.file.val : Int) - K.file.val) := by
                rw [hm1eq]; omega
              omega
            · have : (q1Sq.rank.val : Int) = K.rank.val + (m + 1 : Nat) * signInt ((q1Sq.rank.val : Int) - K.rank.val) := by
                rw [hm1eq]; omega
              omega
          rw [hBq, hq1g_next] at hBg_next; have := Option.some.inj hBg_next
          rw [← this, hq1o] at hBo; cases hBo
        · -- betweenOpen q1Sq K B → B が q1 の王手を遮る
          have hbt : betweenOpen q1Sq K B :=
            betweenOpen_symm ⟨hray_q, m + 1, by omega, by omega, hB_eq.1, hB_eq.2⟩
          have hnone := pieceAttacks_clear_of_ge_two hq1a_next hnotK_q1 B hbt
          rw [hBg_next] at hnone; cases hnone
    -- (d) 飛車枚数 ≤ 2
    have hrooks : (if needsRookBehind 0 0 ((af.file.val : Int) - K.file.val) ((af.rank.val : Int) - K.rank.val) (-1) then 1 else 0) +
                  (if needsRookBehind 0 0 ((at_.file.val : Int) - K.file.val) ((at_.rank.val : Int) - K.rank.val) (-1) then 1 else 0) +
                  (if needsRookBehind lx ly ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) 1 then 1 else 0) ≤ 2 := by
      obtain ⟨s1, r1, s2, r2, hs12, hr1g, hr2g, hr1o, hr2o, _, _, hr1bet, hr2bet, hr1imm, hr2imm⟩ :=
        c.disc_move_two_distinct_sliders hmj hgj hnsj
      obtain ⟨s3, r3, hr3g, hr3o, _, hr3bet, hr3imm⟩ := c.disc_has_staring_slider_behind hBg hBmov
      rw [hpPo] at hr1o hr2o hr1bet hr2bet hr1imm hr2imm
      rw [hBo] at hr3o hr3bet hr3imm
      have hs31 : s3 ≠ s1 := by
        intro heq; rw [heq, hr1g] at hr3g; have := Option.some.inj hr3g; rw [← this, hr1o] at hr3o; cases hr3o
      have hs32 : s3 ≠ s2 := by
        intro heq; rw [heq, hr2g] at hr3g; have := Option.some.inj hr3g; rw [← this, hr2o] at hr3o; cases hr3o
      have hneed_rook : ∀ (r : Piece) (rSq k x : Square),
          pieceAttacks c.immobileBoard r rSq k = true → betweenOpen rSq k x →
          (x.file.val = k.file.val ∨ x.rank.val = k.rank.val) →
          needsRookBehind 0 0 ((x.file.val : Int) - k.file.val) ((x.rank.val : Int) - k.rank.val)
            (if r.owner == .sente then -1 else 1) = true →
          r.kind = .rook := by
        intro r rSq k x himm hbet horth hneed
        have hdir := betweenOpen_same_dir hbet
        have horth_r : rSq.file.val = k.file.val ∨ rSq.rank.val = k.rank.val := by
          rcases horth with hf0 | hr0
          · left; have : signInt ((x.file.val : Int) - k.file.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
            have := (signInt_eq_zero_iff _).mp (hdir.2.1.symm.trans this); omega
          · right; have : signInt ((x.rank.val : Int) - k.rank.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
            have := (signInt_eq_zero_iff _).mp (hdir.2.2.symm.trans this); omega
        rcases (slider_kind_of_betweenOpen himm hbet).2 horth_r with hr | ⟨_, _, hfile, hlance⟩
        · exact hr
        · exfalso
          unfold needsRookBehind at hneed
          simp only [Int.sub_zero, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                     beq_eq_false_iff_ne, decide_eq_false_iff_not] at hneed
          have hx_f0 : (x.file.val : Int) - k.file.val = 0 := by
            have : signInt ((rSq.file.val : Int) - k.file.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
            exact (signInt_eq_zero_iff _).mp (hdir.2.1.trans this)
          cases hro : r.owner <;> simp [hro] at hlance hneed
          · have : signInt ((rSq.rank.val : Int) - k.rank.val) = 1 := (signInt_eq_one_iff _).mpr (by omega)
            have := (signInt_eq_one_iff _).mp (hdir.2.2.trans this); omega
          · have : signInt ((rSq.rank.val : Int) - k.rank.val) = -1 := (signInt_eq_neg_one_iff _).mpr (by omega)
            have := (signInt_eq_neg_one_iff _).mp (hdir.2.2.trans this); omega
      have hgt_next : Board.get (c.pos (c.nextIdx j)).board at_ = some pP := by
        rw [c.step_eq j, hmj]; simp only [applyRawMove, hgj]
        exact board_get_set_eq (boardWF_set (c.valid j).wf af none) at_ _
      have horth1 := (c.disc_bishop_on_orth hgj (c.nonStaring_move_endpoints_movable hmj hgj hnsj).1).1
      have horth2 := (c.disc_bishop_on_orth hgt_next (c.nonStaring_move_endpoints_movable hmj hgj hnsj).2).1
      have horth3 := (c.disc_bishop_on_orth hBg hBmov).1
      rw [hpPo] at horth1 horth2; rw [hBo] at horth3
      have hneed3_shift : needsRookBehind lx ly ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) 1 =
          needsRookBehind 0 0 ((B.file.val : Int) - L.file.val) ((B.rank.val : Int) - L.rank.val) 1 := by
        unfold needsRookBehind; dsimp only [lx, ly]; simp only [Int.sub_zero]
        have h1 : ((B.file.val : Int) - K.file.val) - ((L.file.val : Int) - K.file.val) = (B.file.val : Int) - L.file.val := by omega
        have h2 : ((B.rank.val : Int) - K.rank.val) - ((L.rank.val : Int) - K.rank.val) = (B.rank.val : Int) - L.rank.val := by omega
        rw [h1, h2]
      by_cases hn1 : needsRookBehind 0 0 ((af.file.val : Int) - K.file.val) ((af.rank.val : Int) - K.rank.val) (-1) = true
      · by_cases hn2 : needsRookBehind 0 0 ((at_.file.val : Int) - K.file.val) ((at_.rank.val : Int) - K.rank.val) (-1) = true
        · by_cases hn3 : needsRookBehind lx ly ((B.file.val : Int) - K.file.val) ((B.rank.val : Int) - K.rank.val) 1 = true
          · exfalso
            have hk1 := hneed_rook r1 s1 K af hr1imm hr1bet horth1 (by simpa [hr1o] using hn1)
            have hk2 := hneed_rook r2 s2 K at_ hr2imm hr2bet horth2 (by simpa [hr2o] using hn2)
            have hk3 := hneed_rook r3 s3 L B hr3imm hr3bet horth3 (by simpa [hr3o, ← hneed3_shift] using hn3)
            have hge3 := board_countP_ge_three (p := fun x => x.2.kind == .rook) (c.valid j).wf hs12 hs31.symm hs32.symm hr1g hr2g hr3g
              (by simp [hk1]) (by simp [hk2]) (by simp [hk3])
            have hle2 := board_rooks_le_two (c.valid j); omega
          · simp [hn1, hn2, hn3]
        · simp [hn1, hn2]; split <;> omega
      · simp [hn1]; split <;> split <;> omega
    -- (e) validPMove と discHCount (-1) の等式
    constructor
    · unfold validPMove relBetClosed
      have hne1 : ((B.file.val : Int) - K.file.val == (af.file.val : Int) - K.file.val &&
                   (B.rank.val : Int) - K.rank.val == (af.rank.val : Int) - K.rank.val) = false := by
        have := square_ne_iff.mp hB_ne_af; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hne2 : ((B.file.val : Int) - K.file.val == (at_.file.val : Int) - K.file.val &&
                   (B.rank.val : Int) - K.rank.val == (at_.rank.val : Int) - K.rank.val) = false := by
        have := square_ne_iff.mp hB_ne_at; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      simp [hne1, hne2, hnbet_ft, hnbet_atL, hnbet_afK, hnot_next_beh, hrooks]
    · -- discHCount (-1) j の計算
      have hH_cross : ∀ s : Square,
          c.inHalfPlane (-1) s = decide (relCross lx ly ((s.file.val : Int) - K.file.val) ((s.rank.val : Int) - K.rank.val) > 0) := by
        intro s; unfold inHalfPlane crossKL relCross; dsimp only [lx, ly, L, K]
        have hflip := cross_flip
          (c.kingOf .sente).file.val (c.kingOf .sente).rank.val
          (c.kingOf .gote).file.val (c.kingOf .gote).rank.val s.file.val s.rank.val
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      have hH_chk : c.inHalfPlane (-1) (c.chkSq j) = c.inHalfPlane (-1) at_ := by
        rcases c.move_dest_resolves_check j with heq | hbet
        · rw [hmj] at heq; dsimp only [moveDest] at heq; rw [← heq]
        · rw [hmj] at hbet; dsimp only [moveDest] at hbet
          unfold inHalfPlane; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          exact (c.crossKL_betweenOpen_sign_iff hbet).symm
      -- 盤上の動く非睨み駒は (af, pP) と (B, qB_p) の2枚だけ！
      have hcnt_board : (c.pos j).board.countP (fun x => c.isMovableNonStaring x.2 x.1 && c.inHalfPlane (-1) x.1) =
          (if c.inHalfPlane (-1) af then 1 else 0) + (if c.inHalfPlane (-1) B then 1 else 0) := by
        let pred := fun x : Square × Piece => c.isMovableNonStaring x.2 x.1 && c.inHalfPlane (-1) x.1
        have hc1 := countP_set (c.valid j).wf af none pred
        have hc2 := countP_set (boardWF_set (c.valid j).wf af none) B none pred
        rw [hgj] at hc1
        rw [board_get_set_ne (c.valid j).wf hB_ne_af none, hBg] at hc2
        dsimp only [pred] at hc1 hc2
        have hmov_af := (c.nonStaring_move_endpoints_movable hmj hgj hnsj).1
        have hBmov' : c.isMovableNonStaring qB_p B = true := hBmov
        simp only [hmov_af, Bool.true_and, Nat.add_zero] at hc1
        simp only [hBmov', Bool.true_and, Nat.add_zero] at hc2
        have hrest0 : ((c.pos j).board.set af none |>.set B none).countP pred = 0 := by
          rw [List.countP_eq_zero]
          rintro ⟨s, p⟩ hmem
          have hgs := (board_get_eq_some_iff (boardWF_set (boardWF_set (c.valid j).wf af none) B none)).mpr hmem
          have hs_ne_B : s ≠ B := by
            intro heq; rw [heq, board_get_set_eq (boardWF_set (c.valid j).wf af none) B none] at hgs; cases hgs
          rw [board_get_set_ne (boardWF_set (c.valid j).wf af none) hs_ne_B] at hgs
          have hs_ne_af : s ≠ af := by
            intro heq; rw [heq, board_get_set_eq (c.valid j).wf af none] at hgs; cases hgs
          rw [board_get_set_ne (c.valid j).wf hs_ne_af none] at hgs
          cases hms : c.isMovableNonStaring p s with
          | false => simp [pred, hms]
          | true =>
            exfalso
            cases ho : p.owner
            · have := (c.bishSq_spec j .sente).choose_spec.2.2.2.2 s p hgs ho hms
              exact hs_ne_af (this.trans haf_eq.symm)
            · have := (c.bishSq_spec j .gote).choose_spec.2.2.2.2 s p hgs ho hms
              exact hs_ne_B this
        dsimp only [pred] at hrest0
        change ((c.pos j).board.set af none |>.set B none).countP (fun x => c.isMovableNonStaring x.2 x.1 && c.inHalfPlane (-1) x.1) = 0 at hrest0
        rw [hrest0] at hc2; omega
      unfold discHCount
      rw [hcnt_board, hH_chk, hH_cross af, hH_cross at_, hH_cross B]
      simp only [decide_eq_true_eq]; omega
  -- 補助（対称）：任意の Q 移動（bf → bt）時点で P の位置 A は validQMove を満たし、discHCount (-1) = hB1+hB2+hA
  have hvalidQ : ∀ (j : Fin c.len) (bf bt : Square),
      c.mv j = .move bf bt false →
      Board.get (c.pos j).board bf = some pQ →
      c.stares pQ bf = false →
      bf = c.bishSq j .gote →
      let A := c.bishSq j .sente
      validQMove lx ly
        ((bf.file.val : Int) - K.file.val) ((bf.rank.val : Int) - K.rank.val)
        ((bt.file.val : Int) - K.file.val) ((bt.rank.val : Int) - K.rank.val)
        ((A.file.val : Int) - K.file.val) ((A.rank.val : Int) - K.rank.val) = true ∧
      c.discHCount (-1) j =
        (if relCross lx ly ((bf.file.val : Int) - K.file.val) ((bf.rank.val : Int) - K.rank.val) > 0 then 1 else 0) +
        (if relCross lx ly ((bt.file.val : Int) - K.file.val) ((bt.rank.val : Int) - K.rank.val) > 0 then 1 else 0) +
        (if relCross lx ly ((A.file.val : Int) - K.file.val) ((A.rank.val : Int) - K.rank.val) > 0 then 1 else 0) := by
    intro j bf bt hmj hgj hnsj hbf_eq A
    obtain ⟨qA_p, hAg, hAo, _, hAmov, _⟩ := c.bishSq_spec j .sente
    have hAns : c.stares qA_p A = false := by
      simp only [isMovableNonStaring, Bool.and_eq_true, Bool.not_eq_true'] at hAmov; exact hAmov.1
    obtain ⟨mpj, h1, hown, _, _, hatt_ft⟩ := c.move_legal_info hmj
    rw [hgj] at h1; have hpeq := Option.some.inj h1; subst hpeq
    have hturn_j : (c.pos j).turn = .gote := by rw [← hown, hpQo]
    have hA_ne_bf : A ≠ bf := by
      intro heq; dsimp only [A] at heq; rw [heq, hgj] at hAg; have := Option.some.inj hAg; rw [← this, hpQo] at hAo; cases hAo
    have hA_ne_bt : A ≠ bt := by
      intro heq; dsimp only [A] at heq hAns; rw [heq] at hAg hAns
      have hsc := c.nonStaring_never_captured hmj hAg; rw [hAns] at hsc; cases hsc
    have hnbet_ft : relBet ((bf.file.val : Int) - K.file.val) ((bf.rank.val : Int) - K.rank.val)
                           ((bt.file.val : Int) - K.file.val) ((bt.rank.val : Int) - K.rank.val)
                           ((A.file.val : Int) - K.file.val) ((A.rank.val : Int) - K.rank.val) = false := by
      rw [relBet_shift]
      cases hb : relBet bf.file.val bf.rank.val bt.file.val bt.rank.val A.file.val A.rank.val with
      | false => rfl
      | true =>
        exfalso
        have hbt : betweenOpen bf bt A := by
          unfold relBet at hb; dsimp only at hb
          split at hb
          · cases hb
          · rename_i hcond
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
            rw [List.any_eq_true] at hb
            obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
            have hray : (bt.file.val : Int) - bf.file.val = 0 ∨ (bt.rank.val : Int) - bf.rank.val = 0 ∨
                ((bt.file.val : Int) - bf.file.val).natAbs = ((bt.rank.val : Int) - bf.rank.val).natAbs := by
              have := hcond.2
              by_cases h1 : (bt.file.val : Int) - bf.file.val = 0
              · exact Or.inl h1
              · by_cases h2 : (bt.rank.val : Int) - bf.rank.val = 0
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : ((bt.file.val : Int) - bf.file.val).natAbs = ((bt.rank.val : Int) - bf.rank.val).natAbs
                  · exact Or.inr (Or.inr h3)
                  · exfalso; apply this; simp [h1, h2, h3]
            exact ⟨hray, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
        have hnotK := not_unprom_knight_of_betweenOpen hatt_ft hbt
        have hnone := pieceAttacks_clear_of_ge_two hatt_ft hnotK A hbt
        rw [hAg] at hnone; cases hnone
    have hnbet_btK : relBet ((bt.file.val : Int) - K.file.val) ((bt.rank.val : Int) - K.rank.val)
                            0 0
                            ((A.file.val : Int) - K.file.val) ((A.rank.val : Int) - K.rank.val) = false := by
      rw [relBet_shift_zero_m]
      cases hb : relBet bt.file.val bt.rank.val K.file.val K.rank.val A.file.val A.rank.val with
      | false => rfl
      | true =>
        exfalso
        have hbt : betweenOpen bt K A := by
          unfold relBet at hb; dsimp only at hb
          split at hb
          · cases hb
          · rename_i hcond
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
            rw [List.any_eq_true] at hb
            obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
            have hray : (K.file.val : Int) - bt.file.val = 0 ∨ (K.rank.val : Int) - bt.rank.val = 0 ∨
                ((K.file.val : Int) - bt.file.val).natAbs = ((K.rank.val : Int) - bt.rank.val).natAbs := by
              have := hcond.2
              by_cases h1 : (K.file.val : Int) - bt.file.val = 0
              · exact Or.inl h1
              · by_cases h2 : (K.rank.val : Int) - bt.rank.val = 0
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : ((K.file.val : Int) - bt.file.val).natAbs = ((K.rank.val : Int) - bt.rank.val).natAbs
                  · exact Or.inr (Or.inr h3)
                  · exfalso; apply this; simp [h1, h2, h3]
            exact ⟨hray, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
        have hres := c.move_dest_resolves_check j
        dsimp only [moveDest] at hres; rw [hmj, hturn_j] at hres
        obtain ⟨e, _, _, hea, _⟩ := c.chkSq_spec j; rw [hturn_j] at hea
        have hbet_eA : betweenOpen (c.chkSq j) K A := by
          rcases hres with rfl | hbet_e
          · exact hbt
          · exact betweenOpen_trans_left hbet_e hbt
        have hnotK := not_unprom_knight_of_betweenOpen hea hbet_eA
        have hnone := pieceAttacks_clear_of_ge_two hea hnotK A hbet_eA
        rw [hAg] at hnone; cases hnone
    obtain ⟨q1Sq, q1, hq1g_next, hq1o, hq1a_next, hq1bet, _, _, _, _⟩ :=
      c.nonStaring_move_unique_checker hmj hgj hnsj
    rw [hturn_j] at hq1o hq1a_next hq1bet
    simp only [Player.opponent] at hq1a_next hq1bet
    change betweenOpen q1Sq L bf at hq1bet
    have hAg_next : Board.get (c.pos (c.nextIdx j)).board A = some qA_p := by
      rw [c.step_eq j, hmj]; simp only [applyRawMove, hgj]
      rw [board_get_set_ne (boardWF_set (c.valid j).wf bf none) hA_ne_bt]
      rw [board_get_set_ne (c.valid j).wf hA_ne_bf none]; exact hAg
    have hnotK_q1 := not_unprom_knight_of_betweenOpen hq1a_next hq1bet
    have hnbet_bfL : relBet ((bf.file.val : Int) - K.file.val) ((bf.rank.val : Int) - K.rank.val)
                            lx ly
                            ((A.file.val : Int) - K.file.val) ((A.rank.val : Int) - K.rank.val) = false := by
      dsimp only [lx, ly]; rw [relBet_shift]
      cases hb : relBet bf.file.val bf.rank.val L.file.val L.rank.val A.file.val A.rank.val with
      | false => rfl
      | true =>
        exfalso
        have hbt : betweenOpen bf L A := by
          unfold relBet at hb; dsimp only at hb
          split at hb
          · cases hb
          · rename_i hcond
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
            rw [List.any_eq_true] at hb
            obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
            have hray : (L.file.val : Int) - bf.file.val = 0 ∨ (L.rank.val : Int) - bf.rank.val = 0 ∨
                ((L.file.val : Int) - bf.file.val).natAbs = ((L.rank.val : Int) - bf.rank.val).natAbs := by
              have := hcond.2
              by_cases h1 : (L.file.val : Int) - bf.file.val = 0
              · exact Or.inl h1
              · by_cases h2 : (L.rank.val : Int) - bf.rank.val = 0
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : ((L.file.val : Int) - bf.file.val).natAbs = ((L.rank.val : Int) - bf.rank.val).natAbs
                  · exact Or.inr (Or.inr h3)
                  · exfalso; apply this; simp [h1, h2, h3]
            exact ⟨hray, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
        have hnone := pieceAttacks_clear_of_ge_two hq1a_next hnotK_q1 A (betweenOpen_trans_left hq1bet hbt)
        rw [hAg_next] at hnone; cases hnone
    have hnot_next_beh : isNextBehind lx ly ((bf.file.val : Int) - K.file.val) ((bf.rank.val : Int) - K.rank.val)
                                            ((A.file.val : Int) - K.file.val) ((A.rank.val : Int) - K.rank.val) = false := by
      cases hnb : isNextBehind lx ly ((bf.file.val : Int) - K.file.val) ((bf.rank.val : Int) - K.rank.val)
                                     ((A.file.val : Int) - K.file.val) ((A.rank.val : Int) - K.rank.val) with
      | false => rfl
      | true =>
        exfalso
        unfold isNextBehind at hnb
        dsimp only [lx, ly] at hnb
        have h1 : ((bf.file.val : Int) - K.file.val) - ((L.file.val : Int) - K.file.val) = (bf.file.val : Int) - L.file.val := by omega
        have h2 : ((bf.rank.val : Int) - K.rank.val) - ((L.rank.val : Int) - K.rank.val) = (bf.rank.val : Int) - L.rank.val := by omega
        rw [h1, h2] at hnb
        simp only [Bool.and_eq_true, beq_iff_eq] at hnb
        rcases betweenOpen_symm hq1bet with ⟨hray_q, m, hm1, hmlt, hff, hfr⟩
        have hdir_q := (betweenOpen_same_dir hq1bet).2
        have hA_eq : (A.file.val : Int) = L.file.val + (m + 1 : Nat) * signInt ((q1Sq.file.val : Int) - L.file.val) ∧
                     (A.rank.val : Int) = L.rank.val + (m + 1 : Nat) * signInt ((q1Sq.rank.val : Int) - L.rank.val) := by
          simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, ← hdir_q.1, ← hdir_q.2]
          rw [← hdir_q.1] at hff; rw [← hdir_q.2] at hfr
          exact ⟨by omega, by omega⟩
        by_cases hm1eq : m + 1 = max (((q1Sq.file.val : Int) - L.file.val).natAbs) (((q1Sq.rank.val : Int) - L.rank.val).natAbs)
        · obtain ⟨hqf_S, hqr_S⟩ := ray_diff_eq_steps_mul_sign hray_q
          have hAq : A = q1Sq := by
            apply square_ext
            · have : (q1Sq.file.val : Int) = L.file.val + (m + 1 : Nat) * signInt ((q1Sq.file.val : Int) - L.file.val) := by
                rw [hm1eq]; omega
              omega
            · have : (q1Sq.rank.val : Int) = L.rank.val + (m + 1 : Nat) * signInt ((q1Sq.rank.val : Int) - L.rank.val) := by
                rw [hm1eq]; omega
              omega
          rw [hAq, hq1g_next] at hAg_next; have := Option.some.inj hAg_next
          rw [← this, hq1o] at hAo; cases hAo
        · have hbt : betweenOpen q1Sq L A :=
            betweenOpen_symm ⟨hray_q, m + 1, by omega, by omega, hA_eq.1, hA_eq.2⟩
          have hnone := pieceAttacks_clear_of_ge_two hq1a_next hnotK_q1 A hbt
          rw [hAg_next] at hnone; cases hnone
    have hrooks : (if needsRookBehind lx ly ((bf.file.val : Int) - K.file.val) ((bf.rank.val : Int) - K.rank.val) 1 then 1 else 0) +
                  (if needsRookBehind lx ly ((bt.file.val : Int) - K.file.val) ((bt.rank.val : Int) - K.rank.val) 1 then 1 else 0) +
                  (if needsRookBehind 0 0 ((A.file.val : Int) - K.file.val) ((A.rank.val : Int) - K.rank.val) (-1) then 1 else 0) ≤ 2 := by
      obtain ⟨s1, r1, s2, r2, hs12, hr1g, hr2g, hr1o, hr2o, _, _, hr1bet, hr2bet, hr1imm, hr2imm⟩ :=
        c.disc_move_two_distinct_sliders hmj hgj hnsj
      obtain ⟨s3, r3, hr3g, hr3o, _, hr3bet, hr3imm⟩ := c.disc_has_staring_slider_behind hAg hAmov
      rw [hpQo] at hr1o hr2o hr1bet hr2bet hr1imm hr2imm
      rw [hAo] at hr3o hr3bet hr3imm
      have hs31 : s3 ≠ s1 := by
        intro heq; rw [heq, hr1g] at hr3g; have := Option.some.inj hr3g; rw [← this, hr1o] at hr3o; cases hr3o
      have hs32 : s3 ≠ s2 := by
        intro heq; rw [heq, hr2g] at hr3g; have := Option.some.inj hr3g; rw [← this, hr2o] at hr3o; cases hr3o
      have hneed_rook : ∀ (r : Piece) (rSq k x : Square),
          pieceAttacks c.immobileBoard r rSq k = true → betweenOpen rSq k x →
          (x.file.val = k.file.val ∨ x.rank.val = k.rank.val) →
          needsRookBehind 0 0 ((x.file.val : Int) - k.file.val) ((x.rank.val : Int) - k.rank.val)
            (if r.owner == .sente then -1 else 1) = true →
          r.kind = .rook := by
        intro r rSq k x himm hbet horth hneed
        have hdir := betweenOpen_same_dir hbet
        have horth_r : rSq.file.val = k.file.val ∨ rSq.rank.val = k.rank.val := by
          rcases horth with hf0 | hr0
          · left; have : signInt ((x.file.val : Int) - k.file.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
            have := (signInt_eq_zero_iff _).mp (hdir.2.1.symm.trans this); omega
          · right; have : signInt ((x.rank.val : Int) - k.rank.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
            have := (signInt_eq_zero_iff _).mp (hdir.2.2.symm.trans this); omega
        rcases (slider_kind_of_betweenOpen himm hbet).2 horth_r with hr | ⟨_, _, hfile, hlance⟩
        · exact hr
        · exfalso
          unfold needsRookBehind at hneed
          simp only [Int.sub_zero, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                     beq_eq_false_iff_ne, decide_eq_false_iff_not] at hneed
          have hx_f0 : (x.file.val : Int) - k.file.val = 0 := by
            have : signInt ((rSq.file.val : Int) - k.file.val) = 0 := (signInt_eq_zero_iff _).mpr (by omega)
            exact (signInt_eq_zero_iff _).mp (hdir.2.1.trans this)
          cases hro : r.owner <;> simp [hro] at hlance hneed
          · have : signInt ((rSq.rank.val : Int) - k.rank.val) = 1 := (signInt_eq_one_iff _).mpr (by omega)
            have := (signInt_eq_one_iff _).mp (hdir.2.2.trans this); omega
          · have : signInt ((rSq.rank.val : Int) - k.rank.val) = -1 := (signInt_eq_neg_one_iff _).mpr (by omega)
            have := (signInt_eq_neg_one_iff _).mp (hdir.2.2.trans this); omega
      have hgt_next : Board.get (c.pos (c.nextIdx j)).board bt = some pQ := by
        rw [c.step_eq j, hmj]; simp only [applyRawMove, hgj]
        exact board_get_set_eq (boardWF_set (c.valid j).wf bf none) bt _
      have horth1 := (c.disc_bishop_on_orth hgj (c.nonStaring_move_endpoints_movable hmj hgj hnsj).1).1
      have horth2 := (c.disc_bishop_on_orth hgt_next (c.nonStaring_move_endpoints_movable hmj hgj hnsj).2).1
      have horth3 := (c.disc_bishop_on_orth hAg hAmov).1
      rw [hpQo] at horth1 horth2; rw [hAo] at horth3
      have hneed_shift : ∀ x : Square,
          needsRookBehind lx ly ((x.file.val : Int) - K.file.val) ((x.rank.val : Int) - K.rank.val) 1 =
          needsRookBehind 0 0 ((x.file.val : Int) - L.file.val) ((x.rank.val : Int) - L.rank.val) 1 := by
        intro x; unfold needsRookBehind; dsimp only [lx, ly]; simp only [Int.sub_zero]
        have h1 : ((x.file.val : Int) - K.file.val) - ((L.file.val : Int) - K.file.val) = (x.file.val : Int) - L.file.val := by omega
        have h2 : ((x.rank.val : Int) - K.rank.val) - ((L.rank.val : Int) - K.rank.val) = (x.rank.val : Int) - L.rank.val := by omega
        rw [h1, h2]
      by_cases hn1 : needsRookBehind lx ly ((bf.file.val : Int) - K.file.val) ((bf.rank.val : Int) - K.rank.val) 1 = true
      · by_cases hn2 : needsRookBehind lx ly ((bt.file.val : Int) - K.file.val) ((bt.rank.val : Int) - K.rank.val) 1 = true
        · by_cases hn3 : needsRookBehind 0 0 ((A.file.val : Int) - K.file.val) ((A.rank.val : Int) - K.rank.val) (-1) = true
          · exfalso
            have hk1 := hneed_rook r1 s1 L bf hr1imm hr1bet horth1 (by simpa [hr1o, ← hneed_shift bf] using hn1)
            have hk2 := hneed_rook r2 s2 L bt hr2imm hr2bet horth2 (by simpa [hr2o, ← hneed_shift bt] using hn2)
            have hk3 := hneed_rook r3 s3 K A hr3imm hr3bet horth3 (by simpa [hr3o] using hn3)
            have hge3 := board_countP_ge_three (p := fun x => x.2.kind == .rook) (c.valid j).wf hs12 hs31.symm hs32.symm hr1g hr2g hr3g
              (by simp [hk1]) (by simp [hk2]) (by simp [hk3])
            have hle2 := board_rooks_le_two (c.valid j); omega
          · simp [hn1, hn2, hn3]
        · simp [hn1, hn2]; split <;> omega
      · simp [hn1]; split <;> split <;> omega
    constructor
    · unfold validQMove relBetClosed
      have hne1 : ((A.file.val : Int) - K.file.val == (bf.file.val : Int) - K.file.val &&
                   (A.rank.val : Int) - K.rank.val == (bf.rank.val : Int) - K.rank.val) = false := by
        have := square_ne_iff.mp hA_ne_bf; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hne2 : ((A.file.val : Int) - K.file.val == (bt.file.val : Int) - K.file.val &&
                   (A.rank.val : Int) - K.rank.val == (bt.rank.val : Int) - K.rank.val) = false := by
        have := square_ne_iff.mp hA_ne_bt; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      simp [hne1, hne2, hnbet_ft, hnbet_btK, hnbet_bfL, hnot_next_beh, hrooks]
    · have hH_cross : ∀ s : Square,
          c.inHalfPlane (-1) s = decide (relCross lx ly ((s.file.val : Int) - K.file.val) ((s.rank.val : Int) - K.rank.val) > 0) := by
        intro s; unfold inHalfPlane crossKL relCross; dsimp only [lx, ly, L, K]
        have hflip := cross_flip
          (c.kingOf .sente).file.val (c.kingOf .sente).rank.val
          (c.kingOf .gote).file.val (c.kingOf .gote).rank.val s.file.val s.rank.val
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      have hH_chk : c.inHalfPlane (-1) (c.chkSq j) = c.inHalfPlane (-1) bt := by
        rcases c.move_dest_resolves_check j with heq | hbet
        · rw [hmj] at heq; dsimp only [moveDest] at heq; rw [← heq]
        · rw [hmj] at hbet; dsimp only [moveDest] at hbet
          unfold inHalfPlane; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          exact (c.crossKL_betweenOpen_sign_iff hbet).symm
      have hcnt_board : (c.pos j).board.countP (fun x => c.isMovableNonStaring x.2 x.1 && c.inHalfPlane (-1) x.1) =
          (if c.inHalfPlane (-1) bf then 1 else 0) + (if c.inHalfPlane (-1) A then 1 else 0) := by
        let pred := fun x : Square × Piece => c.isMovableNonStaring x.2 x.1 && c.inHalfPlane (-1) x.1
        have hc1 := countP_set (c.valid j).wf bf none pred
        have hc2 := countP_set (boardWF_set (c.valid j).wf bf none) A none pred
        rw [hgj] at hc1
        rw [board_get_set_ne (c.valid j).wf hA_ne_bf none, hAg] at hc2
        dsimp only [pred] at hc1 hc2
        have hmov_bf := (c.nonStaring_move_endpoints_movable hmj hgj hnsj).1
        have hAmov' : c.isMovableNonStaring qA_p A = true := hAmov
        simp only [hmov_bf, Bool.true_and, Nat.add_zero] at hc1
        simp only [hAmov', Bool.true_and, Nat.add_zero] at hc2
        have hrest0 : ((c.pos j).board.set bf none |>.set A none).countP pred = 0 := by
          rw [List.countP_eq_zero]
          rintro ⟨s, p⟩ hmem
          have hgs := (board_get_eq_some_iff (boardWF_set (boardWF_set (c.valid j).wf bf none) A none)).mpr hmem
          have hs_ne_A : s ≠ A := by
            intro heq; rw [heq, board_get_set_eq (boardWF_set (c.valid j).wf bf none) A none] at hgs; cases hgs
          rw [board_get_set_ne (boardWF_set (c.valid j).wf bf none) hs_ne_A] at hgs
          have hs_ne_bf : s ≠ bf := by
            intro heq; rw [heq, board_get_set_eq (c.valid j).wf bf none] at hgs; cases hgs
          rw [board_get_set_ne (c.valid j).wf hs_ne_bf none] at hgs
          cases hms : c.isMovableNonStaring p s with
          | false => simp [pred, hms]
          | true =>
            exfalso
            cases ho : p.owner
            · have := (c.bishSq_spec j .sente).choose_spec.2.2.2.2 s p hgs ho hms
              exact hs_ne_A this
            · have := (c.bishSq_spec j .gote).choose_spec.2.2.2.2 s p hgs ho hms
              exact hs_ne_bf (this.trans hbf_eq.symm)
        dsimp only [pred] at hrest0
        change ((c.pos j).board.set bf none |>.set A none).countP (fun x => c.isMovableNonStaring x.2 x.1 && c.inHalfPlane (-1) x.1) = 0 at hrest0
        rw [hrest0] at hc2; omega
      unfold discHCount
      rw [hcnt_board, hH_chk, hH_cross bf, hH_cross bt, hH_cross A]
      simp only [decide_eq_true_eq]; omega
  -- 3. 4つの移動から得た情報を `bishopNoConfigCheck_eq_true` に代入して矛盾！
  obtain ⟨hvP12, hHP12⟩ := hvalidP iP12 A1 A2 hmP12 hgP12 hnsP1 hA1_eq
  obtain ⟨hvP21, hHP21⟩ := hvalidP iP21 A2 A1 hmP21 hgP21 hnsP2 hA2_21
  obtain ⟨hvQ12, hHQ12⟩ := hvalidQ iQ12 B1 B2 hmQ12 hgQ12 hnsQ1 hB1_eq
  obtain ⟨hvQ21, hHQ21⟩ := hvalidQ iQ21 B2 B1 hmQ21 hgQ21 hnsQ2 hB2_21
  -- 不変量 H := discHCount (-1) iP12 ∈ {0, 1, 2, 3}
  let H := c.discHCount (-1) iP12
  have hH_le3 : H ≤ 3 := by dsimp [H]; rw [hHP12]; split <;> split <;> split <;> omega
  have hH_mem : H ∈ ([0, 1, 2, 3] : List Nat) := by
    have : H = 0 ∨ H = 1 ∨ H = 2 ∨ H = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hHP21' : H = c.discHCount (-1) iP21 := c.discHCount_const (-1) iP12 iP21
  have hHQ12' : H = c.discHCount (-1) iQ12 := c.discHCount_const (-1) iP12 iQ12
  have hHQ21' : H = c.discHCount (-1) iQ21 := c.discHCount_const (-1) iP12 iQ21
  -- 座標 (a1x, a1y, a2x, a2y) ∈ pPairs かつ (b1x, b1y, b2x, b2y) ∈ qPairs を確認
  have hradP := c.bishop_move_same_radius hmP12 hgP12 hnsP1; rw [hpPo] at hradP
  have hradQ := c.bishop_move_same_radius hmQ12 hgQ12 hnsQ1; rw [hpQo] at hradQ
  let dS : Int := (max (((A1.file.val : Int) - K.file.val).natAbs) (((A1.rank.val : Int) - K.rank.val).natAbs) : Nat)
  let dG : Int := (max (((B1.file.val : Int) - L.file.val).natAbs) (((B1.rank.val : Int) - L.rank.val).natAbs) : Nat)
  let sx : Int := signInt ((A1.file.val : Int) - K.file.val)
  let sy : Int := signInt ((A2.rank.val : Int) - K.rank.val)
  let tx : Int := signInt ((B1.file.val : Int) - L.file.val)
  let ty : Int := signInt ((B2.rank.val : Int) - L.rank.val)
  have hsign_mul_abs : ∀ z : Int, signInt z * (z.natAbs : Int) = z := by
    intro z; rcases signInt_cases z with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
  have hA1_coords : (A1.file.val : Int) - K.file.val = sx * dS ∧ (A1.rank.val : Int) - K.rank.val = 0 := by
    simp only [Player.opponent] at hA1_r hradP
    have h1 : (A1.rank.val : Int) - K.rank.val = 0 := by dsimp [K]; omega
    have hd : dS = (((A1.file.val : Int) - K.file.val).natAbs : Int) := by dsimp [dS, K] at h1 ⊢; omega
    exact ⟨by dsimp [sx]; rw [hd, hsign_mul_abs], h1⟩
  have hA2_coords : (A2.file.val : Int) - K.file.val = 0 ∧ (A2.rank.val : Int) - K.rank.val = sy * dS := by
    simp only [Player.opponent] at hA2_f hradP
    have h1 : (A2.file.val : Int) - K.file.val = 0 := by dsimp [K]; omega
    have hd : dS = (((A2.rank.val : Int) - K.rank.val).natAbs : Int) := by
      have heq := hradP.2.2.1; dsimp [dS, K] at h1 heq ⊢; omega
    exact ⟨h1, by dsimp [sy]; rw [hd, hsign_mul_abs]⟩
  have hB1_coords : (B1.file.val : Int) - K.file.val = lx + tx * dG ∧ (B1.rank.val : Int) - K.rank.val = ly := by
    simp only [Player.opponent] at hB1_r hradQ
    have h1 : (B1.rank.val : Int) - L.rank.val = 0 := by dsimp [L]; omega
    have hd : dG = (((B1.file.val : Int) - L.file.val).natAbs : Int) := by dsimp [dG, L] at h1 ⊢; omega
    have htx' : tx * dG = (B1.file.val : Int) - L.file.val := by dsimp [tx]; rw [hd, hsign_mul_abs]
    exact ⟨by dsimp [lx, L, K] at htx' ⊢; omega, by dsimp [ly, L, K] at h1 ⊢; omega⟩
  have hB2_coords : (B2.file.val : Int) - K.file.val = lx ∧ (B2.rank.val : Int) - K.rank.val = ly + ty * dG := by
    simp only [Player.opponent] at hB2_f hradQ
    have h1 : (B2.file.val : Int) - L.file.val = 0 := by dsimp [L]; omega
    have hd : dG = (((B2.rank.val : Int) - L.rank.val).natAbs : Int) := by
      have heq := hradQ.2.2.1; dsimp [dG, L] at h1 heq ⊢; omega
    have hty' : ty * dG = (B2.rank.val : Int) - L.rank.val := by dsimp [ty]; rw [hd, hsign_mul_abs]
    exact ⟨by dsimp [lx, L, K] at h1 ⊢; omega, by dsimp [ly, L, K] at hty' ⊢; omega⟩
  -- bishopNoConfigCheck_eq_true を取り出して展開
  have hcheck := bishopNoConfigCheck_eq_true
  unfold bishopNoConfigCheck at hcheck
  simp only [List.all_eq_true] at hcheck
  have hlx_m : lx ∈ range17 := mem_range17 (by dsimp [lx]; omega) (by dsimp [lx]; omega)
  have hly_m : ly ∈ range17 := mem_range17 (by dsimp [ly]; omega) (by dsimp [ly]; omega)
  have hdist_KL : ¬ (max lx.natAbs ly.natAbs < 2) := by
    have := c.kings_dist_ge_two .sente; simp only [Player.opponent] at this; dsimp [lx, ly, L, K]; omega
  have hL := hcheck lx hlx_m ly hly_m
  simp only [hdist_KL, ↓reduceIte] at hL
  -- (A1, A2) が pPairs に入り、(B1, B2) が qPairs に入ることを示す
  have hP_ok : (relCross lx ly (sx * dS) 0 != 0 && relCross lx ly 0 (sy * dS) != 0 &&
      canResolveNoBishop lx ly 0 0 (sx * dS) 0 1 &&
      canResolveNoBishop lx ly 0 0 0 (sy * dS) 1 &&
      !relBetClosed (sx * dS) 0 0 (sy * dS) lx ly) = true := by
    have hcr1 : relCross lx ly (sx * dS) 0 ≠ 0 := by
      have heq : relCross lx ly (sx * dS) 0 =
          relCross lx ly ((A1.file.val : Int) - K.file.val) ((A1.rank.val : Int) - K.rank.val) := by
        rw [hA1_coords.1, hA1_coords.2]
      rw [heq]
      have := c.cross_A_ne_zero (A := .sente) (c.disc_not_on_king_line hgP12 (c.nonStaring_move_endpoints_movable hmP12 hgP12 hnsP1).1)
      simp only [Player.opponent] at this
      dsimp [relCross, lx, ly, L, K] at this ⊢; exact this
    have hcr2 : relCross lx ly 0 (sy * dS) ≠ 0 := by
      have heq : relCross lx ly 0 (sy * dS) =
          relCross lx ly ((A2.file.val : Int) - K.file.val) ((A2.rank.val : Int) - K.rank.val) := by
        rw [hA2_coords.1, hA2_coords.2]
      rw [heq]
      have := c.cross_A_ne_zero (A := .sente) (c.disc_not_on_king_line hgP21 (c.nonStaring_move_endpoints_movable hmP21 hgP21 hnsP2).1)
      simp only [Player.opponent] at this
      dsimp [relCross, lx, ly, L, K] at this ⊢; exact this
    have hres1 : canResolveNoBishop lx ly 0 0 (sx * dS) 0 1 = true := by
      have heq : canResolveNoBishop lx ly 0 0 (sx * dS) 0 1 =
          canResolveNoBishop lx ly 0 0 ((A1.file.val : Int) - K.file.val) ((A1.rank.val : Int) - K.rank.val) 1 := by
        rw [hA1_coords.1, hA1_coords.2]
      rw [heq]
      have htr : (c.pos iP21).turn = .sente := by
        obtain ⟨mp0, h1, h2, _, _, _⟩ := c.move_legal_info hmP21
        rw [hgP21] at h1; have := Option.some.inj h1; subst this; rw [hpPo] at h2; exact h2.symm
      simpa [htr, lx, ly, L, K] using c.resolve_satisfies_canResolveNoBishop (i := iP21) (t := A1) (by simp [moveDest, hmP21])
    have hres2 : canResolveNoBishop lx ly 0 0 0 (sy * dS) 1 = true := by
      have heq : canResolveNoBishop lx ly 0 0 0 (sy * dS) 1 =
          canResolveNoBishop lx ly 0 0 ((A2.file.val : Int) - K.file.val) ((A2.rank.val : Int) - K.rank.val) 1 := by
        rw [hA2_coords.1, hA2_coords.2]
      rw [heq]
      have htr : (c.pos iP12).turn = .sente := by
        obtain ⟨mp0, h1, h2, _, _, _⟩ := c.move_legal_info hmP12
        rw [hgP12] at h1; have := Option.some.inj h1; subst this; rw [hpPo] at h2; exact h2.symm
      simpa [htr, lx, ly, L, K] using c.resolve_satisfies_canResolveNoBishop (i := iP12) (t := A2) (by simp [moveDest, hmP12])
    have hnbet_L : relBetClosed (sx * dS) 0 0 (sy * dS) lx ly = false := by
      have heq : relBetClosed (sx * dS) 0 0 (sy * dS) lx ly =
          relBetClosed ((A1.file.val : Int) - K.file.val) ((A1.rank.val : Int) - K.rank.val)
                       ((A2.file.val : Int) - K.file.val) ((A2.rank.val : Int) - K.rank.val) lx ly := by
        rw [hA1_coords.1, hA1_coords.2, hA2_coords.1, hA2_coords.2]
      rw [heq]
      unfold relBetClosed
      obtain ⟨kp, hgk, hok, _⟩ := c.kingOf_get iP12 .sente
      obtain ⟨mp0, h1, h2, _, hcap, hatt⟩ := c.move_legal_info hmP12
      rw [hgP12] at h1; have := Option.some.inj h1; subst this
      have htr : (c.pos iP12).turn = .sente := by rw [← h2, hpPo]
      have hL_ne_A1 : L ≠ A1 := by
        intro heq; exact c.king_never_moves iP12 hmP12 (by rw [htr]; exact heq.symm)
      have hL_ne_A2 : L ≠ A2 := by
        intro heq; dsimp only [L] at heq; rw [heq] at hgk
        have hc := hcap kp hgk; rw [htr, hok] at hc; cases hc
      have hne1 : (lx == (A1.file.val : Int) - K.file.val && ly == (A1.rank.val : Int) - K.rank.val) = false := by
        have := square_ne_iff.mp hL_ne_A1; dsimp [lx, ly]; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hne2 : (lx == (A2.file.val : Int) - K.file.val && ly == (A2.rank.val : Int) - K.rank.val) = false := by
        have := square_ne_iff.mp hL_ne_A2; dsimp [lx, ly]; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hnb : relBet ((A1.file.val : Int) - K.file.val) ((A1.rank.val : Int) - K.rank.val)
                        ((A2.file.val : Int) - K.file.val) ((A2.rank.val : Int) - K.rank.val) lx ly = false := by
        dsimp only [lx, ly]; rw [relBet_shift]
        cases hb : relBet A1.file.val A1.rank.val A2.file.val A2.rank.val L.file.val L.rank.val with
        | false => rfl
        | true =>
          exfalso
          have hbt : betweenOpen A1 A2 L := by
            unfold relBet at hb; dsimp only at hb
            split at hb
            · cases hb
            · rename_i hcond
              simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
              rw [List.any_eq_true] at hb
              obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
              have hray : (A2.file.val : Int) - A1.file.val = 0 ∨ (A2.rank.val : Int) - A1.rank.val = 0 ∨
                  ((A2.file.val : Int) - A1.file.val).natAbs = ((A2.rank.val : Int) - A1.rank.val).natAbs := by
                have := hcond.2
                by_cases h1 : (A2.file.val : Int) - A1.file.val = 0
                · exact Or.inl h1
                · by_cases h2 : (A2.rank.val : Int) - A1.rank.val = 0
                  · exact Or.inr (Or.inl h2)
                  · by_cases h3 : ((A2.file.val : Int) - A1.file.val).natAbs = ((A2.rank.val : Int) - A1.rank.val).natAbs
                    · exact Or.inr (Or.inr h3)
                    · exfalso; apply this; simp [h1, h2, h3]
              exact ⟨hray, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
          have hatt := (c.move_legal_info hmP12).choose_spec.2.2.2.2
          have hnotK := not_unprom_knight_of_betweenOpen hatt hbt
          have hnone := pieceAttacks_clear_of_ge_two hatt hnotK L hbt
          rw [hgk] at hnone; cases hnone
      simp [hne1, hne2, hnb]
    simp [hcr1, hcr2, hres1, hres2, hnbet_L]
  have hQ_ok : (relCross lx ly (lx + tx * dG) ly != 0 && relCross lx ly lx (ly + ty * dG) != 0 &&
      canResolveNoBishop 0 0 lx ly (lx + tx * dG) ly (-1) &&
      canResolveNoBishop 0 0 lx ly lx (ly + ty * dG) (-1) &&
      !relBetClosed (lx + tx * dG) ly lx (ly + ty * dG) 0 0) = true := by
    have hcr1 : relCross lx ly (lx + tx * dG) ly ≠ 0 := by
      have heq : relCross lx ly (lx + tx * dG) ly =
          relCross lx ly ((B1.file.val : Int) - K.file.val) ((B1.rank.val : Int) - K.rank.val) := by
        rw [hB1_coords.1, hB1_coords.2]
      rw [heq]
      have := c.cross_A_ne_zero (A := .sente) (c.disc_not_on_king_line hgQ12 (c.nonStaring_move_endpoints_movable hmQ12 hgQ12 hnsQ1).1)
      simp only [Player.opponent] at this
      dsimp [relCross, lx, ly, L, K] at this ⊢; exact this
    have hcr2 : relCross lx ly lx (ly + ty * dG) ≠ 0 := by
      have heq : relCross lx ly lx (ly + ty * dG) =
          relCross lx ly ((B2.file.val : Int) - K.file.val) ((B2.rank.val : Int) - K.rank.val) := by
        rw [hB2_coords.1, hB2_coords.2]
      rw [heq]
      have := c.cross_A_ne_zero (A := .sente) (c.disc_not_on_king_line hgQ21 (c.nonStaring_move_endpoints_movable hmQ21 hgQ21 hnsQ2).1)
      simp only [Player.opponent] at this
      dsimp [relCross, lx, ly, L, K] at this ⊢; exact this
    have hres1 : canResolveNoBishop 0 0 lx ly (lx + tx * dG) ly (-1) = true := by
      have heq : canResolveNoBishop 0 0 lx ly (lx + tx * dG) ly (-1) =
          canResolveNoBishop 0 0 lx ly ((B1.file.val : Int) - K.file.val) ((B1.rank.val : Int) - K.rank.val) (-1) := by
        rw [hB1_coords.1, hB1_coords.2]
      rw [heq]
      have htr : (c.pos iQ21).turn = .gote := by
        obtain ⟨mp0, h1, h2, _, _, _⟩ := c.move_legal_info hmQ21
        rw [hgQ21] at h1; have := Option.some.inj h1; subst this; rw [hpQo] at h2; exact h2.symm
      simpa [htr, lx, ly, L, K] using c.resolve_satisfies_canResolveNoBishop (i := iQ21) (t := B1) (by simp [moveDest, hmQ21])
    have hres2 : canResolveNoBishop 0 0 lx ly lx (ly + ty * dG) (-1) = true := by
      have heq : canResolveNoBishop 0 0 lx ly lx (ly + ty * dG) (-1) =
          canResolveNoBishop 0 0 lx ly ((B2.file.val : Int) - K.file.val) ((B2.rank.val : Int) - K.rank.val) (-1) := by
        rw [hB2_coords.1, hB2_coords.2]
      rw [heq]
      have htr : (c.pos iQ12).turn = .gote := by
        obtain ⟨mp0, h1, h2, _, _, _⟩ := c.move_legal_info hmQ12
        rw [hgQ12] at h1; have := Option.some.inj h1; subst this; rw [hpQo] at h2; exact h2.symm
      simpa [htr, lx, ly, L, K] using c.resolve_satisfies_canResolveNoBishop (i := iQ12) (t := B2) (by simp [moveDest, hmQ12])
    have hnbet_K : relBetClosed (lx + tx * dG) ly lx (ly + ty * dG) 0 0 = false := by
      have heq : relBetClosed (lx + tx * dG) ly lx (ly + ty * dG) 0 0 =
          relBetClosed ((B1.file.val : Int) - K.file.val) ((B1.rank.val : Int) - K.rank.val)
                       ((B2.file.val : Int) - K.file.val) ((B2.rank.val : Int) - K.rank.val) 0 0 := by
        rw [hB1_coords.1, hB1_coords.2, hB2_coords.1, hB2_coords.2]
      rw [heq]
      unfold relBetClosed
      obtain ⟨kp, hgk, hok, _⟩ := c.kingOf_get iQ12 .gote
      obtain ⟨mp0, h1, h2, _, hcap, hatt⟩ := c.move_legal_info hmQ12
      rw [hgQ12] at h1; have := Option.some.inj h1; subst this
      have htr : (c.pos iQ12).turn = .gote := by rw [← h2, hpQo]
      have hK_ne_B1 : K ≠ B1 := by
        intro heq; exact c.king_never_moves iQ12 hmQ12 (by rw [htr]; exact heq.symm)
      have hK_ne_B2 : K ≠ B2 := by
        intro heq; dsimp only [K] at heq; rw [heq] at hgk
        have hc := hcap kp hgk; rw [htr, hok] at hc; cases hc
      have hne1 : ((0 : Int) == (B1.file.val : Int) - K.file.val && (0 : Int) == (B1.rank.val : Int) - K.rank.val) = false := by
        have := square_ne_iff.mp hK_ne_B1; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hne2 : ((0 : Int) == (B2.file.val : Int) - K.file.val && (0 : Int) == (B2.rank.val : Int) - K.rank.val) = false := by
        have := square_ne_iff.mp hK_ne_B2; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hnb : relBet ((B1.file.val : Int) - K.file.val) ((B1.rank.val : Int) - K.rank.val)
                        ((B2.file.val : Int) - K.file.val) ((B2.rank.val : Int) - K.rank.val) 0 0 = false := by
        rw [relBet_shift_zero_r]
        cases hb : relBet B1.file.val B1.rank.val B2.file.val B2.rank.val K.file.val K.rank.val with
        | false => rfl
        | true =>
          exfalso
          have hbt : betweenOpen B1 B2 K := by
            unfold relBet at hb; dsimp only at hb
            split at hb
            · cases hb
            · rename_i hcond
              simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hcond
              rw [List.any_eq_true] at hb
              obtain ⟨m, hm_mem, hm_pred⟩ := hb; rw [List.mem_range] at hm_mem
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm_pred
              have hray : (B2.file.val : Int) - B1.file.val = 0 ∨ (B2.rank.val : Int) - B1.rank.val = 0 ∨
                  ((B2.file.val : Int) - B1.file.val).natAbs = ((B2.rank.val : Int) - B1.rank.val).natAbs := by
                have := hcond.2
                by_cases h1 : (B2.file.val : Int) - B1.file.val = 0
                · exact Or.inl h1
                · by_cases h2 : (B2.rank.val : Int) - B1.rank.val = 0
                  · exact Or.inr (Or.inl h2)
                  · by_cases h3 : ((B2.file.val : Int) - B1.file.val).natAbs = ((B2.rank.val : Int) - B1.rank.val).natAbs
                    · exact Or.inr (Or.inr h3)
                    · exfalso; apply this; simp [h1, h2, h3]
              exact ⟨hray, m, hm_pred.1.1, hm_mem, hm_pred.1.2.symm, hm_pred.2.symm⟩
          have hatt := (c.move_legal_info hmQ12).choose_spec.2.2.2.2
          have hnotK := not_unprom_knight_of_betweenOpen hatt hbt
          have hnone := pieceAttacks_clear_of_ge_two hatt hnotK K hbt
          rw [hgk] at hnone; cases hnone
      simp [hne1, hne2, hnb]
    simp [hcr1, hcr2, hres1, hres2, hnbet_K]
  -- (sx * dS, 0, 0, sy * dS) ∈ pPairs かつ (lx + tx * dG, ly, lx, ly + ty * dG) ∈ qPairs
  have hdS_m : dS ∈ range17pos := mem_range17pos (by dsimp [dS]; omega) (by dsimp [dS]; omega)
  have hdG_m : dG ∈ range17pos := mem_range17pos (by dsimp [dG]; omega) (by dsimp [dG]; omega)
  have hsx_m : sx ∈ ([-1, 1] : List Int) := by
    have : sx = -1 ∨ sx = 1 := by
      dsimp only [sx]; rcases signInt_cases ((A1.file.val : Int) - K.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h0, _⟩
      · right; exact h
      · left; exact h
      · exfalso; have h1 := hradP.1; simp only [Player.opponent] at hA1_r h1; dsimp only [K] at h0; omega
    rcases this with h | h <;> simp [h]
  have hsy_m : sy ∈ ([-1, 1] : List Int) := by
    have : sy = -1 ∨ sy = 1 := by
      dsimp only [sy]; rcases signInt_cases ((A2.rank.val : Int) - K.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h0, _⟩
      · right; exact h
      · left; exact h
      · exfalso; have h1 := hradP.1; have h2 := hradP.2.2.1; simp only [Player.opponent] at hA2_f h1 h2; dsimp only [K] at h0; omega
    rcases this with h | h <;> simp [h]
  have htx_m : tx ∈ ([-1, 1] : List Int) := by
    have : tx = -1 ∨ tx = 1 := by
      dsimp only [tx]; rcases signInt_cases ((B1.file.val : Int) - L.file.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h0, _⟩
      · right; exact h
      · left; exact h
      · exfalso; have h1 := hradQ.1; simp only [Player.opponent] at hB1_r h1; dsimp only [L] at h0; omega
    rcases this with h | h <;> simp [h]
  have hty_m : ty ∈ ([-1, 1] : List Int) := by
    have : ty = -1 ∨ ty = 1 := by
      dsimp only [ty]; rcases signInt_cases ((B2.rank.val : Int) - L.rank.val) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h0, _⟩
      · right; exact h
      · left; exact h
      · exfalso; have h1 := hradQ.1; have h2 := hradQ.2.2.1; simp only [Player.opponent] at hB2_f h1 h2; dsimp only [L] at h0; omega
    rcases this with h | h <;> simp [h]
  let pPairs : List (Int × Int × Int × Int) :=
    range17pos.flatMap fun dS' =>
      ([-1, 1] : List Int).flatMap fun sx' =>
        ([-1, 1] : List Int).filterMap fun sy' =>
          let a1x := sx' * dS'; let a1y := (0 : Int)
          let a2x := (0 : Int); let a2y := sy' * dS'
          if relCross lx ly a1x a1y != 0 && relCross lx ly a2x a2y != 0 &&
             canResolveNoBishop lx ly 0 0 a1x a1y 1 &&
             canResolveNoBishop lx ly 0 0 a2x a2y 1 &&
             !relBetClosed a1x a1y a2x a2y lx ly then
            some (a1x, a1y, a2x, a2y)
          else none
  let qPairs : List (Int × Int × Int × Int) :=
    range17pos.flatMap fun dG' =>
      ([-1, 1] : List Int).flatMap fun tx' =>
        ([-1, 1] : List Int).filterMap fun ty' =>
          let b1x := lx + tx' * dG'; let b1y := ly
          let b2x := lx; let b2y := ly + ty' * dG'
          if relCross lx ly b1x b1y != 0 && relCross lx ly b2x b2y != 0 &&
             canResolveNoBishop 0 0 lx ly b1x b1y (-1) &&
             canResolveNoBishop 0 0 lx ly b2x b2y (-1) &&
             !relBetClosed b1x b1y b2x b2y 0 0 then
            some (b1x, b1y, b2x, b2y)
          else none
  have hP_mem : (sx * dS, (0 : Int), (0 : Int), sy * dS) ∈ pPairs := by
    dsimp only [pPairs]
    rw [List.mem_flatMap]; refine ⟨dS, hdS_m, ?_⟩
    rw [List.mem_flatMap]; refine ⟨sx, hsx_m, ?_⟩
    rw [List.mem_filterMap]; refine ⟨sy, hsy_m, ?_⟩
    rw [hP_ok]; rfl
  have hQ_mem : (lx + tx * dG, ly, lx, ly + ty * dG) ∈ qPairs := by
    dsimp only [qPairs]
    rw [List.mem_flatMap]; refine ⟨dG, hdG_m, ?_⟩
    rw [List.mem_flatMap]; refine ⟨tx, htx_m, ?_⟩
    rw [List.mem_filterMap]; refine ⟨ty, hty_m, ?_⟩
    rw [hQ_ok]; rfl
  have hP_nempty : pPairs.isEmpty = false := by
    cases h : pPairs with
    | nil => rw [h] at hP_mem; cases hP_mem
    | cons _ _ => rfl
  change (if pPairs.isEmpty then true else _) = true at hL
  rw [hP_nempty] at hL; simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hL
  have hcontra := hL (sx * dS, 0, 0, sy * dS) hP_mem (lx + tx * dG, ly, lx, ly + ty * dG) hQ_mem H hH_mem
  dsimp only at hcontra
  -- 4つの条件 okP12, okP21, okQ12, okQ21 がすべて true であることを示し hcontra と矛盾！
  have hokP12 :
      ((validPMove lx ly (sx * dS) 0 0 (sy * dS) (lx + tx * dG) ly &&
        (if relCross lx ly (sx * dS) 0 > 0 then 1 else 0) + (if relCross lx ly 0 (sy * dS) > 0 then 1 else 0) +
        (if relCross lx ly (lx + tx * dG) ly > 0 then 1 else 0) == H) ||
       (validPMove lx ly (sx * dS) 0 0 (sy * dS) lx (ly + ty * dG) &&
        (if relCross lx ly (sx * dS) 0 > 0 then 1 else 0) + (if relCross lx ly 0 (sy * dS) > 0 then 1 else 0) +
        (if relCross lx ly lx (ly + ty * dG) > 0 then 1 else 0) == H)) = true := by
    rw [Bool.or_eq_true]
    rcases hallQ iP12 with hB | hB
    · left; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [hB, hA1_coords.1, hA1_coords.2, hA2_coords.1, hA2_coords.2, hB1_coords.1, hB1_coords.2] at hvP12 hHP12
      exact ⟨hvP12, hHP12.symm⟩
    · right; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [hB, hA1_coords.1, hA1_coords.2, hA2_coords.1, hA2_coords.2, hB2_coords.1, hB2_coords.2] at hvP12 hHP12
      exact ⟨hvP12, hHP12.symm⟩
  have hokP21 :
      ((validPMove lx ly 0 (sy * dS) (sx * dS) 0 (lx + tx * dG) ly &&
        (if relCross lx ly (sx * dS) 0 > 0 then 1 else 0) + (if relCross lx ly 0 (sy * dS) > 0 then 1 else 0) +
        (if relCross lx ly (lx + tx * dG) ly > 0 then 1 else 0) == H) ||
       (validPMove lx ly 0 (sy * dS) (sx * dS) 0 lx (ly + ty * dG) &&
        (if relCross lx ly (sx * dS) 0 > 0 then 1 else 0) + (if relCross lx ly 0 (sy * dS) > 0 then 1 else 0) +
        (if relCross lx ly lx (ly + ty * dG) > 0 then 1 else 0) == H)) = true := by
    rw [Bool.or_eq_true]
    rcases hallQ iP21 with hB | hB
    · left; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [hB, hA1_coords.1, hA1_coords.2, hA2_coords.1, hA2_coords.2, hB1_coords.1, hB1_coords.2] at hvP21 hHP21
      exact ⟨hvP21, by omega⟩
    · right; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [hB, hA1_coords.1, hA1_coords.2, hA2_coords.1, hA2_coords.2, hB2_coords.1, hB2_coords.2] at hvP21 hHP21
      exact ⟨hvP21, by omega⟩
  have hokQ12 :
      ((validQMove lx ly (lx + tx * dG) ly lx (ly + ty * dG) (sx * dS) 0 &&
        (if relCross lx ly (lx + tx * dG) ly > 0 then 1 else 0) + (if relCross lx ly lx (ly + ty * dG) > 0 then 1 else 0) +
        (if relCross lx ly (sx * dS) 0 > 0 then 1 else 0) == H) ||
       (validQMove lx ly (lx + tx * dG) ly lx (ly + ty * dG) 0 (sy * dS) &&
        (if relCross lx ly (lx + tx * dG) ly > 0 then 1 else 0) + (if relCross lx ly lx (ly + ty * dG) > 0 then 1 else 0) +
        (if relCross lx ly 0 (sy * dS) > 0 then 1 else 0) == H)) = true := by
    rw [Bool.or_eq_true]
    rcases hallP iQ12 with hA | hA
    · left; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [hA, hA1_coords.1, hA1_coords.2, hB1_coords.1, hB1_coords.2, hB2_coords.1, hB2_coords.2] at hvQ12 hHQ12
      exact ⟨hvQ12, by omega⟩
    · right; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [hA, hA2_coords.1, hA2_coords.2, hB1_coords.1, hB1_coords.2, hB2_coords.1, hB2_coords.2] at hvQ12 hHQ12
      exact ⟨hvQ12, by omega⟩
  have hokQ21 :
      ((validQMove lx ly lx (ly + ty * dG) (lx + tx * dG) ly (sx * dS) 0 &&
        (if relCross lx ly (lx + tx * dG) ly > 0 then 1 else 0) + (if relCross lx ly lx (ly + ty * dG) > 0 then 1 else 0) +
        (if relCross lx ly (sx * dS) 0 > 0 then 1 else 0) == H) ||
       (validQMove lx ly lx (ly + ty * dG) (lx + tx * dG) ly 0 (sy * dS) &&
        (if relCross lx ly (lx + tx * dG) ly > 0 then 1 else 0) + (if relCross lx ly lx (ly + ty * dG) > 0 then 1 else 0) +
        (if relCross lx ly 0 (sy * dS) > 0 then 1 else 0) == H)) = true := by
    rw [Bool.or_eq_true]
    rcases hallP iQ21 with hA | hA
    · left; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [hA, hA1_coords.1, hA1_coords.2, hB1_coords.1, hB1_coords.2, hB2_coords.1, hB2_coords.2] at hvQ21 hHQ21
      exact ⟨hvQ21, by omega⟩
    · right; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [hA, hA2_coords.1, hA2_coords.2, hB1_coords.1, hB1_coords.2, hB2_coords.1, hB2_coords.2] at hvQ21 hHQ21
      exact ⟨hvQ21, by omega⟩
  rw [hokP12, hokP21, hokQ12, hokQ21] at hcontra
  cases hcontra

end MutualCheckCycle
end MutualCheck
