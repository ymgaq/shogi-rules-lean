import RuleAnalysis.Priority

/-!
該当条文の数ではなく、勝敗・引き分けに関する両立可能性を調べる。
反則・通常千日手・500手ルール（延長を含む）を対象とする。
通常千日手と他の反則の優先順位は仮定せず、第8条第1項・第8項の文面どおりに独立に判定する。
-/
open ShogiRules
namespace RuleAnalysis

inductive Result where
  | senteWin
  | goteWin
  | draw
  deriving DecidableEq, Repr

def ambiguous (c : Result → Prop) : Prop :=
  ∃ x y, c x ∧ c y ∧ x ≠ y

def win : Player → Result
  | .sente => .senteWin
  | .gote => .goteWin

def payoff (r : Result) : Player → Int
  | .sente => match r with
    | .senteWin => 1
    | .goteWin => -1
    | .draw => 0
  | .gote => match r with
    | .senteWin => -1
    | .goteWin => 1
    | .draw => 0

theorem zero_sum (r : Result) : payoff r .sente + payoff r .gote = 0 := by
  cases r <;> decide

-- すべての候補を同時に満たす（s, -s）が存在しないことと結果が複数あることは同値。
def compatible (c : Result → Prop) : Prop :=
  ∃ s : Int, ∀ r, c r → payoff r .sente = s ∧ payoff r .gote = -s

theorem incompatible_iff (c : Result → Prop) : ¬compatible c ↔ ambiguous c := by
  constructor
  · intro h
    by_cases any : ∃ x, c x
    · obtain ⟨x, hx⟩ := any
      by_cases other : ∃ y, c y ∧ x ≠ y
      · obtain ⟨y, hy, ne⟩ := other
        exact ⟨x, y, hx, hy, ne⟩
      · apply False.elim
        apply h
        refine ⟨payoff x .sente, fun r hr => ?_⟩
        have same : x = r := Classical.byContradiction fun ne => other ⟨r, hr, ne⟩
        subst r
        cases x <;> decide
    · exact (h ⟨0, fun r hr => (any ⟨r, hr⟩).elim⟩).elim
  · rintro ⟨x, y, hx, hy, ne⟩ ⟨s, hs⟩
    have eq := (hs x hx).1.trans (hs y hy).1.symm
    cases x <;> cases y <;> simp_all [payoff]

-- 投影の前は千日手と持将棋を区別しておく。
def asResult : Ruling → Result
  | .loss p => win p.opponent
  | .sennichite | .jishogi => .draw

def results (c : Ruling → Prop) (r : Result) : Prop :=
  ∃ x, c x ∧ asResult x = r

theorem result_cases (c : Ruling → Prop) :
    ambiguous (results c) ↔
      (c (.loss .sente) ∧ c (.loss .gote)) ∨
      ((c (.loss .sente) ∨ c (.loss .gote)) ∧ (c .sennichite ∨ c .jishogi)) := by
  constructor
  · rintro ⟨_, _, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ne⟩
    cases x <;> cases y <;> simp [asResult] at * <;> grind [Player, win]
  · rintro (⟨hs, hg⟩ | ⟨hs | hg, hn | hl⟩)
    · exact ⟨_, _, ⟨_, hs, rfl⟩, ⟨_, hg, rfl⟩, by decide⟩
    · exact ⟨_, _, ⟨_, hs, rfl⟩, ⟨_, hn, rfl⟩, by decide⟩
    · exact ⟨_, _, ⟨_, hs, rfl⟩, ⟨_, hl, rfl⟩, by decide⟩
    · exact ⟨_, _, ⟨_, hg, rfl⟩, ⟨_, hn, rfl⟩, by decide⟩
    · exact ⟨_, _, ⟨_, hg, rfl⟩, ⟨_, hl, rfl⟩, by decide⟩

abbrev boardRules (oh : OffsetHistory) (t : Nat) := applies defaultCfg oh t

-- 連続王手が双方について成立するケースも、この定理では除かない。
theorem board_iff (oh : OffsetHistory) (t : Nat) :
    ambiguous (results (boardRules oh t)) ↔
      let s := lost defaultCfg oh.history t .sente
      let g := lost defaultCfg oh.history t .gote
      (s ∧ g) ∨ ((s ∨ g) ∧ (ordinary defaultCfg oh.history t ∨ limit oh t)) :=
  result_cases (boardRules oh t)

-- 対象は手番どおりの移動と駒打ち。
inductive Event where
  | move (oh : OffsetHistory) (t : Nat) (mover : Player)
  | outside

def eventAt (oh : OffsetHistory) : Nat → Event
  | 0 => .outside
  | k+1 =>
    match oh.history.posAt k, oh.history.stepAt (k+1) with
    | some p, some s =>
      if s.actor != p.turn then .outside
      else match s.action with
        | .play _ => .move oh (k+1) p.turn
        | _ => .outside
    | _, _ => .outside

def Event.raw : Event → Result → Prop
  | .move oh t _ => results (boardRules oh t)
  | .outside => fun _ => False

def Event.judge : Event → Option Result
  | .move oh t mover => (pick mover (boardRules oh t)).map asResult
  | .outside => none

def Event.overlap : Event → Prop
  | .move oh t _ => conflict defaultCfg oh t
  | .outside => False

theorem event_iff (e : Event) : ambiguous e.raw ↔ e.overlap := by
  cases e with
  | move oh t _ => exact board_iff oh t
  | outside => simp [ambiguous, Event.raw, Event.overlap]

-- 500手目に相手玉への王手にならない反則手を指せば、反則の種類によらず反則負けと持将棋が同時に成立する。
theorem foul500_conflict (oh : OffsetHistory) (k : Nat) (p : Position) (m : RawMove)
    (h500 : oh.plyAt (k + 1) = 500)
    (hp : oh.history.posAt k = some p)
    (hs : oh.history.stepAt (k + 1) = some ⟨p.turn, .play m⟩)
    (hillegal : isBasicLegal p m = false)
    (hnoCheck : inCheck (applyRawMove p p.turn m) p.turn.opponent = false) :
    losesByFoulAt defaultCfg oh.history (k + 1) p.turn .illegalMove = true ∧
    is500MoveJishogiAt oh (k + 1) = true ∧
    ambiguous (results (boardRules oh (k + 1))) := by
  have hnext : oh.history.posAt (k + 1) = some (applyRawMove p p.turn m) :=
    next_in_list (p := oh.history.initial) (q := p) (s := ⟨p.turn, .play m⟩)
      (xs := oh.history.steps) (k := k) hp hs
  have hturn : (applyRawMove p p.turn m).turn = p.turn.opponent := by
    unfold applyRawMove
    split <;> try rfl
    split <;> rfl
  have hfoul : losesByFoulAt defaultCfg oh.history (k + 1) p.turn .illegalMove = true := by
    simp [losesByFoulAt, hp, hs, hillegal]
  have hlim : is500MoveJishogiAt oh (k + 1) = true := by
    simp [is500MoveJishogiAt, History.isTurnRespectingPlayAt, jsaMoveLimit, h500, hp, hs, hnext,
      hturn, hnoCheck]
  refine ⟨hfoul, hlim, ?_⟩
  rw [board_iff]
  right
  refine ⟨?_, Or.inr hlim⟩
  have hlost : lost defaultCfg oh.history (k + 1) p.turn := by
    rw [lost_iff defaultCfg oh.history k p m p.turn hp hs]
    exact Or.inl ⟨rfl, Or.inl hillegal⟩
  cases ht : p.turn <;> simp_all

-- 同一局面4回目に、連続王手が成立しない状態で基礎反則手を指せば、通常の千日手と反則負けが同時に成立する。
theorem sennichite_foul_conflict (oh : OffsetHistory) (k : Nat) (p : Position) (m : RawMove)
    (hp : oh.history.posAt k = some p)
    (hs : oh.history.stepAt (k + 1) = some ⟨p.turn, .play m⟩)
    (hfour : oh.history.isFourfoldAt (k + 1) = true)
    (hnpS : oh.history.isPerpetualCheckByAt (k + 1) .sente = false)
    (hnpG : oh.history.isPerpetualCheckByAt (k + 1) .gote = false)
    (hillegal : isBasicLegal p m = false) :
    losesByFoulAt defaultCfg oh.history (k + 1) p.turn .illegalMove = true ∧
    isOrdinarySennichiteAt defaultCfg oh.history (k + 1) = true ∧
    ambiguous (results (boardRules oh (k + 1))) := by
  have hfoul : losesByFoulAt defaultCfg oh.history (k + 1) p.turn .illegalMove = true := by
    simp [losesByFoulAt, hp, hs, hillegal]
  have hord : isOrdinarySennichiteAt defaultCfg oh.history (k + 1) = true := by
    simp [isOrdinarySennichiteAt, History.isTurnRespectingPlayAt, hfour, hp, hs, hnpS, hnpG]
  refine ⟨hfoul, hord, ?_⟩
  rw [board_iff]
  right
  refine ⟨?_, Or.inl hord⟩
  have hlost : lost defaultCfg oh.history (k + 1) p.turn := by
    rw [lost_iff defaultCfg oh.history k p m p.turn hp hs]
    exact Or.inl ⟨rfl, Or.inl hillegal⟩
  cases ht : p.turn <;> simp_all

-- 盤上の着手で、初期局面が妥当であり直前まで基礎合法手なら、結果の競合は5通りに限られる。
theorem move_causes (oh : OffsetHistory) (k : Nat) (p : Position) (m : RawMove)
    (hp : oh.history.posAt k = some p)
    (hs : oh.history.stepAt (k+1) = some ⟨p.turn, .play m⟩)
    (hlegal : oh.history.allStepsBasicLegalInRange 0 k = true)
    (hvalid : MutualCheck.ValidPos oh.history.initial)
    (hnoOpp : inCheck oh.history.initial oh.history.initial.turn.opponent = false) :
    ambiguous (eventAt oh (k+1)).raw ↔ five defaultCfg oh (k+1) p.turn := by
  rw [event_iff]
  simpa only [eventAt, hp, hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Event.overlap] using five_iff oh k p m hp hs hlegal hvalid hnoOpp

theorem judge_sound {e : Event} {r : Result} (h : e.judge = some r) : e.raw r := by
  cases e with
  | outside => contradiction
  | move oh t mover =>
    simp only [Event.judge, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, eq⟩ := h
    exact ⟨x, (pick_sound hx).1, eq⟩

theorem judge_none (e : Event) : e.judge = none ↔ ¬∃ r, e.raw r := by
  constructor
  · rintro h ⟨r, hr⟩
    cases e with
    | outside => exact hr
    | move oh t mover =>
      obtain ⟨x, hx, _⟩ := hr
      simp only [Event.judge, Option.map_eq_none_iff] at h
      exact (pick_none_iff.mp h) ⟨x, hx⟩
  · intro h
    cases he : e.judge with
    | none => rfl
    | some r => exact (h ⟨r, judge_sound he⟩).elim

-- 最も早く候補が生じた時点だけを考える。該当する規定がない限り対局は続く。
def live (oh : OffsetHistory) (t : Nat) : Prop :=
  ∀ j, j < t → ¬∃ r, (eventAt oh j).raw r

def original (oh : OffsetHistory) (r : Result) : Prop :=
  ∃ t, live oh t ∧ (eventAt oh t).raw r

def revised (oh : OffsetHistory) (r : Result) : Prop :=
  ∃ t, (∀ j, j < t → (eventAt oh j).judge = none) ∧
    (eventAt oh t).judge = some r

theorem same_time {oh : OffsetHistory} {i j : Nat} {r s : Result}
    (li : live oh i) (ri : (eventAt oh i).raw r)
    (lj : live oh j) (rj : (eventAt oh j).raw s) : i = j := by
  have hi : ¬i < j := fun h => lj i h ⟨r, ri⟩
  have hj : ¬j < i := fun h => li j h ⟨s, rj⟩
  omega

theorem original_iff (oh : OffsetHistory) :
    ambiguous (original oh) ↔ ∃ t, live oh t ∧ (eventAt oh t).overlap := by
  constructor
  · rintro ⟨x, y, ⟨i, li, hx⟩, ⟨j, lj, hy⟩, ne⟩
    obtain rfl := same_time li hx lj hy
    exact ⟨i, li, (event_iff _).mp ⟨x, y, hx, hy, ne⟩⟩
  · rintro ⟨t, lt, h⟩
    obtain ⟨x, y, hx, hy, ne⟩ := (event_iff _).mpr h
    exact ⟨x, y, ⟨t, lt, hx⟩, ⟨t, lt, hy⟩, ne⟩

-- 時点 `t` より前のすべてのステップが手番どおりの盤上の着手であること。
def playBefore (h : History) (t : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < t → ∃ q m, h.posAt (j - 1) = some q ∧ h.stepAt j = some ⟨q.turn, .play m⟩

private theorem live_allStepsBasicLegal {oh : OffsetHistory} {k : Nat}
    (hlive : live oh (k + 1)) (hplay : playBefore oh.history (k + 1)) :
    oh.history.allStepsBasicLegalInRange 0 k = true := by
  simp only [History.allStepsBasicLegalInRange, Nat.sub_zero, List.all_eq_true, List.mem_map,
    List.mem_range]
  rintro j ⟨i, hi, rfl⟩
  obtain ⟨q, m, hq, hst⟩ := hplay (0 + 1 + i) (by omega) (by omega)
  simp only [hq, hst, beq_self_eq_true, Bool.true_and]
  cases hbl : isBasicLegal q m with
  | true => rfl
  | false =>
    exfalso
    apply hlive (0 + 1 + i) (by omega)
    have hlost : lost defaultCfg oh.history (0 + 1 + i) q.turn := by
      have hq' : oh.history.posAt i = some q := by simpa using hq
      have hst' : oh.history.stepAt (i + 1) = some ⟨q.turn, .play m⟩ := by
        simpa [Nat.add_comm] using hst
      have := (lost_iff defaultCfg oh.history i q m q.turn hq' hst').mpr (Or.inl ⟨rfl, Or.inl hbl⟩)
      simpa [Nat.add_comm] using this
    refine ⟨win q.turn.opponent, ?_⟩
    have hev : eventAt oh (0 + 1 + i) = .move oh (0 + 1 + i) q.turn := by
      have hq' : oh.history.posAt i = some q := by simpa using hq
      have hst' : oh.history.stepAt (i + 1) = some ⟨q.turn, .play m⟩ := by
        simpa [Nat.add_comm] using hst
      have hadd : 0 + 1 + i = i + 1 := by omega
      rw [hadd]
      simp [eventAt, hq', hst']
    rw [hev]
    exact ⟨.loss q.turn, hlost, rfl⟩

-- 一局全体の必要十分条件。判定が出た後に指し継いだ部分には仮定も置かない。
-- 双方連続王手の不可能性定理（`MutualCheck.no_mutual_perpetual_check`）により、
-- 初期局面の妥当性だけで双方連続王手の除外仮定は不要となる。
theorem game_five_iff (oh : OffsetHistory)
    (hvalid : MutualCheck.ValidPos oh.history.initial)
    (hnoOpp : inCheck oh.history.initial oh.history.initial.turn.opponent = false)
    (plays : ∀ t, live oh t → playBefore oh.history t) :
    ambiguous (original oh) ↔
      ∃ k p m, live oh (k+1) ∧
        oh.history.posAt k = some p ∧
        oh.history.stepAt (k+1) = some ⟨p.turn, .play m⟩ ∧
        five defaultCfg oh (k+1) p.turn := by
  rw [original_iff]
  constructor
  · rintro ⟨t, lt, h⟩
    cases t with
    | zero => exact False.elim h
    | succ k =>
      simp only [eventAt] at h
      split at h
      · rename_i p s hp hs
        split at h
        · exact False.elim h
        · rename_i turn
          have eq : s.actor = p.turn := by simpa using turn
          rcases s with ⟨pl, act⟩
          change pl = p.turn at eq
          subst pl
          cases act with
          | play m =>
            have hleg := live_allStepsBasicLegal lt (plays _ lt)
            exact ⟨k, p, m, lt, hp, hs, (five_iff oh k p m hp hs hleg hvalid hnoOpp).mp h⟩
          | _ => exact False.elim h
      · exact False.elim h
  · rintro ⟨k, p, m, lt, hp, hs, h⟩
    have hleg := live_allStepsBasicLegal lt (plays _ lt)
    exact ⟨k+1, lt, (event_iff _).mp ((move_causes oh k p m hp hs hleg hvalid hnoOpp).mpr h)⟩

-- 平手初期局面からの一局全体の必要十分条件（初期局面の妥当性・双方連続王手の仮定なし）。
theorem hirate_game_five_iff (oh : OffsetHistory)
    (hinit : oh.history.initial = MutualCheck.hirateInit)
    (plays : ∀ t, live oh t → playBefore oh.history t) :
    ambiguous (original oh) ↔
      ∃ k p m, live oh (k+1) ∧
        oh.history.posAt k = some p ∧
        oh.history.stepAt (k+1) = some ⟨p.turn, .play m⟩ ∧
        five defaultCfg oh (k+1) p.turn :=
  game_five_iff oh
    (hinit ▸ MutualCheck.hirateInit_valid)
    (hinit ▸ MutualCheck.hirateInit_no_opp_check)
    plays

theorem revised_iff (oh : OffsetHistory) (r : Result) :
    revised oh r ↔ ∃ t, live oh t ∧ (eventAt oh t).judge = some r := by
  simp only [revised, live, judge_none]

theorem preserves (oh : OffsetHistory) {r : Result} (h : revised oh r) : original oh r := by
  obtain ⟨t, ht, hr⟩ := (revised_iff oh r).mp h
  exact ⟨t, ht, judge_sound hr⟩

theorem consistent (oh : OffsetHistory) : ¬ambiguous (revised oh) := by
  rintro ⟨x, y, hx, hy, ne⟩
  obtain ⟨i, li, hi⟩ := (revised_iff oh x).mp hx
  obtain ⟨j, lj, hj⟩ := (revised_iff oh y).mp hy
  obtain rfl := same_time li (judge_sound hi) lj (judge_sound hj)
  exact ne (Option.some.inj (hi.symm.trans hj))

theorem revised_unique (oh : OffsetHistory) (h : ∃ r, original oh r) :
    ∃ r, revised oh r ∧ ∀ s, revised oh s → s = r := by
  obtain ⟨x, t, lt, hx⟩ := h
  cases e : (eventAt oh t).judge with
  | none => exact ((judge_none _).mp e ⟨x, hx⟩).elim
  | some r =>
    have hr := (revised_iff oh r).mpr ⟨t, lt, e⟩
    exact ⟨r, hr, fun s hs => Classical.byContradiction fun ne =>
      consistent oh ⟨s, r, hs, hr, ne⟩⟩

theorem unique_unchanged (oh : OffsetHistory) (h : ¬ambiguous (original oh)) (r : Result) :
    revised oh r ↔ original oh r := by
  refine ⟨preserves oh, fun hr => ?_⟩
  obtain ⟨s, hs, _⟩ := revised_unique oh ⟨r, hr⟩
  have eq : s = r := Classical.byContradiction fun ne => h ⟨s, r, preserves oh hs, hr, ne⟩
  exact eq ▸ hs

theorem revised_compatible (oh : OffsetHistory) : compatible (revised oh) :=
  Classical.byContradiction fun h => consistent oh ((incompatible_iff _).mp h)

-- 対局途中の棋譜は結果なしでよい。どこかで終局条件に達すれば最初の時点が必ず存在する。
theorem reaches_result (oh : OffsetHistory) (t : Nat) (h : ∃ r, (eventAt oh t).raw r) :
    ∃ r, original oh r := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases prior : ∃ j, j < t ∧ ∃ r, (eventAt oh j).raw r
    · obtain ⟨j, hj, h'⟩ := prior
      exact ih j hj h'
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, t, (fun j hj h' => prior ⟨j, hj, h'⟩), hr⟩

theorem final_result (oh : OffsetHistory) (t : Nat) (h : ∃ r, (eventAt oh t).raw r) :
    ∃ r, revised oh r ∧ (∀ s, revised oh s → s = r) ∧
      payoff r .sente + payoff r .gote = 0 := by
  obtain ⟨r, hr, uniq⟩ := revised_unique oh (reaches_result oh t h)
  exact ⟨r, hr, uniq, zero_sum r⟩

end RuleAnalysis
