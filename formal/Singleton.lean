import FirstSmaller

/-!
The exact-count theorem on the discrete count model. Columns 1,...,d
are the actual unit days, not indices of possibly distant occupied dates.
Hits may be truncated to this range after projecting the suffix.
The input word consists of ordinary covers. No priority rule is assumed.
-/

open Priority FirstSmaller
namespace Singleton

abbrev Demand := Nat → Nat → Nat → Prop

def Hit (x : Row) (u v l : Nat) : Prop := ∃ i, u ≤ i ∧ i ≤ v ∧ x i = l

def Good (a : Schedule) (tests : Demand) (x : Row) : Prop :=
  Valid a.law a.d x ∧ ∀ u v l, tests u v l → Hit x u v l

def Between (d : Nat) (x y z : Row) : Prop :=
  ∀ i, i ≤ d → x i ≤ z i ∧ z i ≤ y i

def EqualOn (d : Nat) (x y : Row) : Prop := ∀ i, i ≤ d → x i = y i

/-- The ordinary, unguarded input. A cover has no strictly intermediate
feasible row. Pointwise bands are already contained in the ordinary law. -/
structure Walk (a : Schedule) (c : Row) (tests : Demand) : Prop where
  bounds : ∀ u v l, tests u v l → v ≤ a.d
  capacity : ∀ i x, a.law.gate i x = x + c i
  feasible : ∀ t, t ≤ a.count → Good a tests (a.x t)
  least : ∀ z, Good a tests z → z a.d = a.x 0 a.d → ∀ i, i ≤ a.d → a.x 0 i ≤ z i
  loc : ∀ t, t < a.count → 0 < a.dest t ∧ a.dest t < a.src t ∧ a.src t ≤ a.d
  block : ∀ t i, t < a.count → a.dest t ≤ i → i < a.src t →
    a.x t i + 1 = a.rank t ∧ a.x (t+1) i = a.rank t
  same : ∀ t i, t < a.count → (i < a.dest t ∨ a.src t ≤ i) → a.x (t+1) i = a.x t i
  cover : ∀ t z, t < a.count → Good a tests z → Between a.d (a.x t) (a.x (t+1)) z →
    EqualOn a.d z (a.x t) ∨ EqualOn a.d z (a.x (t+1))
  ord : ∀ i j, a.before i j → i < j ∧ a.rank i ≤ a.rank j
  comp : ∀ i j, i < a.count → j < a.count → ¬ Long a i → Guard a j →
    a.before i j ∨ a.before j i

variable {a : Schedule} {c : Row} {tests : Demand}

theorem step (w : Walk a c tests) (t i : Nat) (ht : t < a.count) :
    a.x (t+1) i = a.x t i ∨
    (a.dest t ≤ i ∧ i < a.src t ∧ a.x t i + 1 = a.rank t ∧ a.x (t+1) i = a.rank t) := by
  by_cases loc : i < a.dest t ∨ a.src t ≤ i
  · exact .inl (w.same _ _ ht loc)
  exact .inr ⟨by omega,by omega,w.block t i ht (by omega) (by omega)⟩

theorem grows (w : Walk a c tests) (t n i : Nat) (tn : t ≤ n) (hn : n ≤ a.count) :
    a.x t i ≤ a.x n i := by
  induction n with
  | zero => simp [show t = 0 by omega]
  | succ n ih =>
    by_cases hi : t = n+1
    · simp [hi]
    have := ih (by omega) (by omega)
    have := step w n i hn
    omega

theorem terminal (w : Walk a c tests) (n : Nat) (hn : n ≤ a.count) :
    a.x n a.d = a.x 0 a.d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [w.same n a.d hn (.inr (w.loc n hn).2.2)]
    exact ih (by omega)

theorem cross (w : Walk a c tests) (n i l : Nat) (hn : n ≤ a.count)
    (early : a.x 0 i < l) (late : l ≤ a.x n i) :
    ∃ t, t < n ∧ a.dest t ≤ i ∧ i < a.src t ∧ a.rank t = l := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases old : l ≤ a.x n i
    · obtain ⟨t,tn,v⟩ := ih (by omega) old
      exact ⟨t,by omega,v⟩
    have := step w n i hn
    exact ⟨n,by omega,by omega,by omega,by omega⟩

/-- A sequence cannot cross directly over the requested count inside a hit window. -/
theorem noSkip {v : Row} (good : Good a tests v) (u b l i : Nat)
    (lim : b ≤ a.d) (need : tests u b l) (_left : u < i) (right : i ≤ b)
    (past : v (i-1) < l) : v i ≤ l := by
  obtain ⟨j,lo,hi,hit⟩ := good.2 u b l need
  by_cases before : j < i
  · have := Priority.monotone good.1 j (i-1) (by omega) (by omega)
    omega
  have := Priority.monotone good.1 i j (by omega) (by omega)
  omega

/-- Pasting two legal count paths across a unit increase at an occupied day. -/
theorem paste (w : Walk a c tests) {x y : Row} (fx : Good a tests x)
    (fy : Good a tests y) (p : Nat) (pos : 0 < p) (pd : p ≤ a.d)
    (room : 0 < c p) (gap : x (p-1) + 1 = y p) :
    Good a tests (fun i ↦ if i < p then x i else y i) := by
  constructor
  · constructor
    · simp [pos,fx.1.base]
    · intro i hi
      split
      · exact fx.1.band i hi
      · exact fy.1.band i hi
    · intro i id
      by_cases h : i+1 < p
      · rw [ite_eq_left h,ite_eq_left (show i < p by omega)]
        exact fx.1.step i id
      by_cases g : p ≤ i
      · rw [ite_eq_right (show ¬i < p by omega),ite_eq_right h]
        exact fy.1.step i id
      have e : p = i+1 := by omega
      subst p
      rw [ite_eq_left (show i < i+1 by omega),ite_eq_right h,w.capacity]
      simp only [Nat.add_sub_cancel] at gap
      omega
  · intro u v l demand
    obtain ⟨j,uj,jv,ej⟩ := fx.2 u v l demand
    obtain ⟨k,uk,kv,ek⟩ := fy.2 u v l demand
    by_cases jsmall : j < p
    · exact ⟨j,uj,jv,by simp [jsmall,ej]⟩
    by_cases kbig : ¬k < p
    · exact ⟨k,uk,kv,by simp [kbig,ek]⟩
    have := w.bounds u v l demand
    have := Priority.monotone fx.1 (p-1) j (by omega) (by omega)
    have := Priority.monotone fy.1 k p (by omega) pd
    by_cases eq : y p = l
    · exact ⟨p,by omega,by omega,by simp [eq]⟩
    refine ⟨p-1,by omega,by omega,?_⟩
    simp only [ite_eq_left (show p-1 < p by omega)]
    omega

/-- Every occupied date strictly between destination and source would
produce a strict intermediate row, contradicting the cover assumption. -/
theorem noInterior (w : Walk a c tests) (t p : Nat) (ht : t < a.count)
    (left : a.dest t < p) (right : p < a.src t) : c p = 0 := by
  apply Classical.byContradiction
  intro nz
  have pos := w.loc t ht
  have lo := w.block t (p-1) ht (by omega) (by omega)
  have hi := w.block t p ht (by omega) right
  have g := paste w (w.feasible t (by omega)) (w.feasible (t+1) ht)
    p (by omega) (by omega) (by omega) (by omega)
  rcases w.cover t _ ht g (by
    intro i _
    have := grows w t (t+1) i (by omega) ht
    dsimp only
    split <;> omega) with h|h
  · have := h p (by omega)
    simp only [Nat.lt_irrefl,ite_false] at this
    omega
  · have := h (p-1) (by omega)
    simp only [ite_eq_left (show p-1 < p by omega)] at this
    omega


/-- The two endpoints of every moving rank have positive bucket capacity. -/
theorem occupied (w : Walk a c tests) (t : Nat) (ht : t < a.count) :
    0 < c (a.dest t) ∧ 0 < c (a.src t) := by
  obtain ⟨hp,lt,bd⟩ := w.loc t ht
  have dest := w.block t (a.dest t) ht (by omega) lt
  have src := w.block t (a.src t-1) ht (by omega) (by omega)
  have r := w.same t (a.dest t-1) ht (.inl (by omega))
  have u := w.same t (a.src t) ht (.inr (by omega))
  have x := (w.feasible t (by omega)).1
  have y := (w.feasible (t+1) ht).1
  have l := x.step (a.dest t-1) (by omega)
  have l' := y.step (a.dest t-1) (by omega)
  have b := x.step (a.src t-1) (by omega)
  have b' := y.step (a.src t-1) (by omega)
  rw [Nat.sub_add_cancel hp] at l l'
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a.src t)] at b b'
  rw [w.capacity] at l' b
  omega

def Augmented (a : Schedule) : Prop := ∀ n, n < a.count → Extra a n n

def Actual (a : Schedule) (tests : Demand) : Prop :=
  ∀ n, n < a.count → Guard a n → Good a tests (shift a.d (a.src n) (a.x n))

/-- Index j denotes the predecessor of the pivot day j+1. -/
def Pivot (a : Schedule) (tests : Demand) (l j : Nat) : Prop :=
  j+1 < a.d ∧ a.x 0 j < l ∧ a.x 0 (j+1) = l ∧
    ∃ u v, tests u v l ∧ u ≤ j ∧ j+1 ≤ v

theorem pivotUnique (w : Walk a c tests) {l i j : Nat}
    (p : Pivot a tests l i) (q : Pivot a tests l j) : i = j := by
  obtain ⟨pi,h1,h2,_⟩ := p
  obtain ⟨qj,h3,h4,_⟩ := q
  have f := (w.feasible 0 (by omega)).1
  by_cases lt : i < j
  · have := Priority.monotone f (i+1) j lt (by omega)
    omega
  by_cases gt : j < i
  · have := Priority.monotone f (j+1) i gt (by omega)
    omega
  omega

theorem noHigherUnit (w : Walk a c tests) (n t : Nat) (hn : n < a.count)
    (gu : Guard a n) (tn : t < n) (unit : a.src t = a.dest t+1) :
    a.rank t ≤ a.rank n := by
  rcases w.comp t n (by omega) hn (by unfold Long; omega) gu with h|h
  · exact (w.ord _ _ h).2
  · have := w.ord _ _ h
    omega

/-- A guard cannot pass a unit move that is both earlier in the list and
of higher rank. Apply this twice at the same daily boundary. -/
theorem pivotBound (w : Walk a c tests) (aug : Augmented a)
    (n l j : Nat) (hn : n < a.count) (gu : Guard a n)
    (q : Pivot a tests l j) (left : l ≤ a.x n j) :
    l ≤ a.rank n ∧ a.x n j ≤ a.rank n := by
  obtain ⟨jd,early,atDay,u,v,need,uj,jv⟩ := q
  obtain ⟨t,tn,dx,sx,rank⟩ := cross w n j l (by omega) early left
  have old := w.block t j (by omega) dx sx
  have enough := grows w 0 t (j+1) (by omega) (by omega)
  have high := noSkip (w.feasible t (by omega)) u v l (j+1)
    (w.bounds u v l need) need (by omega) jv (by simp; omega)
  have atSource : a.src t = j+1 := by
    by_cases h : j+1 < a.src t
    · have := w.block t (j+1) (by omega) (by omega) h
      omega
    omega
  have unit : a.src t = a.dest t+1 := by
    by_cases h : Long a t
    · have := aug t (by omega) ⟨h,by omega⟩ (j+1) (by omega) jd
      omega
    unfold Long at h
    omega
  have cap := occupied w t (by omega)
  have p : 0 < c j := by
    rw [show j = a.dest t by omega]
    exact cap.1
  have p' : 0 < c (j+1) := by
    rw [← atSource]
    exact cap.2
  have low := noHigherUnit w n t hn gu tn unit
  refine ⟨by omega,?_⟩
  obtain ⟨r,rn,dr,sr,rr⟩ := cross w n j (a.x n j) (by omega) (by omega) (by omega)
  have eq : a.dest r = j := by
    by_cases h : a.dest r < j
    · have := noInterior w r j (by omega) h sr
      omega
    omega
  have endr : a.src r = j+1 := by
    by_cases h : j+1 < a.src r
    · have := noInterior w r (j+1) (by omega) (by omega) h
      omega
    omega
  have := noHigherUnit w n r hn gu rn (by omega)
  omega


/-- Coordinate comparisons with the initial and present rows. -/
theorem sandwich (w : Walk a c tests) (aug : Augmented a) (n : Nat)
    (hn : n < a.count) (g : Guard a n) (i : Nat) (_hi : i ≤ a.d) :
    a.x 0 i ≤ shift a.d (a.src n) (a.x n) i ∧
    shift a.d (a.src n) (a.x n) i ≤ a.x n i := by
  have := grows w 0 n i (by omega) (by omega)
  unfold shift
  split
  · have := aug n hn g i (by omega) (by omega)
    omega
  · omega

/-- Slack preserves all ordinary capacities and unary bands. -/
theorem baseShift (w : Walk a c tests) (aug : Augmented a) (n : Nat)
    (hn : n < a.count) (g : Guard a n) :
    Valid a.law a.d (shift a.d (a.src n) (a.x n)) := by
  have p := (w.feasible 0 (by omega)).1
  have x := (w.feasible n (by omega)).1
  have y := (w.feasible (n+1) hn).1
  have loc := w.loc n hn
  have gd := g.2
  constructor
  · simp [shift,show ¬ a.src n ≤ 0 by omega,x.base]
  · intro i hi
    have := p.band i hi
    have := x.band i hi
    have := sandwich w aug n hn g i hi
    omega
  · intro i hi
    have current := x.step i hi
    have start := p.step i hi
    rw [w.capacity] at current start
    rw [w.capacity]
    have bound := sandwich w aug n hn g i (by omega)
    have endrow := terminal w n (by omega)
    by_cases src : i+1 = a.src n
    · have inStep := w.block n i hn (by omega) (by omega)
      have next := y.step i hi
      have unchanged := w.same n (i+1) hn (by omega)
      unfold shift
      rw [ite_eq_left (show a.src n ≤ i+1 ∧ i+1 < a.d by omega)]
      rw [ite_eq_right (show ¬(a.src n ≤ i ∧ i < a.d) by omega)]
      omega
    by_cases last : i+1 = a.d
    · have eq : a.x 0 (i+1) = a.x n (i+1) := by rw [last,endrow]
      have e : shift a.d (a.src n) (a.x n) (i+1) = a.x n (i+1) := by
        simp [shift,last]
      rw [e]
      omega
    unfold shift
    split <;> split <;> omega

/-- The test at each guard of a given rank. It will be reduced to one arrow. -/
def Local (a : Schedule) (tests : Demand) : Prop :=
  ∀ n, n < a.count → Guard a n → ∀ j, Pivot a tests (a.rank n) j →
    a.src n ≤ j → a.x n (j+1) ≤ a.rank n + 1

theorem slackNeeded (w : Walk a c tests) (ok : Actual a tests) : Augmented a := by
  intro n hn g t bt td
  have endrow := terminal w n (by omega)
  have ge := w.least _ (ok n hn g) (by simp [shift,endrow]) t (by omega)
  have positive := w.loc n hn
  have stepn := w.block n (a.src n-1) hn (by omega) (by omega)
  have monot := Priority.monotone (w.feasible (n+1) hn).1 (a.src n-1) t
    (by omega) (by omega)
  have flat := w.same n t hn (.inr bt)
  unfold shift at ge
  rw [ite_eq_left ⟨bt,td⟩] at ge
  omega

theorem localNeeded (w : Walk a c tests) (ok : Actual a tests) : Local a tests := by
  intro n hn g j pivot src
  have q := pivot
  obtain ⟨jd,ear,atDay,u,v,need,uj,jv⟩ := pivot
  apply Classical.byContradiction
  intro bad
  have below : a.rank n ≤ a.x n j := by
    by_cases low : a.x n j < a.rank n
    · have := noSkip (w.feasible n (by omega)) u v (a.rank n) (j+1)
        (w.bounds _ _ _ need) need (by omega) jv (by simpa using low)
      omega
    omega
  have exact := pivotBound w (slackNeeded w ok) n (a.rank n) j hn g q below
  have s := ok n hn g
  have l : shift a.d (a.src n) (a.x n) (j+1-1) < a.rank n := by
    simp only [Nat.add_sub_cancel, shift]
    rw [ite_eq_left ⟨src,by omega⟩]
    omega
  have r := noSkip s u v (a.rank n) (j+1) (w.bounds _ _ _ need) need (by omega) jv l
  unfold shift at r
  rw [ite_eq_left ⟨by omega,jd⟩] at r
  omega


/-- An internal missed hit forces an active pivot at the same rank.
The column i is the predecessor of the missed crossing date. -/
theorem skipForces (w : Walk a c tests) (aug : Augmented a)
    (n u v l i : Nat) (hn : n < a.count) (g : Guard a n)
    (need : tests u v l) (ui : u ≤ i) (iv : i+1 ≤ v)
    (low : shift a.d (a.src n) (a.x n) i < l)
    (high : l < shift a.d (a.src n) (a.x n) (i+1)) :
    l = a.rank n ∧ Pivot a tests l i ∧ a.src n ≤ i ∧ l+2 ≤ a.x n (i+1) := by
  have vd := w.bounds u v l need
  have gx := w.feasible n (by omega)
  have gp := w.feasible 0 (by omega)
  have lb := sandwich w aug n hn g i (by omega)
  have hb := sandwich w aug n hn g (i+1) (by omega)
  have base := noSkip gp u v l (i+1) vd need (by omega) iv (by simp; omega)
  have id : i+1 < a.d := by
    by_cases last : i+1 = a.d
    · have t := terminal w n (by omega)
      rw [← last] at t
      omega
    omega
  have before : l ≤ a.x n i := by
    by_cases e : a.x n i < l
    · have := noSkip gx u v l (i+1) vd need (by omega) iv (by simpa using e)
      omega
    omega
  have src : a.src n ≤ i := by
    unfold shift at low
    split at low <;> omega
  have current : a.x n i = l := by
    unfold shift at low
    split at low <;> omega
  have big : l+2 ≤ a.x n (i+1) := by
    unfold shift at high
    rw [ite_eq_left ⟨by omega,id⟩] at high
    omega
  have pos := w.loc n hn
  have prior := w.block n (a.src n-1) hn (by omega) (by omega)
  have mx := Priority.monotone (w.feasible (n+1) hn).1 (a.src n-1) i (by omega) (by omega)
  have same := w.same n i hn (.inr src)
  have rank : a.rank n ≤ l := by omega
  obtain ⟨q,uq,qv,atq⟩ := gp.2 u v l need
  have endge := Priority.monotone gp.1 q v qv vd
  obtain ⟨z,uz,zv,up,prev⟩ :=
    earliest (fun r ↦ l ≤ a.x 0 r) u v (by omega) (by omega : l ≤ a.x 0 v)
  have iz : i < z := by
    by_cases old : z ≤ i
    · have := Priority.monotone gp.1 z i old (by omega)
      omega
    omega
  have atPrev : a.x 0 (z-1) < l :=
    Nat.lt_of_not_ge (prev (z-1) (by omega) (by omega))
  have reach := noSkip gp u v l z vd need (by omega) zv atPrev
  have zd : z < a.d := by
    by_cases last : z = a.d
    · have endrow := terminal w n (by omega)
      have := Priority.monotone gx.1 (i+1) a.d (by omega) (by omega)
      rw [last] at reach
      omega
    omega
  have j := Nat.sub_add_cancel (show 1 ≤ z by omega)
  have piv : Pivot a tests l (z-1) :=
    ⟨by omega,atPrev,by rw [j]; omega,u,v,need,by omega,by omega⟩
  have ge := Priority.monotone gx.1 i (z-1) (by omega) (by omega)
  have limit := pivotBound w aug n l (z-1) hn g piv (by omega)
  have ii : z-1 = i := by
    by_cases old : i+1 ≤ z-1
    · have := Priority.monotone gx.1 (i+1) (z-1) old (by omega)
      omega
    omega
  rw [ii] at piv
  exact ⟨by omega,piv,src,big⟩

theorem localEnough (w : Walk a c tests) (aug : Augmented a)
    (checks : Local a tests) : Actual a tests := by
  intro n hn guard
  refine ⟨baseShift w aug n hn guard,?_⟩
  intro u v l need
  let y := shift a.d (a.src n) (a.x n)
  have vd := w.bounds u v l need
  have gx := w.feasible n (by omega)
  have gp := w.feasible 0 (by omega)
  obtain ⟨q,uq,qv,eq⟩ := gx.2 u v l need
  obtain ⟨p,up,pv,ep⟩ := gp.2 u v l need
  have := Priority.monotone gx.1 u q uq (by omega)
  have := Priority.monotone gp.1 p v pv vd
  have := sandwich w aug n hn guard u (by omega)
  have := sandwich w aug n hn guard v vd
  have first : y u ≤ l := by unfold y; omega
  have last : l ≤ y v := by unfold y; omega
  obtain ⟨i,ui,iv,got,prev⟩ := earliest (fun r ↦ l ≤ y r) u v (by omega) last
  by_cases yes : y i = l
  · exact ⟨i,ui,iv,yes⟩
  have after : u < i := by
    by_cases h : i = u
    · subst i; omega
    omega
  cases i with
  | zero => omega
  | succ i =>
    have low : y i < l := Nat.lt_of_not_ge (prev i (by omega) (by omega))
    have high : l < y (i+1) := by omega
    obtain ⟨same,pivot,src,large⟩ :=
      skipForces w aug n u v l i hn guard need (by omega) iv low high
    rw [same] at pivot
    have := checks n hn guard i pivot src
    omega

theorem localIff (w : Walk a c tests) :
    Actual a tests ↔ Augmented a ∧ Local a tests :=
  ⟨fun ok ↦ ⟨slackNeeded w ok, localNeeded w ok⟩, fun h ↦ localEnough w h.1 h.2⟩

end Singleton
