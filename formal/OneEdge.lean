import Fixed

/-!
Only ONE extra edge in total is needed after ordinary and slack tests.
The selection uses the original reference walk, even if it is not a slack
word or if no word is successful. No chosen witness order is required.
The pivot cut can also detect an obstruction to slack feasibility.
-/

open Priority FirstSmaller Singleton LastArrow Fixed
namespace OneEdge

variable {a b : Schedule} {c g : Row} {ts : Demand}

def Lowest (a : Schedule) (l : Nat) : Prop :=
  ∀ n, n < a.count → Guard a n → l ≤ a.rank n

def Selected (a : Schedule) (ts : Demand) (u v : Label) : Prop :=
  ∃ l e f, Arrow a ts l e f ∧ label a e = u ∧ label a f = v ∧ Lowest a l

def Checks (a : Schedule) (ts : Demand) (b : Schedule) : Prop :=
  ∀ e f, e < b.count → f < b.count → Selected a ts (label b e) (label b f) → e < f

/-- No pivot can be above the least guarded rank in a slack word.
This test does not require a trigger or even a candidate at the pivot. -/
theorem mustLow (w : Walk a c ts) (aug : Augmented a) {l j : Nat}
    (p : Pivot a ts l j) : Lowest a l := by
  intro n hn gu
  by_cases small : l ≤ a.rank n
  · exact small
  have piv := p
  obtain ⟨jd,_,atDay,u,v,need,uj,jv⟩ := p
  have place := w.loc n hn
  have src : a.src n ≤ j+1 := by
    by_cases high : j+1 < a.src n
    · have := w.block n (a.src n-1) hn (by omega) (by omega)
      have := Priority.monotone (w.feasible n (by omega)).1
        (j+1) (a.src n-1) (by omega) (by omega)
      have := grows w 0 n (j+1) (by omega) (by omega)
      omega
    omega
  have more := aug n hn gu (j+1) src jd
  have past : l ≤ a.x n j := by
    by_cases low : a.x n j < l
    · have := noSkip (w.feasible n (by omega)) u v l (j+1)
        (w.bounds _ _ _ need) need (by omega) jv (by simpa using low)
      omega
    omega
  exact (pivotBound w aug n l j hn gu piv past).1

/-- Any reference order can use the minimum rank filter, even when
the actual slack word has a different order of events. -/
theorem transfer (w : Walk b g ts) (h : Same a b) (aug : Augmented b)
    {l j : Nat} (p : Pivot a ts l j) : Lowest a l := by
  obtain ⟨jd,lo,hi,hit⟩ := p
  have d := h.horizon
  have eq := h.least j (by omega)
  have next := h.least (j+1) (by omega)
  have other : Pivot b ts l j := ⟨by omega,by omega,by omega,hit⟩
  intro n hn gu
  obtain ⟨i,ib,ni⟩ := h.forward n hn
  simp only [label,Prod.mk.injEq] at ni
  unfold Guard Long at gu
  have := mustLow w aug other i ib ⟨by unfold Long; omega,by omega⟩
  omega

theorem one (w : Walk a c ts) {u v s t : Label}
    (first : Selected a ts u v) (second : Selected a ts s t) : u = s ∧ v = t := by
  obtain ⟨l,e,f,arc,rfl,rfl,low⟩ := first
  obtain ⟨m,i,r,other,rfl,rfl,low'⟩ := second
  have rank := rankBounds w arc
  have rank' := rankBounds w other
  have eq : l = m := by
    obtain ⟨_,_,ae,_⟩ := arc
    obtain ⟨_,_,ai,_⟩ := other
    have := low i ai.1.1 ai.1.2.1
    have := low' e ae.1.1 ae.1.2.1
    omega
  subst m
  obtain ⟨rfl,rfl⟩ := LastArrow.unique w arc other
  exact ⟨rfl,rfl⟩

theorem locate (w : Walk a c ts) {r : Nat} {u v : Label}
    (guard : r < a.count ∧ Guard a r) (least : Lowest a (a.rank r))
    (edge : Selected a ts u v) : u.1 = a.rank r ∧ v.1 = a.rank r + 2 := by
  obtain ⟨l,e,f,arc,rfl,rfl,low⟩ := edge
  have rank := rankBounds w arc
  obtain ⟨_,_,eg,_⟩ := arc
  have := least e eg.1.1 eg.1.2.1
  have := low r guard.1 guard.2
  change a.rank e = a.rank r ∧ a.rank f = a.rank r+2
  omega


theorem singleGraph (w : Walk a c ts) (v : Walk b g ts) (h : Same a b) :
    Actual b ts ↔ Augmented b ∧ Checks a ts b := by
  rw [fixedGraph w v h]
  constructor
  · rintro ⟨ok,valid⟩
    refine ⟨ok,?_⟩
    rintro e f eb fb ⟨l,i,t,arc,ei,tf,_⟩
    exact valid e f eb fb ⟨l,i,t,arc,ei,tf⟩
  · rintro ⟨ok,valid⟩
    refine ⟨ok,?_⟩
    rintro e f eb fb ⟨l,i,t,arc,ei,tf⟩
    obtain ⟨j,p,q,tr⟩ := arc
    exact valid e f eb fb ⟨l,i,t,⟨j,p,q,tr⟩,ei,tf,transfer v h ok p⟩

theorem oneGraph {tests : List Hits.Test}
    (w : Walk a c (Hits.demands tests)) (v : Walk b g (Hits.demands tests)) (h : Same a b) :
    (∀ u z s t, Selected a (Hits.demands tests) u z →
      Selected a (Hits.demands tests) s t → u = s ∧ z = t) ∧
    ((∀ n, n < b.count → Guard b n →
      Valid (Hits.compile b.law tests) b.d (shift b.d (b.src n) (b.x n))) ↔
        Augmented b ∧ Checks a (Hits.demands tests) b) := by
  refine ⟨fun _ _ _ _ ↦ one w,?_⟩
  rw [Hits.shiftedOrders v, ← exactOrders v]
  exact singleGraph w v h

end OneEdge
