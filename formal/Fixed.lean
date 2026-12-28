import Hits

/-! Moving the compressed arrows from one reference walk to any other
walk on the same events. The reference walk need not be successful.
The bound is an injection of distinct extra edges into Fin (k - 2).
Ordinary events and the usual slack requirements are not charged to it. -/

open Priority FirstSmaller Singleton LastArrow
namespace Fixed

abbrev Label := Nat × Nat × Nat
def label (a : Schedule) (i : Nat) : Label := (a.rank i, a.dest i, a.src i)

structure Same (a b : Schedule) : Prop where
  horizon : a.d = b.d
  least : ∀ i, i ≤ a.d → a.x 0 i = b.x 0 i
  forward : ∀ i, i < a.count → ∃ j, j < b.count ∧ label a i = label b j
  back : ∀ j, j < b.count → ∃ i, i < a.count ∧ label a i = label b j

def Edge (a : Schedule) (ts : Demand) (u v : Label) : Prop :=
  ∃ l e f, Arrow a ts l e f ∧ label a e = u ∧ label a f = v

def Respects (a : Schedule) (ts : Demand) (b : Schedule) : Prop :=
  ∀ e f, e < b.count → f < b.count → Edge a ts (label b e) (label b f) → e < f

variable {a b : Schedule} {c g : Row} {ts : Demand}

theorem reverse (h : Same a b) : Same b a := by
  refine ⟨h.horizon.symm,fun i hi ↦ (h.least i (by rwa [h.horizon])).symm,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,eq⟩ := h.back j hj
    exact ⟨i,hi,eq.symm⟩
  · intro i hi
    obtain ⟨j,hj,eq⟩ := h.forward i hi
    exact ⟨j,hj,eq.symm⟩

theorem decreasing (w : Walk a c ts) {i j : Nat} (ij : i < j) (bd : j < a.count)
    (eq : a.rank i = a.rank j) : a.src j < a.src i := by
  have li := w.loc i (by omega)
  have lj := w.loc j bd
  have x := (w.block i (a.dest i) (by omega) (by omega) (by omega)).2
  have y := (w.block j (a.src j - 1) bd (by omega) (by omega)).1
  have z := grows w (i+1) j (a.dest i) ij (by omega)
  by_cases wrong : a.src i ≤ a.src j
  · have := Priority.monotone (w.feasible j (by omega)).1
      (a.dest i) (a.src j - 1) (by omega) (by omega)
    omega
  omega

theorem transport (w : Walk a c ts) (v : Walk b g ts) (h : Same a b)
    {l e f i j : Nat} (arc : Arrow a ts l e f) (ib : i < b.count) (jb : j < b.count)
    (ei : label a e = label b i) (fj : label a f = label b j) : Arrow b ts l i j := by
  have rk := (rankBounds w arc).2.2
  obtain ⟨p,piv,last,tr⟩ := arc
  obtain ⟨eb,gu,el,ep⟩ := last.1
  obtain ⟨fb,before,after⟩ := tr
  simp only [label,Prod.mk.injEq] at ei fj
  have d := h.horizon
  refine ⟨p,?_,⟨?_,?_⟩,?_⟩
  · obtain ⟨pd,pl,pu,test⟩ := piv
    refine ⟨by omega,?_,?_,test⟩
    · rw [← h.least p (by omega)]; exact pl
    · rw [← h.least (p+1) (by omega)]; exact pu
  · unfold Guard Long at gu
    exact ⟨ib,⟨by unfold Long; omega,by omega⟩,by omega,by omega⟩
  · rintro u ⟨ub,ug,ul,up⟩
    obtain ⟨t,tb,tu⟩ := h.back u ub
    simp only [label,Prod.mk.injEq] at tu
    unfold Guard Long at ug
    have te := last.2 t ⟨tb,⟨by unfold Long; omega,by omega⟩,by omega,by omega⟩
    by_cases late : i < u
    · have := decreasing v late ub (by omega)
      by_cases early : t < e
      · have := decreasing w early eb (by omega)
        omega
      have : t = e := by omega
      subst t
      omega
    omega
  · have crossing := Singleton.step w f (p+1) fb
    have := v.block j (p+1) jb (by omega) (by omega)
    exact ⟨jb,by omega,by omega⟩

theorem sameEdges (w : Walk a c ts) (v : Walk b g ts) (h : Same a b)
    {u z : Label} (arc : Edge a ts u z) : Edge b ts u z := by
  obtain ⟨l,e,f,q,rfl,rfl⟩ := arc
  obtain ⟨_,_,guard,tr⟩ := q
  obtain ⟨i,ib,ei⟩ := h.forward e guard.1.1
  obtain ⟨j,jb,fj⟩ := h.forward f tr.1
  exact ⟨l,i,j,transport w v h ⟨_,by assumption,guard,tr⟩ ib jb ei fj,ei.symm,fj.symm⟩

theorem fixedGraph (w : Walk a c ts) (v : Walk b g ts) (h : Same a b) :
    Actual b ts ↔ Augmented b ∧ Respects a ts b := by
  rw [exactOrders v]
  apply and_congr_right'
  constructor
  · intro ok e f eb fb edge
    obtain ⟨l,u,z,q,ue,zf⟩ := sameEdges w v h edge
    obtain ⟨p,piv,guard,tr⟩ := q
    exact ok l e f (transport v v ⟨rfl,by intros; rfl,
      fun i hi ↦ ⟨i,hi,rfl⟩,fun j hj ↦ ⟨j,hj,rfl⟩⟩ ⟨p,piv,guard,tr⟩ eb fb ue zf)
  · rintro ok l e f ⟨p,piv,guard,tr⟩
    exact ok e f guard.1.1 tr.1
      (sameEdges v w (reverse h) ⟨l,e,f,⟨p,piv,guard,tr⟩,rfl,rfl⟩)

theorem compiledGraph {tests : List Hits.Test}
    (w : Walk a c (Hits.demands tests)) (v : Walk b g (Hits.demands tests)) (h : Same a b) :
    (∀ n, n < b.count → Guard b n →
      Valid (Hits.compile b.law tests) b.d (shift b.d (b.src n) (b.x n))) ↔
        Augmented b ∧ Respects a (Hits.demands tests) b := by
  rw [Hits.shiftedOrders v, ← exactOrders v]
  exact fixedGraph w v h

abbrev Links (a : Schedule) (ts : Demand) := {z : Label × Label // Edge a ts z.1 z.2}

def index (w : Walk a c ts) (z : Links a ts) : Fin (a.x 0 a.d - 2) :=
  ⟨z.val.1.1 - 1,by
    obtain ⟨l,e,f,q,he,_⟩ := z.property
    have := rankBounds w q
    rw [← he]
    unfold label
    dsimp
    omega⟩

theorem bound (w : Walk a c ts) (x y : Links a ts) (same : index w x = index w y) : x = y := by
  have eq := congrArg Fin.val same
  change x.val.1.1 - 1 = y.val.1.1 - 1 at eq
  obtain ⟨l,e,f,arc,ex,fx⟩ := x.property
  obtain ⟨m,i,j,other,iy,jy⟩ := y.property
  rw [← ex,← iy] at eq
  change a.rank e - 1 = a.rank i - 1 at eq
  have := rankBounds w arc
  have := rankBounds w other
  have lm : l = m := by omega
  subst m
  obtain ⟨rfl,rfl⟩ := LastArrow.unique w arc other
  exact Subtype.ext (Prod.ext (ex.symm.trans iy) (fx.symm.trans jy))

end Fixed
