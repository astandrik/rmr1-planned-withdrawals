import Slack

/-!
A bridge from a complete priority word to FirstSmaller.Run. The proof
checks both directions of the order-existence test at the event level.
-/
namespace Orders

def eventAt (w : Word) (i : Nat) := w[i]?.getD ⟨0,0,0⟩

def stateAt (s : State) (w : Word) (i : Nat) := follow s (w.take i)

def dataOf (b : Board) (s : State) (w : Word) : FirstSmaller.Schedule where
  d := b.d
  count := w.length
  law := b.law
  x := fun i ↦ (stateAt s w i).x
  rank := fun i ↦ (eventAt w i).rank
  dest := fun i ↦ (eventAt w i).dest
  src := fun i ↦ (eventAt w i).src
  before := fun i j ↦ i < w.length ∧ j < w.length ∧ b.before (eventAt w i) (eventAt w j)

variable {b : Board} {s : State} {w : Word} {base : Priority.Row}

theorem eventEq (w : Word) (i : Nat) (hi : i < w.length) : eventAt w i = w[i] := by
  simp [eventAt,List.getElem?_eq_getElem hi]

theorem stateStep (s : State) (w : Word) (i : Nat) (hi : i < w.length) :
    stateAt s w (i+1) = takeStep (stateAt s w i) (eventAt w i) := by
  unfold stateAt
  rw [List.take_succ_eq_append_getElem hi,eventEq w i hi]
  generalize w.take i = xs
  induction xs generalizing s with
  | nil => rfl
  | cons e z ih => exact ih _

theorem prefixTrace (r : Frame b) (v : b.ordinary s) (ok : FastestRank b base s w)
    (i : Nat) (hi : i ≤ w.length) :
    b.ordinary (stateAt s w i) ∧ FastestRank b base (stateAt s w i) (w.drop i) := by
  induction i with
  | zero => simpa [stateAt,follow] using And.intro v ok
  | succ i ih =>
    obtain ⟨f,g⟩ := ih (by omega)
    rw [List.drop_eq_getElem_cons hi] at g
    rw [stateStep s w i hi,eventEq w i hi]
    exact ⟨r.advance _ _ f g.1.1.1,g.2⟩

theorem bestAt (r : Frame b) (v : b.ordinary s) (ok : FastestRank b base s w)
    (i : Nat) (hi : i < w.length) :
    Best b base (stateAt s w i) (eventAt w i) := by
  obtain ⟨_,g⟩ := prefixTrace r v ok i (by omega)
  rw [List.drop_eq_getElem_cons hi] at g
  rw [eventEq w i hi]
  exact g.1

theorem pendingWord (ok : FastestRank b base s w) (e : Event) :
    s.pending e ↔ e ∈ w := by
  induction w generalizing s with
  | nil =>
    constructor
    · intro p; exact False.elim (ok e p)
    · simp
  | cons f z ih =>
    have tail := ih ok.2
    constructor
    · intro p
      by_cases h : e = f
      · simp [h]
      exact List.mem_cons.mpr (.inr (tail.mp ⟨p,h⟩))
    · intro p
      rcases List.mem_cons.mp p with eq|late
      · subst e; exact ok.1.1.1.1
      · exact (tail.mpr late).1

theorem pendingAt (r : Frame b) (v : b.ordinary s) (ok : FastestRank b base s w)
    (i : Nat) (hi : i ≤ w.length) (e : Event) :
    (stateAt s w i).pending e ↔ ∃ j, i ≤ j ∧ j < w.length ∧ eventAt w j = e := by
  rw [pendingWord (prefixTrace r v ok i hi).2,List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨m,lt,eq⟩
    refine ⟨i+m,by omega,by omega,?_⟩
    rwa [eventEq w (i+m) (by omega)]
  · rintro ⟨j,le,jw,eq⟩
    refine ⟨j-i,by omega,?_⟩
    have e' : i+(j-i)=j := by omega
    have z := eventEq w (i+(j-i)) (by omega)
    rw [← z,e',eq]

theorem nextIn (r : Frame b) (v : b.ordinary s) (ok : FastestRank b base s w)
    (i j : Nat) (le : i ≤ j) (lt : j < w.length) :
    (stateAt s w i).pending (eventAt w j) :=
  (pendingAt r v ok i (by omega) _).mpr ⟨j,le,lt,rfl⟩

theorem bundle (r : Frame b) (v : b.ordinary s) (comp : Comparable b s)
    (ok : FastestRank b s.x s w) : FirstSmaller.Run (dataOf b s w) := by
  have point := prefixTrace r v ok
  have chosen := bestAt r v ok
  have root : stateAt s w 0 = s := rfl
  constructor
  · intro t ht
    exact r.valid _ (point t ht).1
  · intro t ht
    obtain ⟨d,h,g,_⟩ := r.place _ _ (point t (Nat.le_of_lt ht)).1 (chosen t ht).1.1
    exact ⟨d,h,g⟩
  · intro t i ht lo hi
    change t < w.length at ht
    have x := r.block _ _ (point t (by omega)).1 (chosen t ht).1.1 i lo hi
    change (eventAt w t).dest ≤ i at lo
    change i < (eventAt w t).src at hi
    refine ⟨x,?_⟩
    change (stateAt s w (t+1)).x i = (eventAt w t).rank
    rw [stateStep s w t ht]
    simpa [takeStep,bump,lo,hi] using x
  · intro t i ht out
    change i < (eventAt w t).dest ∨ (eventAt w t).src ≤ i at out
    change (stateAt s w (t+1)).x i = (stateAt s w t).x i
    rw [stateStep s w t ht]
    simp [takeStep,bump,show ¬ ((eventAt w t).dest ≤ i ∧ i < (eventAt w t).src) by omega]
  · intro t ht
    exact (r.place _ _ (point t (Nat.le_of_lt ht)).1 (chosen t ht).1.1).2.2.2
  · rintro i j ⟨iok,jok,prior⟩
    refine ⟨?_,r.prior _ _ prior⟩
    by_cases h : i < j
    · exact h
    have rem := nextIn r v ok j i (by omega) iok
    exact False.elim ((chosen j jok).1.1.2 _ rem prior)
  · intro i j ih jh short gu
    have pi := nextIn r v ok 0 i (by omega) ih
    have pj := nextIn r v ok 0 j (by omega) jh
    rw [root] at pi pj
    rcases comp _ _ pi pj short gu with h|h
    · exact .inl ⟨ih,jh,h⟩
    · exact .inr ⟨jh,ih,h⟩
  · intro i hi
    exact (chosen i hi).1.2
  · intro t u le bd ready extra
    change u < w.length at bd
    refine (chosen t (by omega)).2 (eventAt w u)
      ⟨⟨nextIn r v ok t u le bd,?_⟩,extra⟩
    intro f pending before
    obtain ⟨j,tj,jl,eq⟩ := (pendingAt r v ok t (by omega) f).mp pending
    subst f
    have := ready j ⟨jl,bd,before⟩
    omega


/-- A complete list satisfying augmented priority is actually successful.
This is NOT a claim about every list accepted by the augmented constraints. -/
theorem fromRelaxation (r : Frame b) (v : b.ordinary s) (comp : Comparable b s)
    (ok : FastestRank b s.x s w) : Success b s w := by
  have schedule := bundle r v comp ok
  have suffix : ∀ n i, i+n=w.length → Success b (stateAt s w i) (w.drop i) := by
    intro n
    induction n with
    | zero =>
      intro i h
      have eq : i = w.length := by omega
      have rest := (prefixTrace r v ok i (by omega)).2
      rw [eq,List.drop_length] at rest ⊢
      exact rest
    | succ n ih =>
      intro i h
      have lt : i < w.length := by omega
      have valid := (prefixTrace r v ok i (by omega)).1
      have ordinary := (bestAt r v ok i lt).1.1
      have next := ih (i+1) (by omega)
      rw [stateStep s w i lt] at next
      rw [List.drop_eq_getElem_cons lt,← eventEq w i lt]
      refine ⟨⟨ordinary,?_⟩,next⟩
      intro guard
      have shifted := (FirstSmaller.allShifts schedule i lt guard).1
      exact (cleanIff r valid ordinary guard).mpr shifted guard
  exact suffix w.length 0 (by omega)

/-- Complete augmented and exact orders are equiexistent for a fixed
ordinary event family with minimal start. -/
theorem orderExistence (r : Frame b) (v : b.ordinary s) (comp : Comparable b s)
    (least : BornLeast b s.x) :
    (∃ w, Relaxed b s.x s w) ↔ ∃ w, Success b s w := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨w,g,_⟩ := chooseWeak h
    exact ⟨w,fromRelaxation r v comp g⟩
  · rintro ⟨w,h⟩
    exact ⟨w,exactToWeak r v least rfl h⟩

end Orders
