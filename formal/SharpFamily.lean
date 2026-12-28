import Sharp

/-! Pad ONLY the horizon day of the six-record witness.  The sole
nontrivial observation is still a hit of level 1 on [3,4].
For every k ≥ 3 the slack test is strictly weaker, even with grading. -/
open Priority FirstSmaller Singleton Fixed OneEdge
namespace SharpFamily

def cap (p i : Nat) := if i = 6 then 2+p else Sharp.cap i

def law (p : Nat) : System where
  gate i x := x + cap p i
  stays := by intros; omega
  mono := by intros; omega
  low i := if i = 6 then 3+p else 0
  high _ := 3+p

def liftRow (p : Nat) (x : Row) : Row := fun i ↦ if i = 6 then 3+p else x i

def fam (p : Nat) (b : Bool) : Schedule :=
  { Sharp.board b with law := law p, x := fun n ↦ liftRow p (Sharp.path b n) }

def Graded (a : Schedule) : Prop :=
  ∀ i j, i < j → j < a.count → ¬a.before i j →
      a.src i - a.dest i = a.src j - a.dest j

theorem reduce (p : Nat) (b : Bool) {z : Row} (ok : Good (fam p b) Sharp.tests z) :
    Good (Sharp.board b) Sharp.tests (liftRow 0 z) := by
  have state : Valid (law p) 6 z := ok.1
  have hi : z 3 ≤ 1 := by
    obtain ⟨i,l,h,x⟩ := ok.2 3 4 1 ⟨rfl,rfl,rfl⟩
    have := Priority.monotone state 3 i l (by omega)
    omega
  have cap4 : z 4 ≤ z 3 + 2 := (state.step 3 (by decide)).2
  have cap5 : z 5 ≤ z 4 + 0 := (state.step 4 (by decide)).2
  have small (i : Nat) (lt : i ≤ 5) : z i ≤ 3 := by
    have := Priority.monotone state i 5 lt (by decide)
    omega
  refine (Sharp.checkIff b _).mp ⟨state.base,?_,?_,?_⟩
  · intro i lim
    have := List.mem_range.mp lim
    simp only [Sharp.law,liftRow]
    split
    · omega
    have := small i (by omega)
    omega
  · intro i lim
    have bound := List.mem_range.mp lim
    have step := state.step i bound
    change z i ≤ z (i+1) ∧ z (i+1) ≤ z i + cap p (i+1) at step
    by_cases eq : i+1 = 6
    · have : i = 5 := by omega
      subst i
      have endPt : 3+p ≤ z 6 := (state.band 6 (by decide)).1
      change z 5 ≤ 3 ∧ 3 ≤ z 5+2
      change z 5 ≤ z 6 ∧ z 6 ≤ z 5 + (2+p) at step
      omega
    · simp only [liftRow,ite_eq_right (by omega : ¬i=6),ite_eq_right eq]
      simpa only [cap,ite_eq_right eq] using step
  · obtain ⟨i,l,h,x⟩ := ok.2 3 4 1 ⟨rfl,rfl,rfl⟩
    change z 3 = 1 ∨ z 4 = 1
    rcases (show i=3 ∨ i=4 by omega) with rfl|rfl <;> omega

theorem expand (p : Nat) (b : Bool) {z : Row} (ok : Good (Sharp.board b) Sharp.tests z) :
    Good (fam p b) Sharp.tests (liftRow p z) := by
  have state : Valid Sharp.law 6 z := ok.1
  have endPt : 3 ≤ z 6 ∧ z 6 ≤ 3 := state.band 6 (by decide)
  constructor
  · change Valid (law p) 6 (liftRow p z)
    refine ⟨state.base,?_,?_⟩
    · intro i hi
      have low : z i ≤ 3 := (state.band i hi).2
      simp only [law,liftRow]
      split <;> omega
    · intro i hi
      have step := state.step i hi
      by_cases eq : i+1 = 6
      · have : i = 5 := by omega
        subst i
        change z 5 ≤ z 6 ∧ z 6 ≤ z 5 + 2 at step
        change z 5 ≤ 3+p ∧ 3+p ≤ z 5 + (2+p)
        omega
      · simp only [law,cap,liftRow,ite_eq_right (by omega : ¬i=6),ite_eq_right eq]
        exact step
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩
    obtain ⟨i,l,h,x⟩ := ok.2 3 4 1 ⟨rfl,rfl,rfl⟩
    exact ⟨i,l,h,by simp [liftRow,show i≠6 by omega,x]⟩

theorem ends (p : Nat) (b : Bool) {z : Row} (ok : Good (fam p b) Sharp.tests z) :
    Between 6 ((fam p b).x 0) ((fam p b).x 4) z := by
  intro i hi
  have := Sharp.betweenEnds b (reduce p b ok) i hi
  by_cases eq : i=6
  · subst i
    exact ok.1.band 6 (by change 6≤6; decide)
  · simpa only [fam,liftRow,ite_eq_right eq] using this

theorem walk (p : Nat) (b : Bool) : Walk (fam p b) (cap p) Sharp.tests := by
  let a := Sharp.board b
  have w := Sharp.walk b
  refine ⟨w.bounds,fun _ _ ↦ rfl,fun n hn ↦ expand p b (w.feasible n hn),
    fun _ g _ i hi ↦ (ends p b g i hi).1,w.loc,?_,?_,?_,w.ord,w.comp⟩
  · intro n i hn lo hi
    have src : (fam p b).src n ≤ 6 := (w.loc n hn).2.2
    simp only [fam,liftRow,ite_eq_right (show ¬i=6 by omega)]
    exact w.block n i hn lo hi
  · intro n i hn outside
    have eq : Sharp.path b (n+1) i = Sharp.path b n i := w.same n i hn outside
    simp only [fam,liftRow,eq]
  · intro n z hn g mid
    have inner : Between 6 (a.x n) (a.x (n+1)) (liftRow 0 z) := by
      intro i hi
      by_cases eq : i=6
      · subst i
        exact ⟨((w.feasible n (Nat.le_of_lt hn)).1.band 6 (by change 6≤6; decide)).2,
          ((w.feasible (n+1) hn).1.band 6 (by change 6≤6; decide)).1⟩
      · have br := mid i hi
        simpa only [a,Sharp.board,fam,liftRow,ite_eq_right eq] using br
    have back (t : Nat) (eq : EqualOn 6 (liftRow 0 z) (a.x t)) :
        EqualOn 6 z ((fam p b).x t) := by
      intro i hi
      by_cases last : i=6
      · subst i
        have : 3+p ≤ z 6 ∧ z 6 ≤ 3+p := g.1.band 6 (by change 6≤6; decide)
        exact Nat.le_antisymm this.2 this.1
      · simpa only [a,Sharp.board,fam,liftRow,ite_eq_right last] using eq i hi
    exact (w.cover n _ hn (reduce p b g) inner).imp (back n) (back (n+1))

theorem compatible (p : Nat) : Same (fam p false) (fam p true) :=
  ⟨rfl,fun _ _ ↦ rfl,Sharp.same.forward,Sharp.same.back⟩

theorem grade (p : Nat) (b : Bool) : Graded (fam p b) := by
  have test : ∀ i ∈ List.range 4, ∀ j ∈ List.range 4, i < j →
      (¬(i=0 ∨ i=1 ∧ (Sharp.moves b j).1 = 3)) →
      (Sharp.moves b i).2.2 - (Sharp.moves b i).2.1 =
      (Sharp.moves b j).2.2 - (Sharp.moves b j).2.1 := by
    cases b <;> decide
  intro i j lt bd incomparable
  have hj : j < 4 := bd
  exact test i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr hj)
    lt (fun h ↦ incomparable ⟨lt,bd,h⟩)

theorem slack (p : Nat) (b : Bool) : Augmented (fam p b) := by
  intro n hn gu i src hi
  change i < 6 at hi
  simp only [fam,liftRow,ite_eq_right (show ¬i=6 by omega)]
  exact Sharp.slack b n hn gu i src hi

theorem switch (p : Nat) (b : Bool) (n : Nat) :
    shift 6 ((fam p b).src n) ((fam p b).x n) =
    liftRow p (shift 6 ((Sharp.board b).src n) ((Sharp.board b).x n)) := by
  funext i
  by_cases eq : i=6
  · subst i; simp [shift,liftRow,fam]
  · have unpad (x : Row) : liftRow p x i = x i := by simp [liftRow,eq]
    rw [unpad]
    change shift 6 ((Sharp.board b).src n) (liftRow p (Sharp.path b n)) i =
        shift 6 ((Sharp.board b).src n) (Sharp.path b n) i
    unfold shift
    rw [unpad]

theorem success (p : Nat) : Actual (fam p false) Sharp.tests := by
  intro n hn gu
  change Good _ _ (shift 6 _ _)
  rw [switch]
  exact expand p false (Sharp.good n hn gu)

theorem failure (p : Nat) : ¬Actual (fam p true) Sharp.tests := by
  intro ok
  apply Sharp.bad
  intro n hn gu
  have yes := ok n hn gu
  change Good _ _ (shift 6 _ _) at yes
  rw [switch] at yes
  have eq : liftRow 0 (liftRow p (shift 6 ((Sharp.board true).src n)
      ((Sharp.board true).x n))) = shift 6 ((Sharp.board true).src n)
      ((Sharp.board true).x n) := by
    funext i
    by_cases eq : i = 6
    · subst i
      have old : 3 ≤ (Sharp.board true).x n 6 ∧ (Sharp.board true).x n 6 ≤ 3 :=
        ((Sharp.walk true).feasible n (Nat.le_of_lt hn)).1.band 6 (by change 6 ≤ 6; decide)
      simp [liftRow,shift]
      omega
    simp [liftRow,eq]
  have := reduce p true yes
  rw [eq] at this
  exact this

theorem needed (p : Nat) :
    ∃ u v, Selected (fam p false) Sharp.tests u v := by
  apply Classical.byContradiction
  intro empty
  apply failure p
  apply (singleGraph (walk p false) (walk p true) (compatible p)).mpr
  exact ⟨slack p true,fun _ _ _ _ arc ↦ False.elim (empty ⟨_,_,arc⟩)⟩

/-- The lower bound is witnessed at every k, even if all incomparable
events have equal lengths and there is just one exact-count hit. -/
theorem everyK (k : Nat) (h : 3 ≤ k) :
    ∃ p, (fam p false).x 0 (fam p false).d = k ∧
      Walk (fam p false) (cap p) Sharp.tests ∧
      Walk (fam p true) (cap p) Sharp.tests ∧
      (∀ b z, Good (fam p b) Sharp.tests z →
          Between 6 ((fam p b).x 0) ((fam p b).x 4) z) ∧
      Same (fam p false) (fam p true) ∧ Graded (fam p false) ∧ Graded (fam p true) ∧
      Augmented (fam p false) ∧ Augmented (fam p true) ∧
      Actual (fam p false) Sharp.tests ∧ ¬Actual (fam p true) Sharp.tests ∧
      ∃ u v, Selected (fam p false) Sharp.tests u v := by
  let p := k-3
  refine ⟨p,?_,walk p false,walk p true,fun b _ ok ↦ ends p b ok,
    compatible p,grade p false,grade p true,slack p false,slack p true,
    success p,failure p,needed p⟩
  change 3+(k-3) = k
  omega

end SharpFamily
