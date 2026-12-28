import Priority

/-!
The ordinary feasibility test and the construction of the event order are
inputs. No passing theorem or long-move suffix invariant is assumed.
A sequence includes all of its later moves. It may occupy a calendar with
empty dates, so the long/short distinction is in actual days.
-/
open Priority
namespace FirstSmaller

/-- One fixed ordered list. Events are indexed by their position in the list. -/
structure Schedule where
  d : Nat
  count : Nat
  law : System
  x : Nat → Row
  rank : Row
  dest : Row
  src : Row
  before : Nat → Nat → Prop

variable {a : Schedule}

def Long (a : Schedule) (t : Nat) : Prop := a.dest t + 1 < a.src t
def Guard (a : Schedule) (t : Nat) : Prop := Long a t ∧ a.src t < a.d
def Ready (a : Schedule) (t u : Nat) : Prop := ∀ i, a.before i u → i < t

/-- This is the relaxed suffix test, expressed without shifted paths. -/
def Extra (a : Schedule) (t u : Nat) : Prop :=
  Guard a u → ∀ p, a.src u ≤ p → p < a.d → a.x 0 p < a.x t p

/-- Ordinary transitions, ordinary precedences and the augmented priority rule.
Comparability is only required for a guarded move versus a unit move. -/
structure Run (a : Schedule) : Prop where
  legal : ∀ t, t ≤ a.count → Valid a.law a.d (a.x t)
  positions : ∀ t, t < a.count →
    0 < a.dest t ∧ a.dest t < a.src t ∧ a.src t ≤ a.d
  block : ∀ t i, t < a.count → a.dest t ≤ i → i < a.src t →
    a.x t i + 1 = a.rank t ∧ a.x (t+1) i = a.rank t
  same : ∀ t i, t < a.count → (i < a.dest t ∨ a.src t ≤ i) → a.x (t+1) i = a.x t i
  atSrc : ∀ t, t < a.count → a.rank t ≤ a.x t (a.src t)
  precedes : ∀ i j, a.before i j → i < j ∧ a.rank i ≤ a.rank j
  comp : ∀ i j, i < a.count → j < a.count → ¬Long a i → Guard a j →
    a.before i j ∨ a.before j i
  passExtra : ∀ t, t < a.count → Extra a t t
  priority : ∀ t u, t ≤ u → u < a.count → Ready a t u → Extra a t u →
    a.rank t ≤ a.rank u

theorem earliest (P : Nat → Prop) (lo hi : Nat) (le : lo ≤ hi) (ok : P hi) :
    ∃ j, lo ≤ j ∧ j ≤ hi ∧ P j ∧ ∀ i, lo ≤ i → i < j → ¬P i := by
  classical
  have search : ∀ n, (∃ i, lo ≤ i ∧ i ≤ n ∧ P i) →
      ∃ j, lo ≤ j ∧ j ≤ n ∧ P j ∧ ∀ i, lo ≤ i → i < j → ¬P i := by
    intro n
    induction n with
    | zero =>
      rintro ⟨j,h1,h2,h3⟩
      exact ⟨j,h1,h2,h3,by intros; omega⟩
    | succ u ih =>
      rintro ⟨j,h1,h2,h3⟩
      by_cases old : ∃ i, lo ≤ i ∧ i ≤ u ∧ P i
      · obtain ⟨i,g,f,v,e⟩ := ih old
        exact ⟨i,g,by omega,v,e⟩
      · refine ⟨j,h1,h2,h3,?_⟩
        intro i fi ij yes
        exact old ⟨i,fi,by omega,yes⟩
  exact search hi ⟨hi,le,by omega,ok⟩

theorem change (r : Run a) (t i : Nat) (ht : t < a.count) :
    a.x (t+1) i = a.x t i ∨
    (a.dest t ≤ i ∧ i < a.src t ∧ a.x t i + 1 = a.rank t ∧ a.x (t+1) i = a.rank t) := by
  by_cases cond : i < a.dest t ∨ a.src t ≤ i
  · exact .inl (r.same t i ht cond)
  · exact .inr ⟨by omega,by omega,r.block t i ht (by omega) (by omega)⟩

theorem nondecreasing (r : Run a) (t u i : Nat) (le : t ≤ u) (ok : u ≤ a.count) :
    a.x t i ≤ a.x u i := by
  induction u with
  | zero => simp [show t = 0 by omega]
  | succ u ih =>
    by_cases final : t = u+1
    · simp [final]
    · have := change r u i ok
      have := ih (by omega) (by omega)
      omega

theorem higherLong (r : Run a) (i j : Nat) (ij : i < j) (hj : j < a.count)
    (higher : a.rank j < a.rank i) (guard : Guard a j) : Long a i := by
  apply Classical.byContradiction
  intro small
  rcases r.comp i j (by omega) hj small guard with h|h
  · have := r.precedes i j h
    omega
  · have := r.precedes j i h
    omega

/-- A long move leaves slack at every column from its destination up to d-1. -/
theorem raised (r : Run a) (i : Nat) (hi : i < a.count) (len : Long a i)
    (p : Nat) (h : a.dest i ≤ p) (lt : p < a.d) : a.x 0 p < a.x (i+1) p := by
  by_cases inside : p < a.src i
  · have := r.block i p hi h inside
    have := nondecreasing r 0 i p (by omega) (by omega)
    omega
  · have slack := r.passExtra i hi ⟨len,by omega⟩ p (by omega) lt
    have := r.same i p hi (.inr (by omega))
    omega


/-- If a chosen step passes a lower rank, the first later lower rank has no
ordinary predecessor left. Hence there is a column blocking its relaxed test. -/
theorem blocked (r : Run a) (t j : Nat) (le : t ≤ j) (hj : j < a.count)
    (small : a.rank j < a.rank t)
    (first : ∀ i, t ≤ i → i < j → ¬ a.rank i < a.rank t) :
    Guard a j ∧ ∃ p, a.src j ≤ p ∧ p < a.d ∧ a.x t p = a.x 0 p := by
  have ready : Ready a t j := by
    intro i dep
    have h := r.precedes i j dep
    apply Classical.byContradiction
    intro bad
    exact first i (by omega) h.1 (by omega)
  have no : ¬ Extra a t j := fun f ↦ Nat.not_le_of_lt small (r.priority t j le hj ready f)
  have gu : Guard a j := by
    apply Classical.byContradiction
    intro fail
    exact no (fun test ↦ False.elim (fail test))
  refine ⟨gu,?_⟩
  apply Classical.byContradiction
  intro fail
  apply no
  intro _ p sp pd
  have v := nondecreasing r 0 t p (by omega) (by omega)
  apply Nat.lt_of_le_of_ne v
  exact fun e ↦ fail ⟨p,sp,pd,e.symm⟩

/-- Each initially tight column of the first skipped rank identifies the
passing rank. No appeal to an exact successful order is needed. -/
theorem pinpoint (r : Run a) (t j : Nat) (le : t ≤ j) (hj : j < a.count)
    (small : a.rank j < a.rank t)
    (first : ∀ i, t ≤ i → i < j → ¬ a.rank i < a.rank t)
    (p : Nat) (tail : a.src j ≤ p) (pd : p < a.d) (tight : a.x t p = a.x 0 p) :
    a.rank t = a.x 0 p + 1 := by
  have lt : t < j := by
    by_cases e : j = t
    · subst j
      omega
    omega
  have ht : t < a.count := by omega
  have guard := (blocked r t j le hj small first).1
  have long := higherLong r t j lt hj small guard
  have above : p < a.src t := by
    apply Classical.byContradiction
    intro bad
    have := r.passExtra t ht ⟨long,by omega⟩ p (by omega) pd
    omega
  have own := r.positions t ht
  have inblock := r.block t (a.src t - 1) ht (by omega) (by omega)
  have upper := monotone (r.legal t (by omega)) p (a.src t - 1) (by omega) (by omega)
  have strict := r.passExtra j hj guard p tail pd
  obtain ⟨step,lower,high,up,prev⟩ :=
    earliest (fun i ↦ a.x 0 p < a.x i p) t j le strict
  cases step with
  | zero => omega
  | succ u =>
    have tu : t ≤ u := by
      by_cases eq : t = u+1
      · subst t
        omega
      omega
    have old : a.x u p ≤ a.x 0 p :=
      Nat.le_of_not_gt (prev u (by omega) (by omega))
    have missed := first u (by omega) (by omega)
    rcases change r u p (by omega) with same|rise
    · omega
    · omega

theorem passing (r : Run a) (t n : Nat) (tn : t < n)
    (hn : n < a.count) (high : a.rank n < a.rank t) :
    ∃ p, p < a.d ∧ a.x t p = a.x 0 p ∧ a.rank t = a.x 0 p + 1 := by
  obtain ⟨j,le,bound,small,first⟩ :=
    earliest (fun i ↦ a.rank i < a.rank t) t n (by omega) high
  have hj : j < a.count := by omega
  obtain ⟨_,p,sp,pd,eq⟩ := blocked r t j le hj small first
  exact ⟨p,pd,eq,pinpoint r t j le hj small first p sp pd eq⟩

/-- Derive the two previously assumed history invariants and supply them
together to the independent shifted-mask lemma. -/
theorem history (r : Run a) (n : Nat) (hn : n < a.count) (g : Guard a n) :
    History a.law a.d n (a.rank n) a.x := by
  constructor
  · intro t le
    exact r.legal t (by omega)
  · intro t u i le hu _
    exact nondecreasing r t u i le (by omega)
  · intro t i tn _
    have := change r t i (by omega)
    omega
  · intro t i tn _ gain high
    have c := change r t i (by omega)
    rw [show a.x (t+1) i = a.rank t by omega]
    exact passing r t n tn hn (by omega)
  · intro t i tn _ up reason j h le
    have c := change r t (i+1) (by omega)
    have q := change r t i (by omega)
    apply raised r t (by omega) _ j (by omega) le
    cases reason with
    | inl big => exact higherLong r t n tn hn (by omega) g
    | inr both =>
      unfold Long
      omega

theorem allShifts (r : Run a) (n : Nat) (hn : n < a.count) (g : Guard a n) :
    Valid a.law a.d (shift a.d (a.src n) (a.x n)) ∧
    shift a.d (a.src n) (a.x n) a.d = a.x n a.d := by
  have fixed : ∀ i, i ≤ n → a.x 0 a.d = a.x i a.d := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro h
      have := r.positions i (by omega)
      rw [r.same i a.d (by omega) (.inr (by omega))]
      exact ih (by omega)
  have loc := r.positions n hn
  have x := r.block n (a.src n - 1) hn (by omega) (by omega)
  have y := r.atSrc n hn
  exact validShift (history r n hn g) (a.src n) (by omega) g.2 (fixed n (by omega))
    y (by omega) (r.passExtra n hn g)

end FirstSmaller
