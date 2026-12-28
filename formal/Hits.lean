import LastArrow

/-!
Compilation of exact hits. The equivalence holds for arbitrary rows,
including shifted rows, even when the row is outside the ordinary table.
A list allows repeated constraints and separate witnesses in overlapping
windows. Unary bounds at the two endpoints are part of the compilation.
-/

open Priority FirstSmaller Singleton LastArrow
namespace Hits

structure Test where
  lo : Nat
  hi : Nat
  level : Nat
  valid : lo ≤ hi

def insert (s : System) (t : Test) : System where
  low i := if i = t.hi then max (s.low i) t.level else s.low i
  high i := if i = t.lo then min (s.high i) t.level else s.high i
  gate i x := if t.lo < i ∧ i ≤ t.hi ∧ x < t.level then min (s.gate i x) t.level
              else s.gate i x
  mono := by
    intro i x y xy
    have := s.mono i x y xy
    split <;> split <;> omega
  stays := by
    intro i x
    have := s.stays i x
    split <;> omega

def compile (s : System) : List Test → System
  | [] => s
  | t::ts => insert (compile s ts) t

def demands (ts : List Test) : Demand :=
  fun u v l ↦ ∃ t ∈ ts, t.lo = u ∧ t.hi = v ∧ t.level = l

variable {t : Test} {d : Nat} {x : Row} {s : System} {ts : List Test}

theorem unpack (ok : Valid (insert s t) d x) (bound : t.hi ≤ d) :
    Valid s d x ∧ Hit x t.lo t.hi t.level := by
  have valid : Valid s d x := by
    constructor
    · exact ok.base
    · intro i hi
      have := ok.band i hi
      simp only [insert] at this
      split at this <;> split at this <;> omega
    · intro i hi
      have := ok.step i hi
      simp only [insert] at this
      split at this <;> omega
  refine ⟨valid,?_⟩
  have le := t.valid
  have high := (ok.band t.lo (by omega)).2
  have low := (ok.band t.hi bound).1
  simp only [insert,ite_true] at low high
  obtain ⟨j,lj,jh,above,prev⟩ :=
    earliest (fun i ↦ t.level ≤ x i) t.lo t.hi le (by omega)
  refine ⟨j,lj,jh,?_⟩
  by_cases start : j = t.lo
  · subst j; omega
  cases j with
  | zero => omega
  | succ i =>
    have prior : x i < t.level := Nat.lt_of_not_ge (prev i (by omega) (by omega))
    have cap := (ok.step i (by omega)).2
    have inside : t.lo < i+1 ∧ i+1 ≤ t.hi ∧ x i < t.level := ⟨by omega,jh,prior⟩
    simp only [insert,ite_eq_left inside] at cap
    omega

theorem pack (ok : Valid s d x) (bound : t.hi ≤ d) (hit : Hit x t.lo t.hi t.level) :
    Valid (insert s t) d x := by
  obtain ⟨j,lj,jh,eq⟩ := hit
  constructor
  · exact ok.base
  · intro i hi
    obtain ⟨l,u⟩ := ok.band i hi
    have first := Priority.monotone ok t.lo j lj (by omega)
    have last := Priority.monotone ok j t.hi jh bound
    simp only [insert]
    constructor
    · split
      · subst i; omega
      · exact l
    · split
      · subst i; omega
      · exact u
  · intro i hi
    obtain ⟨a,h⟩ := ok.step i hi
    refine ⟨a,?_⟩
    simp only [insert]
    split
    · rename_i cut
      by_cases before : j ≤ i
      · have := Priority.monotone ok j i before (by omega)
        omega
      have := Priority.monotone ok (i+1) j (by omega) (by omega)
      omega
    · exact h

theorem faithful (bound : ∀ t ∈ ts, t.hi ≤ d) :
    Valid (compile s ts) d x ↔ Valid s d x ∧ ∀ t ∈ ts, Hit x t.lo t.hi t.level := by
  induction ts with
  | nil => simp [compile]
  | cons t ts ih =>
    have ht := bound t (by simp)
    have tail := ih (fun z hz ↦ bound z (by simp [hz]))
    rw [compile,show Valid (insert (compile s ts) t) d x ↔
      Valid (compile s ts) d x ∧ Hit x t.lo t.hi t.level from
        ⟨fun a ↦ unpack a ht, fun a ↦ pack a.1 ht a.2⟩,tail]
    simp [and_left_comm,and_comm]

theorem anyRow (a : Schedule) (bound : ∀ t ∈ ts, t.hi ≤ a.d) :
    Valid (compile a.law ts) a.d x ↔ Good a (demands ts) x := by
  rw [faithful bound]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨v,?_⟩
    rintro _ _ _ ⟨t,ht,rfl,rfl,rfl⟩
    exact h t ht
  · rintro ⟨v,h⟩
    exact ⟨v,fun t ht ↦ h _ _ _ ⟨t,ht,rfl,rfl,rfl⟩⟩

theorem shiftedOrders {a : Schedule} {c : Row} (w : Walk a c (demands ts)) :
    (∀ n, n < a.count → Guard a n →
      Valid (compile a.law ts) a.d (shift a.d (a.src n) (a.x n))) ↔
        Augmented a ∧ Ordered a (demands ts) := by
  have bound : ∀ t ∈ ts, t.hi ≤ a.d :=
    fun t ht ↦ w.bounds _ _ _ ⟨t,ht,rfl,rfl,rfl⟩
  simp only [anyRow a bound]
  exact exactOrders w

end Hits
