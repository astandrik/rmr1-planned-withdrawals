import Init

/-!
Monotone integer paths on the occupied-date calendar. Coordinate zero precedes
the first occupied date. Above the last index all paths stay constant.
-/
namespace Exchange

abbrev Trace := Nat → Nat

/-- The gate at index i constrains the incoming step from i-1 to i. -/
structure Rules where
  low : Trace
  high : Trace
  gate : Nat → Nat → Nat
  mono : ∀ i x y, x ≤ y → gate i x ≤ gate i y
  room : ∀ i x, x < gate i x

structure Fits (b : Rules) (d : Nat) (p : Trace) : Prop where
  first : p 0 = 0
  flat : ∀ i, d ≤ i → p i = p d
  bands : ∀ i, i ≤ d → b.low i ≤ p i ∧ p i ≤ b.high i
  grows : ∀ i, p i ≤ p (i + 1)
  caps : ∀ i, i < d → p (i + 1) ≤ b.gate (i + 1) (p i)

def raise (p : Trace) (j : Nat) : Trace := fun i ↦ if i = j then p i + 1 else p i

def under (p q : Trace) : Prop := ∀ i, p i ≤ q i

/-- An undirected walk whose edges may be specified in one orientation. -/
inductive Link (edge : Trace → Trace → Prop) : Trace → Trace → Prop
  | refl (p) : Link edge p p
  | edge {p q} : edge p q → Link edge p q
  | rev {p q} : Link edge p q → Link edge q p
  | trans {p q r} : Link edge p q → Link edge q r → Link edge p r

variable {b : Rules} {d : Nat} {p q : Trace}

theorem join (hp : Fits b d p) (hq : Fits b d q) :
    Fits b d (fun i ↦ max (p i) (q i)) := by
  constructor
  · simp [hp.first, hq.first]
  · intro i hi
    simp [hp.flat i hi, hq.flat i hi]
  · intro i hi
    have := hp.bands i hi
    have := hq.bands i hi
    omega
  · intro i
    have := hp.grows i
    have := hq.grows i
    omega
  · intro i hi
    have := hp.caps i hi
    have := hq.caps i hi
    have := b.mono (i+1) (p i) (max (p i) (q i)) (by omega)
    have := b.mono (i+1) (q i) (max (p i) (q i)) (by omega)
    omega

theorem toEnd (hp : Fits b d p) (i j : Nat) (h : i ≤ j) : p i ≤ p j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    by_cases hi : i = j + 1
    · simp [hi]
    exact Nat.le_trans (ih (by omega)) (hp.grows j)

theorem clipped (hp : Fits b d p) (hq : Fits b d q) :
    Fits b d (fun i ↦ min (q i) (p d)) := by
  constructor
  · simp [hq.first]
  · intro i hi
    simp [hq.flat i hi]
  · intro i hi
    have := hp.bands i hi
    have := hq.bands i hi
    have := toEnd hp i d hi
    omega
  · intro i
    have := hq.grows i
    omega
  · intro i hi
    by_cases h : q i ≤ p d
    · rw [Nat.min_eq_left h]
      have := hq.caps i hi
      omega
    · rw [Nat.min_eq_right (by omega : p d ≤ q i)]
      have := b.room (i+1) (p d)
      omega

/-- A deficient column at the start of a positive step can be increased, or
the search can continue to its left. The right neighbor need not be deficient. -/
theorem seek (hp : Fits b d p) (hq : Fits b d q) (le : under p q)
    (j : Nat) (hj : j < d) (gap : p j < q j) (rise : p j < p (j+1)) :
    ∃ i, i + 1 < d ∧ p (i+1) < q (i+1) ∧ p (i+1) < p (i+2) ∧
      p (i+1) < b.gate (i+1) (p i) := by
  induction j with
  | zero => simp [hp.first, hq.first] at gap
  | succ j ih =>
    by_cases h : p (j+1) < b.gate (j+1) (p j)
    · exact ⟨j,hj,gap,rise,h⟩
    have x := hp.caps j (by omega)
    have y := hq.caps j (by omega)
    have r := b.room (j+1) (p j)
    have z : p j ≠ q j := by
      intro he
      rw [← he] at y
      omega
    have := le j
    exact ih (by omega) (by omega) (by omega)

theorem findRise (hp : Fits b d p) (hq : Fits b d q) (le : under p q)
    (ne : p ≠ q) (last : p d = q d) :
    ∃ j, j < d ∧ p j < q j ∧ p j < p (j+1) := by
  apply Classical.byContradiction
  intro no
  have eq : ∀ i k, i+k=d → p i = q i := by
    intro i k
    induction k generalizing i with
    | zero =>
      intro e
      have h : i = d := by omega
      rwa [h]
    | succ k ih =>
      intro e
      have := ih (i+1) (by omega)
      have := le i
      have := hq.grows i
      by_cases ht : p i = q i
      · exact ht
      exact False.elim (no ⟨i,by omega,by omega,by omega⟩)
  apply ne
  funext i
  by_cases hi : i ≤ d
  · exact eq i (d-i) (by omega)
  · rw [hp.flat i (by omega), hq.flat i (by omega), last]

theorem up (hp : Fits b d p) (hq : Fits b d q) (le : under p q)
    (ne : p ≠ q) (last : p d = q d) :
    ∃ j, 0 < j ∧ j < d ∧ p j < q j ∧ Fits b d (raise p j) ∧ under (raise p j) q := by
  obtain ⟨j,hj,gap,rise⟩ := findRise hp hq le ne last
  obtain ⟨i,hi,hg,hn,hc⟩ := seek hp hq le j hj gap rise
  refine ⟨i+1,by omega,hi,hg,?_,?_⟩
  · constructor
    · simp [raise, hp.first]
    · intro t ht
      have := hp.flat t ht
      simp only [raise]
      split <;> split <;> omega
    · intro t ht
      have := hp.bands t ht
      have := hq.bands t ht
      simp only [raise]
      split
      · subst t
        omega
      · omega
    · intro t
      have := hp.grows t
      simp only [raise]
      by_cases h : t = i+1
      · subst t
        simp
        exact hn
      · rw [ite_eq_right h]
        split <;> omega
    · intro t ht
      by_cases h : t = i
      · subst t
        simp [raise]
        omega
      · refine Nat.le_trans (m := p (t+1)) ?_ ?_
        · simp [raise,h]
        · apply Nat.le_trans (hp.caps t ht)
          apply b.mono
          simp only [raise]
          split <;> omega
  · intro t
    simp only [raise]
    split
    · subst t
      omega
    · exact le t


def diff (p q : Trace) : Nat → Nat
  | 0 => 0
  | n+1 => diff p q n + (q n - p n)

theorem decreases (i : Nat) (h : p i < q i) (n : Nat) :
    diff (raise p i) q n + (if i < n then 1 else 0) = diff p q n := by
  induction n with
  | zero => simp [diff]
  | succ n ih =>
    simp only [diff]
    by_cases hi : i = n
    · subst i
      simp [raise] at ih ⊢
      omega
    · have : raise p i n = p n := by simp [raise, Ne.symm hi]
      rw [this]
      split at ih <;> split <;> omega

/-- Fixing any selection of coordinates does not obstruct the elementary path. -/
def Move (b : Rules) (d k : Nat) (frozen : Nat → Prop) (p q : Trace) : Prop :=
  Fits b d p ∧ Fits b d q ∧ p d = k ∧ q d = k ∧
  ∃ j, 0 < j ∧ j < d ∧ ¬frozen j ∧ q = raise p j

theorem walkUp (frozen : Nat → Prop) (k : Nat) (hp : Fits b d p) (hq : Fits b d q)
    (ep : p d = k) (eq : q d = k) (le : under p q)
    (agree : ∀ i, frozen i → p i = q i) : Link (Move b d k frozen) p q := by
  suffices z : ∀ n p, diff p q d < n → Fits b d p → p d = k → under p q →
      (∀ i, frozen i → p i = q i) → Link (Move b d k frozen) p q by
    exact z (diff p q d + 1) p (by omega) hp ep le agree
  intro n
  induction n with
  | zero => intro v h; omega
  | succ n ih =>
    intro v hv hvf ev lv av
    by_cases same : v = q
    · subst v
      exact .refl q
    obtain ⟨j,jp,jd,g,fit,lt⟩ := up hvf hq lv same (ev.trans eq.symm)
    have free : ¬frozen j := by
      intro bad
      have := av j bad
      omega
    have ends : raise v j d = k := by simp [raise,show d ≠ j by omega,ev]
    have dec := decreases j g d
    simp only [jd, ite_true] at dec
    refine .trans (.edge ⟨hvf,fit,ev,ends,j,jp,jd,free,rfl⟩)
      (ih (raise v j) (by omega) fit ends lt ?_)
    intro i fix
    have h : i ≠ j := by
      intro H
      subst i
      contradiction
    simp [raise,h,av i fix]

theorem walk (frozen : Nat → Prop) (k : Nat) (hp : Fits b d p) (hq : Fits b d q)
    (ep : p d = k) (eq : q d = k) (agree : ∀ i, frozen i → p i = q i) :
    Link (Move b d k frozen) p q := by
  have fit := join hp hq
  have last : max (p d) (q d) = k := by omega
  refine .trans (walkUp frozen k hp fit ep last ?_ ?_)
    (.rev (walkUp frozen k hq fit eq last ?_ ?_))
  · intro i; exact Nat.le_max_left _ _
  · intro i f; simp [agree i f]
  · intro i; exact Nat.le_max_right _ _
  · intro i f; simp [agree i f]

theorem coordinateFixed (frozen : Nat → Prop) (k : Nat)
    (s : Link (Move b d k frozen) p q) (i : Nat) (f : frozen i) : p i = q i := by
  induction s with
  | refl => rfl
  | rev _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | edge h =>
    obtain ⟨_,_,_,_,j,_,_,free,e⟩ := h
    have ne : i ≠ j := by intro h; subst i; contradiction
    simp [e,raise,ne]

end Exchange
