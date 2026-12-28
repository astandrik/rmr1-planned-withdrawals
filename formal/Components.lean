import Exchange

/-!
Weighted L1 components at the largest possible number of survivors.
Weights are nonnegative integer sums over the stretches between occupied dates.
-/
open Exchange
namespace Components

def dist (w p q : Trace) : Nat → Nat
  | 0 => 0
  | n+1 => dist w p q n + w n * ((p n - q n) + (q n - p n))

def close (b : Rules) (d k t : Nat) (w p q : Trace) : Prop :=
  Fits b d p ∧ Fits b d q ∧ p d = k ∧ q d = k ∧ dist w p q d ≤ t

variable {p q w : Trace} {d k t : Nat} {b : Rules}

theorem cost (w p : Trace) (j n : Nat) :
    dist w p (raise p j) n = if j < n then w j else 0 := by
  induction n with
  | zero => simp [dist]
  | succ i ih =>
    rw [dist,ih]
    by_cases hj : j = i
    · subst j
      simp [raise]
    · rw [show raise p j i = p i by simp [raise,Ne.symm hj]]
      simp only [Nat.sub_self,Nat.add_zero,Nat.mul_zero]
      split <;> split <;> omega

theorem obstruction (w p q : Trace) (j d : Nat) (lt : j < d) (ne : p j ≠ q j) :
    w j ≤ dist w p q d := by
  induction d with
  | zero => omega
  | succ i ih =>
    rw [dist]
    by_cases h : j = i
    · subst j
      have a : 1 ≤ p i - q i + (q i - p i) := by omega
      have := Nat.mul_le_mul_left (w i) a
      rw [Nat.mul_one] at this
      omega
    · have := ih (by omega)
      omega

theorem partition (hp : Fits b d p) (hq : Fits b d q) (ep : p d = k) (eq : q d = k) :
    Link (close b d k t w) p q ↔ ∀ i, i < d → w i > t → p i = q i := by
  constructor
  · intro link i lt hv
    clear hp hq ep eq
    induction link with
    | refl => rfl
    | rev _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | @edge x y g =>
      obtain ⟨_,_,_,_,bound⟩ := g
      apply Classical.byContradiction
      intro ne
      have := obstruction w x y i d lt ne
      omega
  · intro agree
    have walk1 := walk (fun i ↦ i < d ∧ w i > t) k hp hq ep eq
      (fun i h ↦ agree i h.1 h.2)
    clear hp hq ep eq agree
    induction walk1 with
    | refl => exact .refl _
    | rev _ ih => exact .rev ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | edge g =>
      obtain ⟨hr,hs,er,es,j,_,jd,free,move⟩ := g
      apply Link.edge
      refine ⟨hr,hs,er,es,?_⟩
      rw [move,cost,ite_eq_left jd]
      omega

end Components
