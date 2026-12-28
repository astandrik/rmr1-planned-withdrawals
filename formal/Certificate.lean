import Init

/-!
A conditional finite certificate. The four inequalities are consequences of
the stated plot floor and rounded percentages. The input calendar and the two
treated-arm floors are empirical premises, not biological claims.
-/
namespace Certificate

abbrev Profile := Nat → Nat

/-- Omitted counts as a function of the number of registry exits. -/
structure Ledger (o : Profile) : Prop where
  zero : o 0 = 0
  cap : ∀ r, o r ≤ 12
  speed : ∀ r s, o r ≤ o s + (r - s)
  at7 : 38 * 16 ≤ 100 * (7 - o 7)
  at23 : 38 * 48 ≤ 100 * (23 - o 23)
  at36 : 38 * 72 ≤ 100 * (36 - o 36)
  at44 : 38 * 87 ≤ 100 * (44 - o 44)

def limit (x : Nat) :=
  min (min (min (min (min x 12) (x-7)) (4 + (x-23))) (8 + (x-36))) (10 + (x-44))

theorem bound (o : Profile) (h : Ledger o) (x : Nat) : o x ≤ limit x := by
  have := h.zero
  have := h.cap x
  have := h.speed x 0
  have := h.speed x 7
  have := h.speed x 23
  have := h.speed x 36
  have := h.speed x 44
  have := h.at7
  have := h.at23
  have := h.at36
  have := h.at44
  unfold limit
  repeat' apply Nat.le_min_of_le_of_le
  all_goals omega

theorem merge {a b c d k : Nat} (ac : a ≤ c+k) (bd : b ≤ d+k) :
    min a b ≤ min c d + k := by omega

theorem sharp : Ledger limit := by
  constructor
  · rfl
  · intro r
    unfold limit
    omega
  · intro r s
    unfold limit
    repeat' apply merge
    all_goals omega
  all_goals decide

/-- Each pair records a stretch length and the number of exits on that stretch. -/
def calendar : List (Nat × Nat) :=
  [(8,0),(1,1),(20,2),(14,3),(10,4),(4,5),(26,6),(25,7),(1,9),(11,10),(22,16),
   (20,17),(13,18),(23,19),(9,20),(7,21),(5,22),(15,23),(1,24),(7,26),(6,27),
   (13,31),(1,33),(6,34),(20,36),(8,37),(14,38),(16,40),(3,41),(1,42),(1,43),
   (21,44),(2,46),(66,47)]

def integral (o : Profile) : List (Nat × Nat) → Nat
  | [] => 0
  | (len,r) :: tail => len * o r + integral o tail

theorem monotone (f g : Profile) (le : ∀ i, f i ≤ g i) (l : List (Nat × Nat)) :
    integral f l ≤ integral g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons p l ih =>
    rcases p with ⟨len,r⟩
    exact Nat.add_le_add (Nat.mul_le_mul_left len (le r)) ih

theorem totals :
    integral (fun r ↦ 50 - r) calendar = 10740 ∧ integral limit calendar = 2361 := by
  decide

theorem certificate (o : Profile) (h : Ledger o) (ctrl treated backup : Nat)
    (c : ctrl ≤ integral (fun r ↦ 50 - r) calendar + integral o calendar)
    (t : 15423 ≤ treated) (b : 13901 ≤ backup) :
    ctrl ≤ 13101 ∧ ctrl + 2322 ≤ treated ∧ ctrl + 800 ≤ backup := by
  have := monotone o limit (bound o h) calendar
  have := totals
  omega

end Certificate
