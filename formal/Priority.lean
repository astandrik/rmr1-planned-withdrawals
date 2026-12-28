import Init

/-!
The nonlinear shift in the priority theorem. Work on calendar columns 0,...,d.
A history up to step n ends just before a pending long move of rank h.
This module isolates two history invariants. FirstSmaller and Decision derive
them from the ordinary event representation, comparability and priority.
-/
namespace Priority

abbrev Row := Nat → Nat

structure System where
  gate : Nat → Nat → Nat
  mono : ∀ i x y, x ≤ y → gate i x ≤ gate i y
  stays : ∀ i x, x ≤ gate i x
  low : Row
  high : Row

structure Valid (s : System) (d : Nat) (x : Row) : Prop where
  base : x 0 = 0
  band : ∀ i, i ≤ d → s.low i ≤ x i ∧ x i ≤ s.high i
  step : ∀ i, i < d → x i ≤ x (i+1) ∧ x (i+1) ≤ s.gate (i+1) (x i)

/-- Counts along the successive retained paths. A pass above rank h has a
tight column identifying that rank. Every long move leaves the suffix raised.
A move raising two adjacent columns is necessarily long on the integer grid. -/
structure History (s : System) (d n h : Nat) (v : Nat → Row) : Prop where
  legal : ∀ t, t ≤ n → Valid s d (v t)
  order : ∀ t u i, t ≤ u → u ≤ n → i ≤ d → v t i ≤ v u i
  inc : ∀ t i, t < n → i ≤ d → v (t+1) i ≤ v t i + 1
  pass : ∀ t i, t < n → i < d → v t i < v (t+1) i → h < v (t+1) i →
    ∃ p, p < d ∧ v t p = v 0 p ∧ v (t+1) i = v 0 p + 1
  long : ∀ t i, t < n → i+1 < d → v t (i+1) < v (t+1) (i+1) →
    (h < v (t+1) (i+1) ∨ v t i < v (t+1) i) →
    ∀ p, i+1 ≤ p → p < d → v 0 p < v (t+1) p

variable {s : System} {d n h : Nat} {v : Nat → Row}

theorem monotone {p : Row} (y : Valid s d p) (i j : Nat) (lt : i ≤ j) (jd : j ≤ d) :
    p i ≤ p j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e]
    exact Nat.le_trans (ih (by omega) (by omega)) (y.step j (by omega)).1

theorem reach (a : History s d n h v) (i m w : Nat) (id : i ≤ d)
    (mn : m ≤ n) (lo : v 0 i < w) (hi : w ≤ v m i) :
    ∃ t, t < m ∧ v t i + 1 = w ∧ v (t+1) i = w := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases earlier : w ≤ v m i
    · obtain ⟨t,g,h1,h2⟩ := ih (by omega) earlier
      exact ⟨t,by omega,h1,h2⟩
    have := a.inc m i mn id
    exact ⟨m,by omega,by omega,by omega⟩

theorem noRepeat (a : History s d n h v) (i t u : Nat) (lt : i < d)
    (tu : t < u) (un : u < n) (up : v u i < v (u+1) i) (high : h < v (u+1) i)
    (old : ∀ j, i ≤ j → j < d → v 0 j < v (t+1) j) : False := by
  obtain ⟨p,pd,eq,rank⟩ := a.pass u i un lt up high
  by_cases ip : i ≤ p
  · have := old p ip pd
    have := a.order (t+1) u p tu (by omega) (by omega)
    omega
  · have := monotone (a.legal 0 (by omega)) p i (by omega) (by omega)
    have := old i (by omega) lt
    have := a.order (t+1) u i tu (by omega) (by omega)
    omega

/-- Lowering both arguments of an internal step cannot fail in such a history. -/
theorem internal (a : History s d n h v) (i : Nat) (id : i+1 < d)
    (free : v 0 i < v n i) (rank : h ≤ v n i) :
    v n (i+1) - 1 ≤ s.gate (i+1) (v n i - 1) := by
  apply Classical.byContradiction
  intro fail
  have unchanged := s.stays (i+1) (v n i - 1)
  have first := (a.legal 0 (by omega)).step i (by omega)
  have monot := s.mono (i+1) (v 0 i) (v n i - 1) (by omega)
  obtain ⟨u,un,ur,ue⟩ :=
    reach a (i+1) n (v n (i+1)) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨t,tu,tr,te⟩ :=
    reach a (i+1) u (v u (i+1)) (by omega) (by omega) (by omega) (by omega)
  refine noRepeat a (i+1) t u id tu un (by omega) (by omega) ?_
  apply a.long t i (by omega) id (by omega)
  by_cases big : h < v (t+1) (i+1)
  · exact .inl big
  · right
    have pre := (a.legal t (by omega)).step i (by omega)
    have post := (a.legal (t+1) (by omega)).step i (by omega)
    by_cases rise : v t i < v (t+1) i
    · exact rise
    · have := s.mono (i+1) (v (t+1) i) (v n i - 1) (by omega)
      omega


def shift (d b : Nat) (x : Row) : Row :=
  fun i ↦ if b ≤ i ∧ i < d then x i - 1 else x i

/-- All transitions and bands for the candidate shifted mask, including H. -/
theorem validShift (a : History s d n h v) (b : Nat) (pos : 0 < b) (bd : b < d)
    (terminal : v 0 d = v n d) (here : h ≤ v n b) (jump : v n (b-1) < v n b)
    (slack : ∀ i, b ≤ i → i < d → v 0 i < v n i) :
    Valid s d (shift d b (v n)) ∧ shift d b (v n) d = v n d := by
  have x := a.legal n (by omega)
  have p := a.legal 0 (by omega)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · simp [shift,Nat.not_le.mpr pos,x.base]
  · intro i id
    have := p.band i id
    have := x.band i id
    unfold shift
    split
    · have := slack i (by omega) (by omega)
      omega
    · omega
  · intro i id
    have before := x.step i id
    by_cases cut : b = i+1
    · subst b
      simp only [Nat.add_sub_cancel] at jump
      unfold shift
      rw [ite_eq_right (show ¬(i+1 ≤ i ∧ i < d) by omega)]
      rw [ite_eq_left (show i+1 ≤ i+1 ∧ i+1 < d by omega)]
      omega
    by_cases early : i+1 < b
    · unfold shift
      rw [ite_eq_right (show ¬(b ≤ i ∧ i < d) by omega)]
      rw [ite_eq_right (show ¬(b ≤ i+1 ∧ i+1 < d) by omega)]
      exact before
    have gap := slack i (by omega) id
    unfold shift
    rw [ite_eq_left (show b ≤ i ∧ i < d by omega)]
    by_cases endstep : i+1 = d
    · rw [ite_eq_right (show ¬(b ≤ i+1 ∧ i+1 < d) by omega)]
      have base := p.step i id
      have grow := s.mono (i+1) (v 0 i) (v n i-1) (by omega)
      have same : v 0 (i+1) = v n (i+1) := by rwa [endstep]
      omega
    · rw [ite_eq_left (show b ≤ i+1 ∧ i+1 < d by omega)]
      have ge := monotone x b i (by omega) (by omega)
      exact ⟨by omega,internal a i (by omega) gap (by omega)⟩
  · simp [shift]

end Priority
