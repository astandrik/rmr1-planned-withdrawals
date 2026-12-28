import OneEdge

/-! Fixed-date sharpness witness. Dates 1,3,4,4,6,6, horizon 6.
One hit of level 1 on [3,4]. The reference order moves ranks 1213.
The second order 1231 passes slack but not the exact shift.
Both walks start at the least feasible row and end at the greatest. -/

open Priority FirstSmaller Singleton Fixed OneEdge
namespace Sharp

def cap (i : Nat) := if i = 1 ∨ i = 3 then 1 else if i = 4 ∨ i = 6 then 2 else 0
def law : System where
  gate i x := x + cap i
  stays := by intros; omega
  mono := by intros; omega
  low i := if i = 6 then 3 else 0
  high _ := 3

def tests : Demand := fun u v l ↦ u = 3 ∧ v = 4 ∧ l = 1

def row (y z u : Nat) : Row := fun i ↦
  (if y ≤ i then 1 else 0) + (if z ≤ i then 1 else 0) + (if u ≤ i then 1 else 0)

def path (late : Bool) : Nat → Row
  | 0 => row 4 6 6
  | 1 => row 3 6 6
  | 2 => row 3 4 6
  | 3 => if late then row 3 4 4 else row 1 4 6
  | _ => row 1 4 4

def moves (late : Bool) : Nat → Label
  | 0 => (1,3,4)
  | 1 => (2,4,6)
  | 2 => if late then (3,4,6) else (1,1,3)
  | _ => if late then (1,1,3) else (3,4,6)

def board (late : Bool) : Schedule where
  d := 6
  count := 4
  law := law
  x := path late
  rank i := (moves late i).1
  dest i := (moves late i).2.1
  src i := (moves late i).2.2
  before i j := i < j ∧ j < 4 ∧ (i = 0 ∨ (i = 1 ∧ (moves late j).1 = 3))

def check (x : Row) : Prop :=
  x 0 = 0 ∧ (∀ i ∈ List.range 7, law.low i ≤ x i ∧ x i ≤ law.high i) ∧
  (∀ i ∈ List.range 6, x i ≤ x (i+1) ∧ x (i+1) ≤ x i + cap (i+1)) ∧
  (x 3 = 1 ∨ x 4 = 1)

instance (x : Row) : Decidable (check x) := by
  unfold check
  infer_instance

theorem checkIff (late : Bool) (x : Row) :
    check x ↔ Good (board late) tests x := by
  constructor
  · rintro ⟨zero,band,step,hit⟩
    refine ⟨⟨zero,?_,?_⟩,?_⟩
    · intro i hi
      exact band i (List.mem_range.mpr (by change i ≤ 6 at hi; omega))
    · intro i hi
      exact step i (List.mem_range.mpr hi)
    · rintro u v l ⟨rfl,rfl,rfl⟩
      rcases hit with h|h
      · exact ⟨3,by decide,by decide,h⟩
      · exact ⟨4,by decide,by decide,h⟩
  · rintro ⟨h,t⟩
    refine ⟨h.base,?_,?_,?_⟩
    · intro i hi
      have := List.mem_range.mp hi
      exact h.band i (by change i ≤ 6; omega)
    · intro i hi
      exact h.step i (List.mem_range.mp hi)
    · obtain ⟨i,lo,hi,val⟩ := t 3 4 1 ⟨rfl,rfl,rfl⟩
      rcases (show i = 3 ∨ i = 4 by omega) with rfl|rfl <;> omega

def table (a : Schedule) : Prop :=
  (∀ t ∈ List.range 5, check (a.x t)) ∧
  ∀ t ∈ List.range 4,
    (0 < a.dest t ∧ a.dest t < a.src t ∧ a.src t ≤ 6) ∧
    (a.src t ≤ a.dest t + 2 ∧ cap (a.dest t+1) = 0 ∨ a.src t = a.dest t+1) ∧
    (∀ i ∈ List.range 7,
      if a.dest t ≤ i ∧ i < a.src t then
        a.x t i + 1 = a.rank t ∧ a.x (t+1) i = a.rank t
      else a.x (t+1) i = a.x t i) ∧
    (a.dest t+1 < a.src t ∧ a.src t < 6 →
       ∀ i ∈ List.range 6, a.src t ≤ i → a.x 0 i < a.x t i) ∧
    (¬ a.dest t+1 < a.src t → t=0) ∧
    (a.dest t+1 < a.src t → 0<t) ∧
    1 ≤ a.rank t

instance (a : Schedule) : Decidable (table a) := by
  unfold table
  infer_instance

set_option maxRecDepth 2800 in
theorem audited (late : Bool) : table (board late) := by
  cases late <;> decide

theorem beyond (late : Bool) (n i : Nat) (hi : 6 < i) : path late n i = 3 := by
  have x1 : 1 ≤ i := by omega
  have x3 : 3 ≤ i := by omega
  have x4 : 4 ≤ i := by omega
  have x6 : 6 ≤ i := by omega
  unfold path
  split <;> cases late <;> simp [row,x1,x3,x4,x6]

theorem betweenEnds (late : Bool) {z : Row} (g : Good (board late) tests z) :
    Between 6 (path late 0) (path late 4) z := by
  obtain ⟨q,l,h,x⟩ := g.2 3 4 1 ⟨rfl,rfl,rfl⟩
  have valid : Valid law 6 z := g.1
  intro i hi
  have bounds := valid.band i hi
  have zero := valid.base
  simp only [law] at bounds
  simp only [path,row]
  by_cases a : i < 4
  · have := Priority.monotone valid i q (by omega) (by omega)
    by_cases b : i = 0
    · subst i; simp [zero]
    have a1 : 1 ≤ i := by omega
    have a4 : ¬ 4 ≤ i := by omega
    have a6 : ¬ 6 ≤ i := by omega
    simp [a1,a4,a6]; omega
  have := Priority.monotone valid q i (by omega) hi
  have a1 : 1 ≤ i := by omega
  have a4 : 4 ≤ i := by omega
  by_cases eq : i = 6
  · subst i; simp at bounds; simp; omega
  have a6 : ¬ 6 ≤ i := by omega
  simp [a1,a4,a6]; omega

theorem noMiddle {x y z : Row} {d s r : Nat} (v : Valid law 6 z)
    (lo : d < s) (hi : s ≤ 6)
    (gap : s ≤ d+2 ∧ cap (d+1)=0 ∨ s = d+1)
    (flat : ∀ i, d ≤ i → i < s → x i + 1 = r ∧ y i = r)
    (rest : ∀ i, i < d ∨ s ≤ i → y i = x i)
    (mid : Between 6 x y z) : EqualOn 6 z x ∨ EqualOn 6 z y := by
  have const : ∀ i, d ≤ i → i < s → z i = z d := by
    intro i a b
    by_cases eq : i = d
    · rw [eq]
    have eq : i = d+1 := by omega
    have step := v.step d (by omega)
    change z d ≤ z (d+1) ∧ z (d+1) ≤ z d + cap (d+1) at step
    rw [eq]
    omega
  have outside : ∀ i, i ≤ 6 → i < d ∨ s ≤ i → z i = x i ∧ z i = y i := by
    intro i h o
    have := rest i o
    have := mid i h
    omega
  have := mid d (by omega)
  have := flat d (by omega) lo
  by_cases low : z d < r
  · left
    intro i h
    by_cases o : i < d ∨ s ≤ i
    · exact (outside _ h o).1
    have := flat i (by omega) (by omega)
    have := const i (by omega) (by omega)
    omega
  · right
    intro i h
    by_cases o : i < d ∨ s ≤ i
    · exact (outside _ h o).2
    have := flat i (by omega) (by omega)
    have := const i (by omega) (by omega)
    omega

theorem walk (late : Bool) : Walk (board late) cap tests := by
  have audit := audited late
  let a := board late
  have info (n : Nat) (hn : n < a.count) :=
    audit.2 n (List.mem_range.mpr hn)
  have block (n t : Nat) (hn : n < a.count) (lo : a.dest n ≤ t) (hi : t < a.src n) :
      a.x n t + 1 = a.rank n ∧ a.x (n+1) t = a.rank n := by
    have le : a.src n ≤ 6 := (info n hn).1.2.2
    have step := (info n hn).2.2.1 t (List.mem_range.mpr (by omega))
    have yes : (board late).dest n ≤ t ∧ t < (board late).src n := ⟨lo,hi⟩
    rw [ite_eq_left yes] at step
    exact step
  have rest (n t : Nat) (hn : n < a.count) (o : t < a.dest n ∨ a.src n ≤ t) :
      a.x (n+1) t = a.x n t := by
    by_cases lt : t < 7
    · have step := (info n hn).2.2.1 t (List.mem_range.mpr lt)
      have outside : ¬((board late).dest n ≤ t ∧ t < (board late).src n) := by
        change t < (board late).dest n ∨ (board late).src n ≤ t at o
        omega
      rw [ite_eq_right outside] at step
      exact step
    exact (beyond late (n+1) t (by omega)).trans (beyond late n t (by omega)).symm
  constructor
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩
    change 4 ≤ 6
    decide
  · exact fun _ _ ↦ rfl
  · intro t ht
    change t ≤ 4 at ht
    exact (checkIff late _).mp (audit.1 t (List.mem_range.mpr (by omega)))
  · intro z g _ i hi
    exact (betweenEnds late g i hi).1
  · exact fun t ht ↦ (info t ht).1
  · exact block
  · exact rest
  · intro t z ht gz mid
    exact noMiddle gz.1 (info t ht).1.2.1 (info t ht).1.2.2
      (info t ht).2.1 (block t · ht) (rest t · ht) mid
  · rintro i j ⟨ij,bd,pre⟩
    refine ⟨ij,?_⟩
    rcases pre with eq|⟨eq,e⟩
    · subst i
      exact (info j bd).2.2.2.2.2.2
    · subst i
      change 2 ≤ (moves late j).1
      omega
  · intro i j ib jb unit gu
    have i0 := (info i ib).2.2.2.2.1 unit
    have jp := (info j jb).2.2.2.2.2.1 gu.1
    exact .inl ⟨by omega,jb,.inl i0⟩

theorem slack (late : Bool) : Augmented (board late) := by
  intro n hn g i si id
  exact ((audited late).2 n (List.mem_range.mpr hn)).2.2.2.1 g i (List.mem_range.mpr id) si

theorem same : Same (board false) (board true) := by
  have all : (∀ i ∈ List.range 4, ∃ j ∈ List.range 4,
        label (board false) i = label (board true) j) ∧
      (∀ j ∈ List.range 4, ∃ i ∈ List.range 4,
        label (board false) i = label (board true) j) := by decide
  refine ⟨rfl,fun _ _ ↦ rfl,?_,?_⟩
  · intro i hi
    obtain ⟨j,jb,eq⟩ := all.1 i (List.mem_range.mpr hi)
    exact ⟨j,List.mem_range.mp jb,eq⟩
  · intro j hj
    obtain ⟨i,ib,eq⟩ := all.2 j (List.mem_range.mpr hj)
    exact ⟨i,List.mem_range.mp ib,eq⟩

theorem good : Actual (board false) tests := by
  have all : ∀ n ∈ List.range 4,
      (moves false n).2.1+1 < (moves false n).2.2 ∧ (moves false n).2.2 < 6 →
        check (shift 6 (moves false n).2.2 (path false n)) := by decide
  intro n hn g
  exact (checkIff false _).mp (all n (List.mem_range.mpr hn) g)

theorem bad : ¬Actual (board true) tests := by
  intro ok
  have g : Guard (board true) 3 := ⟨by change 1+1<3; decide,by change 3<6; decide⟩
  have impossible := (checkIff true _).mpr (ok 3 (by change 3<4; decide) g)
  exact (by decide : ¬check (shift 6 3 (row 3 4 4))) impossible

theorem sharp :
    Walk (board false) cap tests ∧ Walk (board true) cap tests ∧
    Same (board false) (board true) ∧
    Augmented (board false) ∧ Augmented (board true) ∧
    Actual (board false) tests ∧ ¬Actual (board true) tests ∧
    Selected (board false) tests (1,1,3) (3,4,6) := by
  refine ⟨walk false,walk true,same,slack false,slack true,good,bad,?_⟩
  have need : ¬Checks (board false) tests (board true) := by
    intro ok
    exact bad ((singleGraph (walk false) (walk true) same).mpr ⟨slack true,ok⟩)
  apply Classical.byContradiction
  intro missing
  apply need
  intro e f eb fb link
  have guard : 2 < (board false).count ∧ Guard (board false) 2 :=
    ⟨by change 2 < 4; decide,by change 1+1 < 3; decide,by change 3 < 6; decide⟩
  have low : Lowest (board false) ((board false).rank 2) := by
    intro n hn _
    exact ((audited false).2 n (List.mem_range.mpr hn)).2.2.2.2.2.2
  have ranks := locate (walk false) guard low link
  have pairs : ∀ i ∈ List.range 4, ∀ j ∈ List.range 4,
      (label (board true) i).1 = 1 ∧ (label (board true) j).1 = 3 →
       i < j ∨ (label (board true) i = (1,1,3) ∧ label (board true) j = (3,4,6)) := by
    decide
  rcases pairs e (List.mem_range.mpr eb) f (List.mem_range.mpr fb) ranks with lt|⟨u,v⟩
  · exact lt
  rw [u,v] at link
  exact False.elim (missing link)

end Sharp
