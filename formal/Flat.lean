import Decision

/-! A concrete disconnected adjacent-swap graph for the calendar 1,3,3,5,7,7.
The order table, the shift tests, the successful words and disconnection
are checked inside Lean. There is no imported computation for this example. -/

open Priority Orders
namespace Flat

def A : Event := ⟨1,3,7⟩
def B : Event := ⟨1,1,3⟩
def C : Event := ⟨2,5,7⟩
def D : Event := ⟨2,3,5⟩
def names : Word := [A,B,C,D]

def cap (i : Nat) : Nat :=
  if i=1 ∨ i=5 then 1 else if i=3 ∨ i=7 then 2 else 0

def law : System where
  gate := fun i x ↦ if i=5 ∧ x=0 then 0 else x + cap i
  mono := by
    intro i x y h
    split <;> split <;> omega
  stays := by
    intro i x
    split <;> omega
  low := fun i ↦ if i=7 then 2 else 0
  high := fun _ ↦ 2

def dep (e f : Event) : Bool :=
  (e == A && (f == B || f == C || f == D)) || (e == C && f == D)

structure Node where
  first : Nat
  second : Nat
  todo : Word

def root : Node := ⟨7,7,names⟩

def tab : List Node :=
  [root, ⟨3,7,[B,C,D]⟩, ⟨1,7,[C,D]⟩, ⟨3,5,[B,D]⟩,
   ⟨3,3,[B]⟩, ⟨1,5,[D]⟩, ⟨1,3,[]⟩]

def row (z : Node) (i : Nat) : Nat :=
  (if z.first ≤ i then 1 else 0) + (if z.second ≤ i then 1 else 0)

def start : State := ⟨row root,fun f ↦ f ∈ names⟩

def matchesNode (s : State) (z : Node) : Prop :=
  (∀ i, i ≤ 7 → s.x i = row z i) ∧ ∀ f, s.pending f ↔ f ∈ z.todo

def bd : Board where
  d := 7
  law := law
  before := fun f e ↦ dep f e = true
  ordinary := fun s ↦ ∃ z ∈ tab, matchesNode s z

def allowed (z : Node) (e : Event) : Prop :=
  e ∈ z.todo ∧ ∀ f ∈ z.todo, dep f e ≠ true

instance (z : Node) (e : Event) : Decidable (allowed z e) := by
  unfold allowed
  infer_instance

def verifiedNode (z : Node) : Prop :=
  row z 0 = 0 ∧
  (∀ i ∈ List.range 8, law.low i ≤ row z i ∧ row z i ≤ law.high i) ∧
  (∀ i ∈ List.range 7, row z i ≤ row z (i+1) ∧ row z (i+1) ≤ law.gate (i+1) (row z i)) ∧
  (∀ e ∈ z.todo, e ∈ names ∧ e.dest+1 < e.src) ∧
  ∀ e ∈ z.todo, allowed z e →
    (0 < e.dest ∧ e.dest < e.src ∧ e.src ≤ 7 ∧ e.rank ≤ row z e.src) ∧
    (∀ p ∈ List.range 8, e.dest ≤ p → p < e.src → row z p + 1 = e.rank) ∧
    (∀ f ∈ z.todo, allowed z f → e.rank = f.rank → e = f) ∧
    ∃ y ∈ tab, y.todo = z.todo.filter (fun f ↦ decide (f ≠ e)) ∧
      ∀ i ∈ List.range 8, row y i = row z i + bump e i

instance (z : Node) : Decidable (verifiedNode z) := by
  unfold verifiedNode
  infer_instance

set_option maxRecDepth 3000 in
theorem rowsOK : ∀ z ∈ tab, verifiedNode z := by decide

theorem agree {s : State} {z : Node} {e : Event} (h : matchesNode s z) :
    Ready bd s e ↔ allowed z e := by
  unfold Ready allowed
  simp only [h.2,bd]

theorem prior (e f : Event) (h : bd.before e f) : e.rank ≤ f.rank := by
  change dep e f = true at h
  simp [dep] at h
  rcases h with ⟨rfl,(h|h)|h⟩|⟨rfl,rfl⟩ <;> simp_all [A,B,C,D]

theorem instanceOK : Frame bd := by
  constructor
  · rintro s ⟨z,hz,eq⟩
    obtain ⟨base,band,step,_⟩ := rowsOK z hz
    change Valid law 7 s.x
    constructor
    · rw [eq.1 0 (by omega),base]
    · intro i hi
      rw [eq.1 i hi]
      exact band i (List.mem_range.mpr (by omega))
    · intro i hi
      rw [eq.1 i (by omega),eq.1 (i+1) (by omega)]
      exact step i (List.mem_range.mpr hi)
  · rintro s e ⟨z,hz,eq⟩ ready
    have ok := (agree eq).mp ready
    obtain ⟨_,_,_,y,yt,rest,next⟩ := (rowsOK z hz).2.2.2.2 e ok.1 ok
    refine ⟨y,yt,?_,?_⟩
    · intro i hi
      change s.x i + bump e i = row y i
      rw [eq.1 i hi,next i (List.mem_range.mpr (by omega))]
    · intro f
      change (s.pending f ∧ f ≠ e) ↔ _
      simp [rest,eq.2]
  · rintro s e ⟨z,hz,eq⟩ ready
    have ok := (agree eq).mp ready
    have a := ((rowsOK z hz).2.2.2.2 e ok.1 ok).1
    rw [eq.1 e.src a.2.2.1]
    exact a
  · rintro s e ⟨z,hz,eq⟩ ready p lo hi
    have ok := (agree eq).mp ready
    have a := (rowsOK z hz).2.2.2.2 e ok.1 ok
    have he := a.1.2.2.1
    rw [eq.1 p (by omega)]
    exact a.2.1 p (List.mem_range.mpr (by omega)) lo hi
  · exact prior
  · rintro s e f ⟨z,hz,eq⟩ re rf h
    have a := (agree eq).mp re
    have c := (agree eq).mp rf
    exact ((rowsOK z hz).2.2.2.2 e a.1 a).2.2.1 f c.1 c h
  · rintro s e f ⟨z,hz,eq⟩ _ rf _
    exact ((rowsOK z hz).2.2.2.1 f ((agree eq).mp rf).1).2


theorem rootOK : bd.ordinary start :=
  ⟨root, by simp [tab], fun _ _ ↦ rfl, fun _ ↦ Iff.rfl⟩

def readyCheck (s : State) (todo : Word) (e : Event) : Prop :=
  (e ∈ todo ∧ ∀ f ∈ todo, dep f e ≠ true) ∧
    (e.dest + 1 < e.src ∧ e.src < 7 → ∀ p ∈ List.range 7, e.src ≤ p → ¬Bad bd s p)

instance (s : State) (todo : Word) (e : Event) : Decidable (readyCheck s todo e) := by
  unfold readyCheck Bad
  infer_instance

def check (s : State) (todo : Word) : Word → Prop
  | [] => todo = []
  | e::w => readyCheck s todo e ∧
      check (takeStep s e) (todo.filter fun f ↦ decide (f ≠ e)) w

noncomputable instance checkDec (s : State) (todo w : Word) : Decidable (check s todo w) := by
  induction w generalizing s todo with
  | nil => change Decidable (todo = []); infer_instance
  | cons e w ih =>
    change Decidable (readyCheck s todo e ∧
      check (takeStep s e) (todo.filter fun f ↦ decide (f ≠ e)) w)
    letI := ih (takeStep s e) (todo.filter fun f ↦ decide (f ≠ e))
    infer_instance

theorem checkIff (s : State) (todo w : Word) (p : ∀ f, s.pending f ↔ f ∈ todo) :
    check s todo w ↔ Success bd s w := by
  induction w generalizing s todo with
  | nil =>
    change (todo = [] ↔ ∀ e, ¬s.pending e)
    simp only [p]
    cases todo with
    | nil => simp
    | cons a _ => exact ⟨by simp, fun h ↦ False.elim (h a (by simp))⟩
  | cons e w ih =>
    rw [check, Success, ih (takeStep s e) _ (by
      intro f
      simp [takeStep,p])]
    apply and_congr_left'
    unfold readyCheck Enabled Ready Clear Guard Long
    simp only [p,bd,List.mem_range]
    constructor
    · rintro ⟨a,c⟩
      exact ⟨a,fun g i lo hi ↦ c g i hi lo⟩
    · rintro ⟨a,c⟩
      exact ⟨a,fun g i hi lo ↦ c g i lo hi⟩

theorem words : Success bd start [A,B,C,D] ∧ Success bd start [A,C,D,B] ∧
    ¬Success bd start [A,C,B,D] := by
  have h := checkIff start names
  have mem : ∀ f, start.pending f ↔ f ∈ names := fun _ ↦ Iff.rfl
  rw [← h _ mem, ← h _ mem, ← h _ mem]
  decide

theorem flatGate : ¬ Room bd := by
  intro h
  have first : Ready bd start A :=
    (agree (s := start) (z := root) ⟨fun _ _ ↦ rfl,fun _ ↦ Iff.rfl⟩).mpr (by decide)
  have ac : Ready bd (takeStep start A) C := by
    apply (agree (z := ⟨3,7,[B,C,D]⟩) ?_).mpr (by decide)
    constructor
    · intro i hi
      change row root i + bump A i = _
      simp only [row, root, bump, A]
      by_cases lo : 3 ≤ i <;> by_cases hi' : 7 ≤ i <;> simp [lo,hi'] <;> omega
    · intro f
      simp [takeStep,start,names]
      simp [A,B,C,D]
      grind
  have bad := h _ C (instanceOK.advance _ _ rootOK first) ac 0 (by decide)
  exact (by decide : ¬ 0 < bd.law.gate C.dest 0) bad


theorem isolated {w z : Word} (v : Success bd start w) (m : SwapDown w z) :
    w = names ↔ z = names := by
  constructor
  · rintro rfl
    unfold names at m
    cases m with
    | first _ _ _ h => exact False.elim ((by decide : ¬ B.rank < A.rank) h)
    | later _ m =>
      cases m with
      | first _ _ _ h => exact False.elim ((by decide : ¬ C.rank < B.rank) h)
      | later _ m =>
        cases m with
        | first _ _ _ h => exact False.elim ((by decide : ¬ D.rank < C.rank) h)
        | later _ m => cases m with | later _ m => cases m
  · rintro rfl
    unfold names at m
    cases m with
    | first _ _ _ h => exact False.elim ((by decide : ¬ A.rank < B.rank) h)
    | later _ m =>
      cases m with
      | first _ _ _ _ => exact False.elim (words.2.2 v)
      | later _ m =>
        cases m with
        | first _ _ _ h => exact False.elim ((by decide : ¬ C.rank < D.rank) h)
        | later _ m => cases m with | later _ m => cases m

theorem separate {w z : Word} {n : Nat} (r : Route bd start SwapDown w z n) :
    w = names ↔ z = names := by
  induction r with
  | stay _ => exact Iff.rfl
  | edge v _ m => exact isolated v m
  | back _ ih => exact ih.symm
  | join _ _ ih jk => exact ih.trans jk

theorem disconnected :
    Frame bd ∧ bd.ordinary start ∧ ¬Room bd ∧
    Success bd start names ∧ Success bd start [A,C,D,B] ∧
    ¬∃ n, Route bd start SwapDown names [A,C,D,B] n := by
  refine ⟨instanceOK,rootOK,flatGate,words.1,words.2.1,?_⟩
  rintro ⟨n,h⟩
  exact (by decide : [A,C,D,B] ≠ names) ((separate h).mp rfl)

end Flat
