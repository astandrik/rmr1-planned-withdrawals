import Priority

/-!
Ordinary rank moves in the proof of Theorem 11. The finite representation
of ordinary ideals is an input, not the conclusion. The exact test for a
long move from below d is derived here, not assumed stable under additions.
-/
open Priority
namespace Orders

structure Event where
  rank : Nat
  dest : Nat
  src : Nat
  deriving DecidableEq, Repr

structure State where
  x : Row
  pending : Event → Prop

structure Board where
  d : Nat
  law : System
  before : Event → Event → Prop
  ordinary : State → Prop

def Ready (b : Board) (s : State) (e : Event) : Prop :=
  s.pending e ∧ ∀ f, s.pending f → ¬ b.before f e

def bump (e : Event) (p : Nat) : Nat := if e.dest ≤ p ∧ p < e.src then 1 else 0

def takeStep (s : State) (e : Event) : State where
  x := fun i ↦ s.x i + bump e i
  pending := fun g ↦ s.pending g ∧ g ≠ e

def Long (e : Event) : Prop := e.dest + 1 < e.src
def Guard (b : Board) (e : Event) : Prop := Long e ∧ e.src < b.d

/-- Only ordinary facts are supplied. mix is the co-ready version of
guard-unit comparability. No ordering of guarded moves is assumed. -/
structure Frame (b : Board) : Prop where
  valid : ∀ s, b.ordinary s → Valid b.law b.d s.x
  advance : ∀ s e, b.ordinary s → Ready b s e → b.ordinary (takeStep s e)
  place : ∀ s e, b.ordinary s → Ready b s e →
    0 < e.dest ∧ e.dest < e.src ∧ e.src ≤ b.d ∧ e.rank ≤ s.x e.src
  block : ∀ s e, b.ordinary s → Ready b s e → ∀ p, e.dest ≤ p → p < e.src →
    s.x p + 1 = e.rank
  prior : ∀ f e, b.before f e → f.rank ≤ e.rank
  sameRank : ∀ s e f, b.ordinary s → Ready b s e → Ready b s f → e.rank = f.rank → e = f
  mix : ∀ s e f, b.ordinary s → Ready b s e → Ready b s f → Guard b e → Long f

def Room (b : Board) : Prop :=
  ∀ s e, b.ordinary s → Ready b s e → ∀ x, x < e.rank → x < b.law.gate e.dest x

def follows (b : Board) (s : State) (p : Nat) : Nat :=
  if p+1 < b.d then s.x (p+1) - 1 else s.x (p+1)

def Bad (b : Board) (s : State) (p : Nat) : Prop :=
  s.x p ≤ b.law.low p ∨ b.law.gate (p+1) (s.x p-1) < follows b s p

def Clear (b : Board) (s : State) (e : Event) : Prop :=
  Guard b e → ∀ p, e.src ≤ p → p < b.d → ¬Bad b s p

def Enabled (b : Board) (s : State) (e : Event) : Prop := Ready b s e ∧ Clear b s e

def Minimum (b : Board) (s : State) (e : Event) : Prop :=
  Enabled b s e ∧ ∀ f, Enabled b s f → e.rank ≤ f.rank

def Done (s : State) : Prop := ∀ e, ¬s.pending e

def Success (b : Board) (s : State) : List Event → Prop
  | [] => Done s
  | e::w => Enabled b s e ∧ Success b (takeStep s e) w

def Greedy (b : Board) (s : State) : List Event → Prop
  | [] => Done s
  | e::w => Minimum b s e ∧ Greedy b (takeStep s e) w

variable {b : Board} {s : State} {e f : Event}

theorem cleanIff (r : Frame b) (v : b.ordinary s) (a : Ready b s e) (g : Guard b e) :
    Clear b s e ↔ Valid b.law b.d (shift b.d e.src s.x) := by
  obtain ⟨pos,lt,bd,rank⟩ := r.place s e v a
  have base := r.valid s v
  have endlt := g.2
  have app := r.block s e v a (e.src-1) (by omega) (by omega)
  have nonzero : ∀ p, e.src ≤ p → p < b.d → 0 < s.x p := by
    intro p sp pd
    have := Priority.monotone base e.src p sp (by omega)
    omega
  constructor
  · intro ok
    constructor
    · simp [shift,show ¬e.src ≤ 0 by omega,base.base]
    · intro i hi
      have hi' := base.band i hi
      unfold shift
      split
      · have clean := ok g i (by omega) (by omega)
        unfold Bad at clean
        omega
      · exact hi'
    · intro i hi
      have before := base.step i hi
      by_cases pre : i+1 < e.src
      · simp only [shift,ite_eq_right (show ¬(e.src ≤ i ∧ i < b.d) by omega),
            ite_eq_right (show ¬(e.src ≤ i+1 ∧ i+1 < b.d) by omega)]
        exact before
      by_cases cut : i+1 = e.src
      · rw [cut] at before
        have x : i = e.src-1 := by omega
        rw [← x] at app
        unfold shift
        rw [cut,ite_eq_left (show e.src ≤ e.src ∧ e.src < b.d from ⟨by omega,endlt⟩),
            ite_eq_right (show ¬(e.src ≤ i ∧ i < b.d) by omega)]
        omega
      have gate := ok g i (by omega) hi
      unfold Bad follows at gate
      unfold shift
      rw [ite_eq_left (show e.src ≤ i ∧ i < b.d by omega)]
      by_cases inn : i+1 < b.d
      · rw [ite_eq_left (show e.src ≤ i+1 ∧ i+1 < b.d by omega)]
        rw [ite_eq_left inn] at gate
        omega
      · rw [ite_eq_right (show ¬(e.src ≤ i+1 ∧ i+1 < b.d) by omega)]
        rw [ite_eq_right inn] at gate
        omega
  · intro good _ p sp pd
    have h := good.step p pd
    have lo := good.band p (by omega)
    have := nonzero p sp pd
    unfold shift at h lo
    rw [ite_eq_left ⟨sp,pd⟩] at h lo
    unfold Bad follows
    by_cases inner : p+1 < b.d
    · rw [ite_eq_left inner]
      rw [ite_eq_left (show e.src ≤ p+1 ∧ p+1 < b.d by omega)] at h
      omega
    · rw [ite_eq_right inner]
      rw [ite_eq_right (show ¬(e.src ≤ p+1 ∧ p+1 < b.d) by omega)] at h
      omega

theorem commute (s : State) (e f : Event) :
    takeStep (takeStep s e) f = takeStep (takeStep s f) e := by
  unfold takeStep
  congr 1
  · funext i
    dsimp only
    omega
  · funext g
    apply propext
    simp only
    exact ⟨fun t ↦ ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t ↦ ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩

theorem readyAfter (h : Ready b s f) (ne : f ≠ e) : Ready b (takeStep s e) f :=
  ⟨⟨h.1,ne⟩,fun g present ↦ h.2 g present.1⟩

theorem readyBefore (r : Frame b) (h : Ready b (takeStep s e) f)
    (lower : f.rank < e.rank) : Ready b s f := by
  refine ⟨h.1.1,?_⟩
  intro g inS pred
  by_cases same : g = e
  · subst g
    have := r.prior e f pred
    omega
  exact h.2 g ⟨inS,same⟩ pred

theorem separated (r : Frame b) (v : b.ordinary s)
    (he : Ready b s e) (hf : Ready b s f) (lower : e.rank < f.rank) :
    e.src ≤ f.dest := by
  obtain ⟨pe,le,_,_⟩ := r.place _ _ v he
  obtain ⟨pf,lf,bd,_⟩ := r.place _ _ v hf
  have x := r.block _ _ v hf f.dest (by omega) lf
  by_cases out : e.src ≤ f.dest
  · exact out
  by_cases far : f.dest < e.dest
  · have y := r.block _ _ v he e.dest (by omega) le
    have := Priority.monotone (r.valid _ v) f.dest e.dest (by omega) (by omega)
    omega
  have := r.block _ _ v he f.dest (by omega) (by omega)
  omega

theorem higherStillEnabled (r : Frame b) (v : b.ordinary s)
    (he : Ready b s e) (hf : Enabled b s f) (lower : e.rank < f.rank) :
    Enabled b (takeStep s e) f := by
  have gap := separated r v he hf.1 lower
  have lt := (r.place _ _ v hf.1).2.1
  refine ⟨readyAfter hf.1 (by intro h; subst f; omega),?_⟩
  intro guard i lo hi
  have eq : (takeStep s e).x i = s.x i := by
    simp [takeStep,bump,show ¬(e.dest ≤ i ∧ i < e.src) by omega]
  have eq' : (takeStep s e).x (i+1) = s.x (i+1) := by
    simp [takeStep,bump,show ¬(e.dest ≤ i+1 ∧ i+1 < e.src) by omega]
  have safe := hf.2 guard i lo hi
  unfold Bad follows at safe ⊢
  rwa [eq,eq']


theorem persists (p : Nat) (bad : Bad b s p)
    (eq : (takeStep s e).x p = s.x p) : Bad b (takeStep s e) p := by
  have ge : s.x (p+1) ≤ (takeStep s e).x (p+1) := by
    simp [takeStep]
  unfold Bad follows at bad ⊢
  rw [eq]
  by_cases inside : p+1 < b.d
  · rw [ite_eq_left inside] at bad ⊢
    omega
  rw [ite_eq_right inside] at bad ⊢
  omega

theorem obstruction (na : ¬Clear b s e) :
    Guard b e ∧ ∃ p, e.src ≤ p ∧ p < b.d ∧ Bad b s p := by
  have gu : Guard b e := by
    apply Classical.byContradiction
    intro no
    exact na (fun g ↦ False.elim (no g))
  refine ⟨gu,?_⟩
  apply Classical.byContradiction
  intro no
  exact na (fun _ p ep pd bad ↦ no ⟨p,ep,pd,bad⟩)

theorem blockedLower (r : Frame b) (v : b.ordinary s)
    (he : Ready b s e) (ge : Guard b e) (hf : Enabled b s f)
    (p : Nat) (_ep : e.src ≤ p) (pd : p < b.d) (bad : Bad b s p) :
    s.x p < f.rank := by
  have long := r.mix s e f v he hf.1 ge
  by_cases near : f.src ≤ p
  · exact False.elim (hf.2 ⟨long,by omega⟩ p near pd bad)
  obtain ⟨pos,lt,lim,_⟩ := r.place s f v hf.1
  have x := r.block s f v hf.1 (f.src-1) (by omega) (by omega)
  have y := Priority.monotone (r.valid s v) p (f.src-1) (by omega) (by omega)
  omega

theorem belowFixed (r : Frame b) (v : b.ordinary s) (he : Ready b s e)
    (p : Nat) (small : s.x p + 1 < e.rank) : (takeStep s e).x p = s.x p := by
  have h : ¬(e.dest ≤ p ∧ p < e.src) := by
    rintro ⟨l,u⟩
    have := r.block _ _ v he p l u
    omega
  simp [takeStep,bump,h]

theorem existsMin (start : Enabled b s e) : ∃ f, Minimum b s f := by
  classical
  suffices aux : ∀ n, (∃ f, Enabled b s f ∧ f.rank ≤ n) → ∃ f, Minimum b s f by
    exact aux e.rank ⟨e,start,by omega⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨f,hf,g⟩
    exact ⟨f,hf,by intros; omega⟩
  | succ n ih =>
    rintro ⟨f,hf,g⟩
    by_cases ok : ∃ z, Enabled b s z ∧ z.rank ≤ n
    · exact ih ok
    refine ⟨f,hf,?_⟩
    intro z hz
    by_cases lower : z.rank ≤ n
    · exact False.elim (ok ⟨z,hz,lower⟩)
    omega

def follow : State → List Event → State
  | s, [] => s
  | s, e::w => follow (takeStep s e) w

def Steps (b : Board) : State → List Event → Prop
  | _, [] => True
  | s, e::w => Ready b s e ∧ Steps b (takeStep s e) w

def Higher (e : Event) (w : List Event) : Prop := ∀ f, f ∈ w → e.rank < f.rank

theorem tailCut (u z : List Event) (ok : Success b s (u ++ z)) :
    Steps b s u ∧ Success b (follow s u) z := by
  induction u generalizing s with
  | nil => exact ⟨trivial,ok⟩
  | cons e u ih =>
    rw [List.cons_append,Success] at ok
    have ⟨t,q⟩ := ih ok.2
    exact ⟨⟨ok.1.1,t⟩,q⟩

theorem appear (w : List Event) (ok : Success b s w) (pend : s.pending e) : e ∈ w := by
  induction w generalizing s with
  | nil => exact False.elim (ok e pend)
  | cons f w ih =>
    by_cases eq : e = f
    · simp [eq]
    exact List.mem_cons.mpr (.inr (ih ok.2 ⟨pend,eq⟩))

theorem firstLow (w : List Event) (has : e ∈ w) :
    ∃ u f v, w = u ++ f::v ∧ Higher e u ∧ f.rank ≤ e.rank := by
  induction w with
  | nil => cases has
  | cons g w ih =>
    by_cases high : e.rank < g.rank
    · have ne : e ≠ g := by intro eq; subst g; omega
      obtain ⟨u,f,v,eq,hf,lo⟩ := ih ((List.mem_cons.mp has).resolve_left ne)
      refine ⟨g::u,f,v,by simp [eq],?_,lo⟩
      intro j present
      rcases List.mem_cons.mp present with rfl|p
      · exact high
      exact hf j p
    exact ⟨[],g,w,rfl,by simp [Higher],by omega⟩

theorem liftLow (r : Frame b) (u : List Event) (hi : Higher e u) (lo : f.rank ≤ e.rank)
    (re : Ready b (follow s u) f) : Ready b s f := by
  induction u generalizing s with
  | nil => exact re
  | cons g u ih =>
    have top := hi g (by simp)
    have first := ih (s := takeStep s g)
      (fun j hj ↦ hi j (List.mem_cons.mpr (.inr hj))) re
    exact readyBefore r first (by omega)

/-- Earlier higher moves cannot remove a low obstruction. -/
theorem persistPrefix (r : Frame b) (u : List Event) (v : b.ordinary s)
    (run : Steps b s u) (hi : Higher e u) (p : Nat) (x : s.x p < e.rank)
    (bad : Bad b s p) : Bad b (follow s u) p := by
  induction u generalizing s with
  | nil => exact bad
  | cons f u ih =>
    have gt := hi f (by simp)
    have eq := belowFixed r v run.1 p (by omega)
    exact ih (r.advance s f v run.1) run.2
      (fun j hj ↦ hi j (List.mem_cons.mpr (.inr hj))) (by rwa [eq]) (persists p bad eq)

/-- In every successful word, only larger ranks precede a minimum enabled event.
The proof does not suppose that arbitrarily enabled prefixes have continuations. -/
theorem cutMinimum (r : Frame b) (v : b.ordinary s)
    (minimal : Minimum b s e) (w : List Event) (ok : Success b s w) :
    ∃ u z, w = u ++ e::z ∧ Higher e u := by
  obtain ⟨u,f,z,eq,hi,lo⟩ := firstLow w (appear w ok minimal.1.1.1)
  rw [eq] at ok
  obtain ⟨steps,suffix⟩ := tailCut u (f::z) ok
  have ready := liftLow r u hi lo suffix.1.1
  have clear : Clear b s f := by
    apply Classical.byContradiction
    intro no
    obtain ⟨guard,p,fp,pd,bad⟩ := obstruction no
    have x := blockedLower r v ready guard minimal.1 p fp pd bad
    exact suffix.1.2 guard p fp pd (persistPrefix r u v steps hi p x bad)
  have ge := minimal.2 f ⟨ready,clear⟩
  have same := r.sameRank s e f v minimal.1.1 ready (by omega)
  exact ⟨u,z,by rw [same,eq],hi⟩

/-- Move e to the front of the given block. It need only be ordinarily ready
at the starting state to validate all the passed moves after its insertion. -/
theorem insertion (r : Frame b) (u z : List Event) (v : b.ordinary s)
    (he : Ready b s e) (hi : Higher e u) (ok : Success b s (u ++ e::z)) :
    Success b (takeStep s e) (u ++ z) := by
  induction u generalizing s with
  | nil => exact ok.2
  | cons f u ih =>
    have lt := hi f (by simp)
    rw [List.cons_append,Success] at ok
    rw [List.cons_append,Success]
    refine ⟨higherStillEnabled r v he ok.1 lt,?_⟩
    rw [commute]
    exact ih (r.advance _ _ v ok.1.1) (readyAfter he (by intro h; subst f; omega))
      (fun j hj ↦ hi j (List.mem_cons.mpr (.inr hj))) ok.2

end Orders
