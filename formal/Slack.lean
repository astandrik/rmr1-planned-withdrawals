import FirstSmaller
import Normalize

/-!
A complete word satisfying all the slack tests can be put in smallest-rank
order without assuming the existence of any exactly successful word.
The converse from exact to slack uses minimality in the fixed-end family.
-/
open Priority
namespace Orders

def Slack (b : Board) (p : Row) (s : State) (e : Event) : Prop :=
  Guard b e → ∀ i, e.src ≤ i → i < b.d → p i < s.x i

def Weak (b : Board) (p : Row) (s : State) (e : Event) : Prop :=
  Ready b s e ∧ Slack b p s e

def Best (b : Board) (p : Row) (s : State) (e : Event) : Prop :=
  Weak b p s e ∧ ∀ f, Weak b p s f → e.rank ≤ f.rank

def Relaxed (b : Board) (p : Row) (s : State) : Word → Prop
  | [] => Done s
  | e::z => Weak b p s e ∧ Relaxed b p (takeStep s e) z

def FastestRank (b : Board) (p : Row) (s : State) : Word → Prop
  | [] => Done s
  | e::z => Best b p s e ∧ FastestRank b p (takeStep s e) z

def BornLeast (b : Board) (p : Row) : Prop :=
  ∀ z, Valid b.law b.d z → z b.d = p b.d → ∀ i, i ≤ b.d → p i ≤ z i

def Comparable (b : Board) (s : State) : Prop :=
  ∀ f e, s.pending f → s.pending e → ¬Long f → Guard b e →
    b.before f e ∨ b.before e f

variable {b : Board} {p : Row} {s : State} {e f : Event} {x : Word}

theorem weakAfter (h : Weak b p s f) (ne : f ≠ e) : Weak b p (takeStep s e) f := by
  refine ⟨readyAfter h.1 ne,?_⟩
  intro g i fi id
  have := h.2 g i fi id
  simp only [takeStep]
  omega

theorem weakMinimum (we : Weak b p s e) : ∃ f, Best b p s f := by
  obtain ⟨i,_,_,⟨f,hf,eq⟩,first⟩ :=
    FirstSmaller.earliest (fun j ↦ ∃ f, Weak b p s f ∧ f.rank = j)
      0 e.rank (by omega) ⟨e,we,rfl⟩
  refine ⟨f,hf,?_⟩
  intro g hg
  by_cases ge : f.rank ≤ g.rank
  · exact ge
  exact False.elim (first g.rank (by omega) (by omega) ⟨g,hg,rfl⟩)

theorem bringWeak (r : Relaxed b p s x) (he : Weak b p s e) :
    ∃ z, Relaxed b p (takeStep s e) z ∧ z.length+1 = x.length := by
  induction x generalizing s with
  | nil => exact False.elim (r e he.1.1)
  | cons f t ih =>
    by_cases eq : e = f
    · subst f
      exact ⟨t,r.2,rfl⟩
    obtain ⟨z,ok,len⟩ := ih r.2 (weakAfter he eq)
    rw [commute] at ok
    exact ⟨f::z,⟨weakAfter r.1 (Ne.symm eq),ok⟩,by simp; omega⟩

theorem chooseWeak (r : Relaxed b p s x) :
    ∃ z, FastestRank b p s z ∧ z.length = x.length := by
  suffices aux : ∀ i s x, x.length < i → Relaxed b p s x →
      ∃ z, FastestRank b p s z ∧ z.length = x.length by
    exact aux (x.length+1) s x (by omega) r
  intro i
  induction i with
  | zero => intro _ _ bad; omega
  | succ i ih =>
    rintro y (_|⟨f,z⟩) lt ok
    · exact ⟨[],ok,rfl⟩
    obtain ⟨e,he⟩ := weakMinimum ok.1
    obtain ⟨q,oq,eq⟩ := bringWeak ok he.1
    obtain ⟨w,gw,ew⟩ := ih (takeStep y e) q (by omega) oq
    exact ⟨e::w,⟨he,gw⟩,by rw [List.length_cons,ew,eq]⟩

theorem exactToWeak (frame : Frame b) (v : b.ordinary s) (base : BornLeast b p)
    (endrow : s.x b.d = p b.d) (ok : Success b s x) : Relaxed b p s x := by
  induction x generalizing s with
  | nil => exact ok
  | cons e q ih =>
    obtain ⟨pos,lt,bd,top⟩ := frame.place _ _ v ok.1.1
    have high := frame.block _ _ v ok.1.1 e.dest (by omega) lt
    constructor
    · refine ⟨ok.1.1,?_⟩
      intro gu i low hi
      have valid := (cleanIff frame v ok.1.1 gu).mp ok.1.2
      have cmp := base _ valid (by simp [shift,endrow]) i (by omega)
      have inc := Priority.monotone (frame.valid _ v) e.src i low (by omega)
      unfold shift at cmp
      rw [ite_eq_left ⟨low,hi⟩] at cmp
      omega
    · apply ih (frame.advance _ _ v ok.1.1) _ ok.2
      simp [takeStep,bump,show ¬(e.dest ≤ b.d ∧ b.d < e.src) by omega,endrow]

end Orders
