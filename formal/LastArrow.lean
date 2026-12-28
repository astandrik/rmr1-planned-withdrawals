import Singleton

/-!
One extra precedence per relevant level. Event indices are positions
in the ordinary order under test. The unique arrow for level l connects
the last eligible guard to the rank-(l+2) event crossing the pivot.
-/

open Priority FirstSmaller Singleton
namespace LastArrow

def Candidate (a : Schedule) (l j e : Nat) : Prop :=
  e < a.count ∧ Guard a e ∧ a.rank e = l ∧ a.src e ≤ j

def FinalGuard (a : Schedule) (l j e : Nat) : Prop :=
  Candidate a l j e ∧ ∀ t, Candidate a l j t → t ≤ e

def Trigger (a : Schedule) (l j f : Nat) : Prop :=
  f < a.count ∧ a.x f (j+1) ≤ l+1 ∧ l+2 ≤ a.x (f+1) (j+1)

def Arrow (a : Schedule) (tests : Demand) (l e f : Nat) : Prop :=
  ∃ j, Pivot a tests l j ∧ FinalGuard a l j e ∧ Trigger a l j f

def Ordered (a : Schedule) (tests : Demand) : Prop :=
  ∀ l e f, Arrow a tests l e f → e < f

variable {a : Schedule} {c : Row} {tests : Demand}

theorem latest (P : Nat → Prop) (n : Nat) (h : ∃ i, i < n ∧ P i) :
    ∃ j, j < n ∧ P j ∧ ∀ i, i < n → P i → i ≤ j := by
  classical
  induction n with
  | zero =>
    obtain ⟨i,hi,_⟩ := h
    omega
  | succ n ih =>
    by_cases yes : P n
    · exact ⟨n,by omega,yes,by intros; omega⟩
    obtain ⟨i,h1,h2⟩ := h
    have lt : i < n := by
      by_cases eq : i = n
      · subst i; contradiction
      omega
    obtain ⟨j,hj,fj,top⟩ := ih ⟨i,lt,h2⟩
    refine ⟨j,by omega,fj,?_⟩
    intro q hq fq
    by_cases eq : q = n
    · subst q; contradiction
    exact top q (by omega) fq

theorem lastExists (l j n : Nat) (cand : Candidate a l j n) :
    ∃ e, FinalGuard a l j e ∧ n ≤ e := by
  obtain ⟨e,_,atE,top⟩ :=
    latest (Candidate a l j) a.count ⟨n,cand.1,cand⟩
  exact ⟨e,⟨atE,fun t ht ↦ top t ht.1 ht⟩,top n cand.1 cand⟩

theorem triggerAt (w : Walk a c tests) (l j n : Nat) (p : Pivot a tests l j)
    (bd : n ≤ a.count) (reached : l+2 ≤ a.x n (j+1)) :
    ∃ f, Trigger a l j f ∧ f < n := by
  have pivot := p.2.2.1
  obtain ⟨f,fn,lo,hi,rk⟩ := Singleton.cross w n (j+1) (l+2) bd (by omega) reached
  have := w.block f (j+1) (by omega) lo hi
  exact ⟨f,⟨by omega,by omega,by omega⟩,fn⟩

theorem unique (w : Walk a c tests) {l e f q t : Nat}
    (r : Arrow a tests l e f) (s : Arrow a tests l q t) : e = q ∧ f = t := by
  obtain ⟨j,p,last,hf⟩ := r
  obtain ⟨i,p',last',ht⟩ := s
  have same := pivotUnique w p p'
  subst i
  have := last.2 q last'.1
  have := last'.2 e last.1
  refine ⟨by omega,?_⟩
  obtain ⟨fbd,flo,fhi⟩ := hf
  obtain ⟨tbd,tlo,thi⟩ := ht
  by_cases lt : f < t
  · have := grows w (f+1) t (j+1) lt (by omega)
    omega
  by_cases gt : t < f
  · have := grows w (t+1) f (j+1) gt (by omega)
    omega
  omega

theorem rankBounds (w : Walk a c tests) {l e f : Nat} (r : Arrow a tests l e f) :
    0 < l ∧ l+2 ≤ a.x 0 a.d ∧ a.rank e = l ∧ a.rank f = l+2 := by
  obtain ⟨j,⟨jd,lo,_,_⟩,⟨⟨_,_,rk,_⟩,_⟩,⟨bd,l1,l2⟩⟩ := r
  have := Priority.monotone (w.feasible (f+1) bd).1 (j+1) a.d (by omega) (by omega)
  have := terminal w (f+1) bd
  have := Singleton.step w f (j+1) bd
  omega

theorem localToOrder (w : Walk a c tests) (ok : Local a tests) :
    Ordered a tests := by
  rintro l e f ⟨j,p,⟨⟨bound,gu,rk,src⟩,_⟩,⟨fb,_,above⟩⟩
  have eq := ok e bound gu j (by rwa [rk]) src
  have st := w.same e (j+1) bound (.inr (by omega))
  by_cases late : e < f
  · exact late
  have := grows w (f+1) (e+1) (j+1) (by omega) bound
  omega

theorem orderToLocal (w : Walk a c tests) (ok : Ordered a tests) : Local a tests := by
  intro n hn gn j p src
  apply Classical.byContradiction
  intro bad
  obtain ⟨e,last,ne⟩ :=
    lastExists (a.rank n) j n (a := a) ⟨hn,gn,rfl,src⟩
  obtain ⟨f,tr,fn⟩ := triggerAt w (a.rank n) j n p (by omega) (by omega)
  have := ok (a.rank n) e f ⟨j,p,last,tr⟩
  omega

/-- Uniform equivalence on every ordinary full chain satisfying the stated
comparability condition. Together with unique and rankBounds, only one new
arrow per level 1,...,k-2 is required in addition to the slack tests. -/
theorem exactOrders (w : Walk a c tests) :
    Actual a tests ↔ Augmented a ∧ Ordered a tests := by
  rw [localIff w]
  exact ⟨fun h ↦ ⟨h.1,localToOrder w h.2⟩, fun h ↦ ⟨h.1,orderToLocal w h.2⟩⟩

end LastArrow
