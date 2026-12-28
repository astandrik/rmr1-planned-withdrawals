import Swap

/-!
Paths are indexed by their exact number of insertions or adjacent swaps.
Both endpoints of each edit must be successful. Passing through invalid
orders is not counted as a path.
-/
namespace Orders

abbrev Word := List Event

inductive Insert : Word → Word → Prop
  | front (e : Event) (u z : Word) : u ≠ [] → Insert (u ++ e::z) (e::(u ++ z))
  | later (g : Event) {x y} : Insert x y → Insert (g::x) (g::y)

inductive SwapDown : Word → Word → Prop
  | first (f g : Event) (z : Word) : g.rank < f.rank → SwapDown (f::g::z) (g::f::z)
  | later (e : Event) {x y} : SwapDown x y → SwapDown (e::x) (e::y)

inductive Route (b : Board) (s : State) (move : Word → Word → Prop) :
    Word → Word → Nat → Prop
  | stay {x} : Success b s x → Route b s move x x 0
  | edge {x y} : Success b s x → Success b s y → move x y → Route b s move x y 1
  | back {x y n} : Route b s move x y n → Route b s move y x n
  | join {x y z m n} :
      Route b s move x y m → Route b s move y z n → Route b s move x z (m+n)

variable {b : Board} {s : State} {e : Event} {x y : Word} {n : Nat}

theorem liftInsert (head : Enabled b s e)
    (path : Route b (takeStep s e) Insert x y n) : Route b s Insert (e::x) (e::y) n := by
  induction path with
  | stay ok => exact .stay ⟨head,ok⟩
  | edge ok ok' move => exact .edge ⟨head,ok⟩ ⟨head,ok'⟩ (.later e move)
  | back _ ih => exact .back ih
  | join _ _ ih1 ih2 => exact .join ih1 ih2

theorem greedySuccess (h : Greedy b s x) : Success b s x := by
  induction x generalizing s with
  | nil => exact h
  | cons _ _ ih => exact ⟨h.1.1,ih h.2⟩

theorem uniqueGreedy (r : Frame b) (v : b.ordinary s)
    (g : Greedy b s x) (g' : Greedy b s y) : x = y := by
  induction x generalizing s y with
  | nil =>
    cases y with
    | nil => rfl
    | cons e _ => exact False.elim (g e g'.1.1.1.1)
  | cons e z ih =>
    cases y with
    | nil => exact False.elim (g' e g.1.1.1.1)
    | cons f w =>
      have a := g.1.2 f g'.1.1
      have c := g'.1.2 e g.1.1
      have eq := r.sameRank s e f v g.1.1.1 g'.1.1.1 (by omega)
      subst f
      rw [ih (r.advance s e v g.1.1.1) g.2 g'.2]

theorem toGreedy (r : Frame b) (v : b.ordinary s) (ok : Success b s x) :
    ∃ w m, Greedy b s w ∧ Route b s Insert x w m ∧ m ≤ x.length ∧ w.length = x.length := by
  suffices all : ∀ i s x, b.ordinary s → Success b s x → x.length < i →
      ∃ w m, Greedy b s w ∧ Route b s Insert x w m ∧ m ≤ x.length ∧ w.length = x.length by
    exact all (x.length+1) s x v ok (by omega)
  intro i
  induction i with
  | zero => intro _ _ _ _ lt; omega
  | succ i ih =>
    intro t word valid legal small
    cases word with
    | nil => exact ⟨[],0,legal,.stay legal,by simp,by simp⟩
    | cons f tail =>
      obtain ⟨a,minimal⟩ := existsMin legal.1
      obtain ⟨u,z,split,hi⟩ := cutMinimum r valid minimal (f::tail) legal
      rw [split] at legal small ⊢
      have rest := insertion r u z valid minimal.1.1 hi legal
      have sz : (u ++ z).length < i := by simp at small ⊢; omega
      obtain ⟨w,m,g,path,bound,len⟩ :=
        ih _ _ (r.advance t a valid minimal.1.1) rest sz
      have flip : ∃ j, j ≤ 1 ∧ Route b t Insert (u ++ a::z) (a::(u ++ z)) j := by
        by_cases emp : u = []
        · subst u
          exact ⟨0,by omega,.stay legal⟩
        exact ⟨1,by omega,.edge legal ⟨minimal.1,rest⟩ (.front a u z emp)⟩
      obtain ⟨j,hj,move⟩ := flip
      refine ⟨a::w,j+m,⟨minimal,g⟩,.join move (liftInsert minimal.1 path),?_,?_⟩
      · simp only [List.length_append,List.length_cons] at bound ⊢
        omega
      · simp only [List.length_append,List.length_cons] at len ⊢
        omega

theorem insertionBound (r : Frame b) (v : b.ordinary s)
    (sx : Success b s x) (sy : Success b s y) :
    ∃ m, Route b s Insert x y m ∧ m ≤ 2 * x.length := by
  obtain ⟨u,mu,gu,pu,bu,lu⟩ := toGreedy r v sx
  obtain ⟨z,mz,gz,pz,bz,lz⟩ := toGreedy r v sy
  have eq := uniqueGreedy r v gu gz
  subst z
  exact ⟨mu+mz,.join pu (.back pz),by omega⟩

def lowerCount (r : Nat) : Word → Nat
  | [] => 0
  | e::z => (if e.rank < r then 1 else 0) + lowerCount r z

def inversions : Word → Nat
  | [] => 0
  | e::z => lowerCount e.rank z + inversions z

theorem countBound (r : Nat) (w : Word) : lowerCount r w ≤ w.length := by
  induction w with
  | nil => simp [lowerCount]
  | cons e u ih =>
    rw [lowerCount,List.length_cons]
    split <;> omega

theorem invBound (w : Word) : 2 * inversions w + w.length ≤ w.length * w.length := by
  induction w with
  | nil => simp [inversions]
  | cons e z ih =>
    have := countBound e.rank z
    rw [inversions,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem reduces (move : SwapDown x y) :
    x.length = y.length ∧ inversions y + 1 = inversions x ∧
      ∀ r, lowerCount r y = lowerCount r x := by
  induction move with
  | first f g z lt =>
    refine ⟨by simp,?_,?_⟩
    · simp only [inversions,lowerCount,ite_eq_left lt,
        ite_eq_right (show ¬ f.rank < g.rank by omega)]
      omega
    · intro r
      simp only [lowerCount]
      omega
  | later e _ ih =>
    obtain ⟨len,dec,cnt⟩ := ih
    refine ⟨by simp [len],?_,?_⟩
    · rw [inversions,inversions,cnt]
      omega
    · intro r
      simp [lowerCount,cnt r]


theorem descent (r : Frame b) (room : Room b) (v : b.ordinary s) (ok : Success b s x) :
    Greedy b s x ∨ ∃ z, SwapDown x z ∧ Success b s z := by
  induction x generalizing s with
  | nil => exact .inl ok
  | cons f w ih =>
    have valid := r.advance _ _ v ok.1.1
    rcases ih valid ok.2 with hg|⟨z,dec,succ⟩
    · obtain ⟨e,me⟩ := existsMin ok.1
      have le := me.2 f ok.1
      by_cases same : e.rank = f.rank
      · have eq := r.sameRank _ _ _ v me.1.1 ok.1.1 same
        subst e
        exact .inl ⟨me,hg⟩
      have gt : e.rank < f.rank := by omega
      cases w with
      | nil =>
        have next := readyAfter me.1.1 (show e ≠ f by intro eq; subst e; omega)
        exact False.elim (hg e next.1)
      | cons g z =>
        obtain ⟨lt,good⟩ := lastDeparture r room v me ok.1 gt hg.1 (g::z) ok.2
        refine .inr ⟨g::f::z,.first f g z lt,good,higherStillEnabled r v good.1 ok.1 lt,?_⟩
        rw [commute]
        exact ok.2.2
    · exact .inr ⟨f::z,.later f dec,ok.1,succ⟩

theorem swapToGreedy (r : Frame b) (room : Room b) (v : b.ordinary s) (ok : Success b s x) :
    ∃ w m, Greedy b s w ∧ Route b s SwapDown x w m ∧
      m ≤ inversions x ∧ w.length = x.length := by
  suffices h : ∀ n x, inversions x < n → Success b s x →
      ∃ w m, Greedy b s w ∧ Route b s SwapDown x w m ∧
        m ≤ inversions x ∧ w.length = x.length by
    exact h (inversions x + 1) x (by omega) ok
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro u fin done
    rcases descent r room v done with g|⟨y,move,sy⟩
    · exact ⟨u,0,g,.stay done,by omega,rfl⟩
    obtain ⟨len,dec,_⟩ := reduces move
    obtain ⟨w,m,gr,path,sm,sz⟩ := ih y (by omega) sy
    exact ⟨w,1+m,gr,.join (.edge done sy move) path,by omega,sz.trans len.symm⟩

theorem adjacentBound (r : Frame b) (room : Room b) (v : b.ordinary s)
    (sx : Success b s x) (sy : Success b s y) :
    ∃ m, Route b s SwapDown x y m ∧ m ≤ x.length * (x.length-1) := by
  obtain ⟨u,i,gu,pu,bi,lu⟩ := swapToGreedy r room v sx
  obtain ⟨z,j,gz,pz,bj,lz⟩ := swapToGreedy r room v sy
  have eq := uniqueGreedy r v gu gz
  subst z
  have len : y.length = x.length := lz.symm.trans lu
  have b1 := invBound x
  have b2 := invBound y
  rw [len] at b2
  refine ⟨i+j,.join pu (.back pz),?_⟩
  have rule : x.length * (x.length-1) = x.length*x.length - x.length := by
    rw [Nat.mul_sub,Nat.mul_one]
  rw [rule]
  omega

/-- Every ordinary input state admitting a successful suffix has a unique
greedy suffix. This does not require strict room or any greedy prefix. -/
theorem greedyIff (r : Frame b) (v : b.ordinary s) :
    (∃ w, Success b s w) ↔
    ∃ w, Greedy b s w ∧ ∀ z, Greedy b s z → w = z := by
  constructor
  · rintro ⟨x,ok⟩
    obtain ⟨w,_,g,_⟩ := toGreedy r v ok
    exact ⟨w,g,fun _ gz ↦ uniqueGreedy r v g gz⟩
  · rintro ⟨w,g,_⟩
    exact ⟨w,greedySuccess g⟩

end Orders
