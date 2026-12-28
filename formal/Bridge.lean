import Exchange

/-!
Daily cumulative counts. A completion consists of a retained path plus a
nondecreasing residual inside the available supply, ending at e by day H.
The chronological assignment argument connecting this model to named rows
is supplied separately in the paper.
-/
open Exchange
namespace Bridge

def plus (p q : Trace) : Trace := fun i ↦ p i + q i

structure Capacity (H : Nat) (D R : Trace) : Prop where
  stop : ∀ t, H ≤ t → R t = R H
  le : ∀ t, R t ≤ D t
  supply : ∀ i j, i ≤ j → D i - R i ≤ D j - R j

structure Residual (H e : Nat) (D R u : Trace) : Prop where
  start : u 0 = 0
  limit : ∀ t, H ≤ t → u t = e
  nondec : ∀ t, u t ≤ u (t+1)
  ok : ∀ t, R t + u t ≤ D t

def parked (H e : Nat) : Trace := fun i ↦ if i < H then 0 else e

def one (H e : Nat) (a : Trace) (j : Nat) : Trace :=
  fun i ↦ if i < H then (if j ≤ a i then 1 else 0) else e

def Edge (H : Nat) (G : Trace → Prop) (x y : Trace) : Prop :=
  G x ∧ G y ∧ ∃ j, 0 < j ∧ j < H ∧ y = raise x j

def free (D R : Trace) : Rules where
  low := fun _ ↦ 0
  high := fun i ↦ D i - R i
  gate := fun i x ↦ x + D i + 1
  mono := by intros; omega
  room := by intros; omega

variable {H e k d : Nat} {R D u v a p q : Trace} {b : Rules}

theorem flat (pos : 0 < H) (c : Capacity H D R) (z : R H + e ≤ D H) :
    Residual H e D R (parked H e) := by
  constructor
  · simp [parked,pos]
  · intro t ht
    simp [parked,Nat.not_lt.mpr ht]
  · intro t
    unfold parked
    split <;> split <;> omega
  · intro t
    have := c.le t
    unfold parked
    split
    · omega
    · have := c.supply H t (by omega)
      omega

theorem equivalence (c : Capacity H D R) :
    Residual H e D R u ↔ Fits (free D R) H u ∧ u H = e := by
  constructor
  · intro f
    refine ⟨⟨f.start,?_,?_,f.nondec,?_⟩,f.limit H (by omega)⟩
    · intro i hi
      rw [f.limit i hi, f.limit H (by omega)]
    · intro i _
      have := f.ok i
      simp only [free]
      omega
    · intro i _
      have := f.ok (i+1)
      simp only [free]
      omega
  · rintro ⟨h,eq⟩
    refine ⟨h.first,?_,h.grows,?_⟩
    · intro i hi
      exact (h.flat i hi).trans eq
    · intro t
      have := c.le t
      by_cases ht : t ≤ H
      · have ih := h.bands t ht
        simp only [free] at ih
        omega
      · have ih := h.bands H (by omega)
        simp only [free] at ih
        have := c.supply H t (by omega)
        have := h.flat t (by omega)
        omega

theorem fiber (c : Capacity H D R) {G : Trace → Prop}
    (cover : ∀ w, Residual H e D R w → G (plus R w))
    (fu : Residual H e D R u) (fv : Residual H e D R v) :
    Link (Edge H G) (plus R u) (plus R v) := by
  obtain ⟨hu,eu⟩ := (equivalence c).mp fu
  obtain ⟨hv,ev⟩ := (equivalence c).mp fv
  have h := walk (fun _ ↦ False) e hu hv eu ev (by intro _ bad; contradiction)
  clear hu hv eu ev fu fv
  induction h with
  | refl => exact .refl _
  | rev _ ih => exact .rev ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | edge edge =>
    obtain ⟨f,g,x,y,i,ip,ih,_,r⟩ := edge
    apply Link.edge
    refine ⟨cover _ ((equivalence c).mpr ⟨f,x⟩),
      cover _ ((equivalence c).mpr ⟨g,y⟩),i,ip,ih,?_⟩
    funext j
    simp only [r,plus,raise]
    split <;> omega

/-- Expansion from distinct occupied dates to every day. -/
structure Clock (H d : Nat) (a : Trace) : Prop where
  zero : a 0 = 0
  last : ∀ t, H ≤ t → a t = d
  grows : ∀ t, a t ≤ a (t+1)
  hits : ∀ t j, j ≤ a t → ∃ s, s ≤ t ∧ a s = j

theorem singleMove (h : 0 < H) (cl : Clock H d a) (en : 0 < e) (c : Capacity H D R)
    (endok : R H + e ≤ D H) (j : Nat) (jp : 0 < j)
    (slack : ∀ i, j ≤ a i → R i < D i) :
    Residual H e D R (one H e a j) := by
  constructor
  · simp [one,h,cl.zero,Nat.not_le.mpr jp]
  · intro t ht
    simp [one,Nat.not_lt.mpr ht]
  · intro t
    have := cl.grows t
    unfold one
    split <;> split <;> (try split) <;> (try split) <;> omega
  · intro t
    have := c.le t
    unfold one
    split
    · split
      · have := slack t (by omega)
        omega
      · omega
    · have := c.supply H t (by omega)
      omega


def stretch (a p : Trace) : Trace := fun i ↦ p (a i)

theorem crossing (h : 0 < H) (cl : Clock H d a) (en : 0 < e)
    (c : Capacity H D (stretch a p)) (c' : Capacity H D (stretch a q))
    (endok : stretch a p H + e ≤ D H)
    (j : Nat) (jp : 0 < j) (jd : j < d) (move : q = raise p j) :
    ∃ u v, Residual H e D (stretch a p) u ∧ Residual H e D (stretch a q) v ∧
      plus (stretch a p) u = plus (stretch a q) v := by
  have r : ∀ t, stretch a q t = if a t = j then stretch a p t + 1 else stretch a p t :=
    by intro t; simp only [move,stretch,raise]
  have slack : ∀ i, j ≤ a i → stretch a p i < D i := by
    intro i le
    obtain ⟨s,st,sj⟩ := cl.hits i j le
    have lt := c'.le s
    rw [r s,ite_eq_left sj] at lt
    have := c.supply s i st
    omega
  have last : stretch a q H = stretch a p H := by
    have := cl.last H (by omega)
    rw [r H,ite_eq_right (by omega)]
  refine ⟨one H e a j,one H e a (j+1),singleMove h cl en c endok j jp slack,?_,?_⟩
  · apply singleMove h cl en c' (by omega) (j+1) (by omega)
    intro i hi
    rw [r i,ite_eq_right (by omega)]
    exact slack i (by omega)
  · funext t
    have := cl.last t
    simp only [plus,one,r]
    split <;> split <;> (try split) <;> (try split) <;> omega

/-- Admissible projected exit curves after fixing the minimum retained endpoint k. -/
def Admissible (b : Rules) (d H k e : Nat) (D a z : Trace) : Prop :=
  ∃ p u, Fits b d p ∧ p d = k ∧ Residual H e D (stretch a p) u ∧
    z = plus (stretch a p) u

theorem across (h : 0 < H) (cl : Clock H d a) (en : 0 < e)
    (all : ∀ p, Fits b d p → p d = k → Capacity H D (stretch a p))
    (ok : k + e ≤ D H) (link : Link (Move b d k (fun _ ↦ False)) p q) :
    Link (Edge H (Admissible b d H k e D a))
      (plus (stretch a p) (parked H e)) (plus (stretch a q) (parked H e)) := by
  induction link with
  | refl => exact .refl _
  | rev _ ih => exact .rev ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | @edge x y t =>
    obtain ⟨hx,hy,ex,ey,j,jp,jd,m0,m⟩ := t
    have cx := all x hx ex
    have cy := all y hy ey
    have xx : stretch a x H + e ≤ D H := by
      simpa [stretch,cl.last H (by omega),ex] using ok
    have yy : stretch a y H + e ≤ D H := by
      simpa [stretch,cl.last H (by omega),ey] using ok
    obtain ⟨u,v,rx,ry,same⟩ := crossing h cl en cx cy xx j jp jd m
    refine .trans (fiber cx ?_ (flat h cx xx) rx) ?_
    · intro w f
      exact ⟨x,w,hx,ex,f,rfl⟩
    rw [same]
    exact fiber cy (fun w f ↦ ⟨y,w,hy,ey,f,rfl⟩) ry (flat h cy yy)

/-- All admissible daily profiles lie in the same component if e is positive. -/
theorem connected (h : 0 < H) (cl : Clock H d a) (en : 0 < e)
    (all : ∀ p, Fits b d p → p d = k → Capacity H D (stretch a p))
    (ok : k + e ≤ D H)
    (x y : Trace) (ax : Admissible b d H k e D a x) (ay : Admissible b d H k e D a y) :
    Link (Edge H (Admissible b d H k e D a)) x y := by
  obtain ⟨p,u,hp,ep,ru,rfl⟩ := ax
  obtain ⟨q,v,hq,eq,rv,rfl⟩ := ay
  have cp := all p hp ep
  have cq := all q hq eq
  have z := walk (fun _ ↦ False) k hp hq ep eq (by intros; contradiction)
  have e1 : stretch a p H + e ≤ D H := by simpa [stretch,cl.last H (by omega),ep] using ok
  have e2 : stretch a q H + e ≤ D H := by simpa [stretch,cl.last H (by omega),eq] using ok
  refine .trans ?_ (.trans (across h cl en all ok z) ?_)
  · exact fiber cp (fun w f ↦ ⟨p,w,hp,ep,f,rfl⟩) ru (flat h cp e1)
  · exact fiber cq (fun w f ↦ ⟨q,w,hq,eq,f,rfl⟩) (flat h cq e2) rv

end Bridge
