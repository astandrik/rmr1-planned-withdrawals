import Bridge

/-!
The observed number of completed exits at H is k+e. The actual retained
endpoint may be larger than k, the minimum one allowed by the suffix.
-/
open Exchange Bridge
namespace Envelope

variable {H k d e : Nat} {p q a D R v : Trace} {b : Rules}

/-- Since count paths are constant from H, these are cumulative exit counts. -/
def All (b : Rules) (d H total : Nat) (D a : Trace) (K : Nat → Prop) (z : Trace) : Prop :=
  ∃ p u f, Fits b d p ∧ K (p d) ∧ p d + f = total ∧
    Residual H f D (stretch a p) u ∧ z = plus (stretch a p) u

theorem liftResidual (c : Clock H d a) (hp : Fits b d p)
    {f : Nat} (last : k ≤ p d) (total : p d + e = k + f)
    (vok : Residual H e D (stretch a p) v) :
    Residual H f D (stretch a (fun i ↦ min (p i) k))
      (fun t ↦ v t + (p (a t) - k)) := by
  constructor
  · simp [vok.start,c.zero,hp.first]
  · intro i hi
    simp only [vok.limit i hi,c.last i hi]
    omega
  · intro i
    have := vok.nondec i
    have := toEnd hp _ _ (c.grows i)
    omega
  · intro i
    have hv := vok.ok i
    simp only [stretch] at hv ⊢
    omega

theorem reduce (K : Nat → Prop) (c : Clock H d a) (hp : Fits b d p)
    (ep : p d = k) (ok : K k)
    (least : ∀ q, Fits b d q → K (q d) → k ≤ q d) (z : Trace) :
    All b d H (k+e) D a K z ↔ Admissible b d H k e D a z := by
  constructor
  · rintro ⟨q,u,f,hq,kq,t,valid,rfl⟩
    have g := least q hq kq
    have cut := clipped hp hq
    rw [ep] at cut
    refine ⟨fun i ↦ min (q i) k,_,cut,Nat.min_eq_right g,
      liftResidual c hq g t valid,?_⟩
    funext i
    simp only [plus,stretch]
    omega
  · rintro ⟨q,u,hq,kq,valid,rfl⟩
    refine ⟨q,u,e,hq,?_,by omega,valid,rfl⟩
    rwa [kq]

/-- Exact lower and upper completion curves for exits, not survival. -/
def few (H e : Nat) (R : Trace) := plus R (parked H e)

def many (D R : Trace) (e : Nat) : Trace := fun t ↦ min (D t) (R t + e)

theorem attains (pos : 0 < H) (origin : D 0 = 0) (c : Capacity H D R) (ok : R H + e ≤ D H) :
    (∃ u, Residual H e D R u ∧ few H e R = plus R u) ∧
    (∃ u, Residual H e D R u ∧ many D R e = plus R u) := by
  refine ⟨⟨_,flat pos c ok,rfl⟩,fun i ↦ min (D i - R i) e,?_,?_⟩
  · constructor
    · have := c.le 0
      omega
    · intro i hi
      have := c.supply H i hi
      omega
    · intro i
      have := c.supply i (i+1) (by omega)
      omega
    · intro i
      have := c.le i
      omega
  · funext t
    have := c.le t
    simp only [many,plus]
    omega

theorem bounded (r : Residual H e D R v) (i : Nat) :
    few H e R i ≤ plus R v i ∧ plus R v i ≤ many D R e i := by
  have := r.ok i
  have final : v i ≤ e := by
    by_cases h : H ≤ i
    · simp [r.limit i h]
    have m : ∀ j, i ≤ j → v i ≤ v j := by
      intro j
      induction j with
      | zero =>
        intro hh
        simp [show i = 0 by omega]
      | succ j ih =>
        intro hh
        by_cases h0 : i = j + 1
        · simp [h0]
        exact Nat.le_trans (ih (by omega)) (r.nondec j)
    have hv := m H (by omega)
    rwa [r.limit H (by omega)] at hv
  simp only [few,many,parked,plus]
  split
  · omega
  · have := r.limit i (by omega)
    omega


/-- The extremal projected profiles are themselves attained. -/
theorem endpoints (pos : 0 < H) (origin : D 0 = 0) (cl : Clock H d a)
    (all : ∀ r, Fits b d r → r d = k → Capacity H D (stretch a r))
    (ok : k + e ≤ D H) (hp : Fits b d p) (hq : Fits b d q)
    (ep : p d = k) (eq : q d = k)
    (limits : ∀ r, Fits b d r → r d = k → under p r ∧ under r q) :
    Admissible b d H k e D a (few H e (stretch a p)) ∧
    Admissible b d H k e D a (many D (stretch a q) e) ∧
    ∀ z, Admissible b d H k e D a z → ∀ i,
      few H e (stretch a p) i ≤ z i ∧ z i ≤ many D (stretch a q) e i := by
  have v : stretch a p H + e ≤ D H := by simpa [stretch,cl.last H (by omega),ep] using ok
  have w : stretch a q H + e ≤ D H := by simpa [stretch,cl.last H (by omega),eq] using ok
  obtain ⟨u,hu,eu⟩ := (attains pos origin (all p hp ep) v).1
  obtain ⟨j,hj,ej⟩ := (attains pos origin (all q hq eq) w).2
  refine ⟨⟨p,u,hp,ep,hu,eu⟩,⟨q,j,hq,eq,hj,ej⟩,?_⟩
  rintro _ ⟨r,f,hr,er,hf,rfl⟩ i
  have lim := bounded hf i
  have minr := (limits r hr er).1 (a i)
  have maxr := (limits r hr er).2 (a i)
  simp only [few,many,plus,stretch] at lim ⊢
  omega

theorem interpolation {G : Trace → Prop} {x y : Trace} (link : Link (Edge H G) x y)
    (cost : Trace → Nat) (step : ∀ u v, Edge H G u v →
      cost u ≤ cost v + 1 ∧ cost v ≤ cost u + 1)
    (t : Nat) (lo : cost x < t) (hi : t ≤ cost y) : ∃ z, G z ∧ cost z = t := by
  apply Classical.byContradiction
  intro deny
  suffices h : cost x < t ↔ cost y < t by
    have := h.mp lo
    omega
  clear hi lo
  induction link with
  | refl => rfl
  | rev _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @edge u v edge =>
    have := step u v edge
    have left : cost u ≠ t := fun he ↦ deny ⟨u,edge.1,he⟩
    have right : cost v ≠ t := fun he ↦ deny ⟨v,edge.2.1,he⟩
    omega

def area (n : Nat) (z : Trace) : Nat → Nat
  | 0 => 0
  | t+1 => area n z t + (n - z t)

theorem daily (n j : Nat) (z : Trace) (h : Nat) :
    area n (raise z j) h ≤ area n z h ∧
    area n z h ≤ area n (raise z j) h + (if j < h then 1 else 0) := by
  induction h with
  | zero => simp [area]
  | succ t ih =>
    simp only [area]
    by_cases eq : j = t
    · subst j
      simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true] at ih ⊢
      rw [show raise z t t = z t + 1 by simp [raise]]
      omega
    · rw [show raise z j t = z t by simp [raise, Ne.symm eq]]
      split at ih <;> split <;> omega

/-- The area conclusion follows for the full projection, prior to trimming. -/
theorem noHoles (K : Nat → Prop) (h : 0 < H) (cl : Clock H d a) (en : 0 < e)
    (all : ∀ r, Fits b d r → r d = k → Capacity H D (stretch a r))
    (ok : k + e ≤ D H) (hp : Fits b d p) (ep : p d = k) (keep : K k)
    (least : ∀ q, Fits b d q → K (q d) → k ≤ q d)
    (x y : Trace) (ax : All b d H (k+e) D a K x) (ay : All b d H (k+e) D a K y)
    (n t : Nat) (lo : area n x H ≤ t) (hi : t ≤ area n y H) :
    ∃ z, All b d H (k+e) D a K z ∧ area n z H = t := by
  by_cases eq : area n x H = t
  · exact ⟨x,ax,eq⟩
  have red := reduce (D := D) (e := e) K cl hp ep keep least
  have walk := connected h cl en all ok x y ((red x).mp ax) ((red y).mp ay)
  obtain ⟨z,valid,score⟩ :=
    interpolation walk (fun v ↦ area n v H) (by
      rintro u v ⟨_,_,j,_,_,rfl⟩
      have := daily n j u H
      split at this <;> omega) t (by omega) hi
  exact ⟨z, (red z).mpr valid,score⟩

end Envelope
