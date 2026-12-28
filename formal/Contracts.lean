import Envelope
import Components
import Certificate
import Priority
import Flat
import Fixed
import SharpFamily

/-! Frozen literal statements, applied after a separate import. -/

-- Exchange.join
example : ∀ {b : Exchange.Rules} {d : Nat} {p q : Exchange.Trace}, Exchange.Fits b d p →
    Exchange.Fits b d q → Exchange.Fits b d fun i ↦ max (p i) (q i) :=
  @Exchange.join
#print axioms Exchange.join

-- Exchange.toEnd
example : ∀ {b : Exchange.Rules} {d : Nat} {p : Exchange.Trace}, Exchange.Fits b d p → ∀ (i j :
    Nat), i ≤ j → p i ≤ p j :=
  @Exchange.toEnd
#print axioms Exchange.toEnd

-- Exchange.clipped
example : ∀ {b : Exchange.Rules} {d : Nat} {p q : Exchange.Trace}, Exchange.Fits b d p →
    Exchange.Fits b d q → Exchange.Fits b d fun i ↦ min (q i) (p d) :=
  @Exchange.clipped
#print axioms Exchange.clipped

-- Exchange.seek
example : ∀ {b : Exchange.Rules} {d : Nat} {p q : Exchange.Trace}, Exchange.Fits b d p →
    Exchange.Fits b d q → Exchange.under p q → ∀ (j : Nat), j < d → p j < q j → p j < p (j + 1) →
    ∃ i, i + 1 < d ∧ p (i + 1) < q (i + 1) ∧ p (i + 1) < p (i + 2) ∧ p (i + 1) < b.gate (i + 1)
    (p i) :=
  @Exchange.seek
#print axioms Exchange.seek

-- Exchange.findRise
example : ∀ {b : Exchange.Rules} {d : Nat} {p q : Exchange.Trace}, Exchange.Fits b d p →
    Exchange.Fits b d q → Exchange.under p q → p ≠ q → p d = q d → ∃ j, j < d ∧ p j < q j ∧ p j <
    p (j + 1) :=
  @Exchange.findRise
#print axioms Exchange.findRise

-- Exchange.up
example : ∀ {b : Exchange.Rules} {d : Nat} {p q : Exchange.Trace}, Exchange.Fits b d p →
    Exchange.Fits b d q → Exchange.under p q → p ≠ q → p d = q d → ∃ j, 0 < j ∧ j < d ∧ p j < q j
    ∧ Exchange.Fits b d (Exchange.raise p j) ∧ Exchange.under (Exchange.raise p j) q :=
  @Exchange.up
#print axioms Exchange.up

-- Exchange.decreases
example : ∀ {p q : Exchange.Trace} (i : Nat), p i < q i → ∀ (n : Nat), (Exchange.diff
    (Exchange.raise p i) q n + if i < n then 1 else 0) = Exchange.diff p q n :=
  @Exchange.decreases
#print axioms Exchange.decreases

-- Exchange.walkUp
example : ∀ {b : Exchange.Rules} {d : Nat} {p q : Exchange.Trace} (frozen : Nat → Prop) (k :
    Nat), Exchange.Fits b d p → Exchange.Fits b d q → p d = k → q d = k → Exchange.under p q → (∀
    (i : Nat), frozen i → p i = q i) → Exchange.Link (Exchange.Move b d k frozen) p q :=
  @Exchange.walkUp
#print axioms Exchange.walkUp

-- Exchange.walk
example : ∀ {b : Exchange.Rules} {d : Nat} {p q : Exchange.Trace} (frozen : Nat → Prop) (k :
    Nat), Exchange.Fits b d p → Exchange.Fits b d q → p d = k → q d = k → (∀ (i : Nat), frozen i
    → p i = q i) → Exchange.Link (Exchange.Move b d k frozen) p q :=
  @Exchange.walk
#print axioms Exchange.walk

-- Exchange.coordinateFixed
example : ∀ {b : Exchange.Rules} {d : Nat} {p q : Exchange.Trace} (frozen : Nat → Prop) (k :
    Nat), Exchange.Link (Exchange.Move b d k frozen) p q → ∀ (i : Nat), frozen i → p i = q i :=
  @Exchange.coordinateFixed
#print axioms Exchange.coordinateFixed

-- Bridge.flat
example : ∀ {H e : Nat} {R D : Exchange.Trace}, 0 < H → Bridge.Capacity H D R → R H + e ≤ D H →
    Bridge.Residual H e D R (Bridge.parked H e) :=
  @Bridge.flat
#print axioms Bridge.flat

-- Bridge.equivalence
example : ∀ {H e : Nat} {R D u : Exchange.Trace}, Bridge.Capacity H D R → (Bridge.Residual H e D
    R u ↔ Exchange.Fits (Bridge.free D R) H u ∧ u H = e) :=
  @Bridge.equivalence
#print axioms Bridge.equivalence

-- Bridge.fiber
example : ∀ {H e : Nat} {R D u v : Exchange.Trace}, Bridge.Capacity H D R → ∀ {G : Exchange.Trace
    → Prop}, (∀ (w : Exchange.Trace), Bridge.Residual H e D R w → G (Bridge.plus R w)) →
    Bridge.Residual H e D R u → Bridge.Residual H e D R v → Exchange.Link (Bridge.Edge H G)
    (Bridge.plus R u) (Bridge.plus R v) :=
  @Bridge.fiber
#print axioms Bridge.fiber

-- Bridge.singleMove
example : ∀ {H e d : Nat} {R D a : Exchange.Trace}, 0 < H → Bridge.Clock H d a → 0 < e →
    Bridge.Capacity H D R → R H + e ≤ D H → ∀ (j : Nat), 0 < j → (∀ (i : Nat), j ≤ a i → R i < D
    i) → Bridge.Residual H e D R (Bridge.one H e a j) :=
  @Bridge.singleMove
#print axioms Bridge.singleMove

-- Bridge.crossing
example : ∀ {H e d : Nat} {D a p q : Exchange.Trace}, 0 < H → Bridge.Clock H d a → 0 < e →
    Bridge.Capacity H D (Bridge.stretch a p) → Bridge.Capacity H D (Bridge.stretch a q) →
    Bridge.stretch a p H + e ≤ D H → ∀ (j : Nat), 0 < j → j < d → q = Exchange.raise p j → ∃ u v,
    Bridge.Residual H e D (Bridge.stretch a p) u ∧ Bridge.Residual H e D (Bridge.stretch a q) v ∧
    Bridge.plus (Bridge.stretch a p) u = Bridge.plus (Bridge.stretch a q) v :=
  @Bridge.crossing
#print axioms Bridge.crossing

-- Bridge.across
example : ∀ {H e k d : Nat} {D a p q : Exchange.Trace} {b : Exchange.Rules}, 0 < H → Bridge.Clock
    H d a → 0 < e → (∀ (p : Exchange.Trace), Exchange.Fits b d p → p d = k → Bridge.Capacity H D
    (Bridge.stretch a p)) → k + e ≤ D H → Exchange.Link (Exchange.Move b d k fun _ ↦ False) p q →
    Exchange.Link (Bridge.Edge H (Bridge.Admissible b d H k e D a)) (Bridge.plus (Bridge.stretch
    a p) (Bridge.parked H e)) (Bridge.plus (Bridge.stretch a q) (Bridge.parked H e)) :=
  @Bridge.across
#print axioms Bridge.across

-- Bridge.connected
example : ∀ {H e k d : Nat} {D a : Exchange.Trace} {b : Exchange.Rules}, 0 < H → Bridge.Clock H d
    a → 0 < e → (∀ (p : Exchange.Trace), Exchange.Fits b d p → p d = k → Bridge.Capacity H D
    (Bridge.stretch a p)) → k + e ≤ D H → ∀ (x y : Exchange.Trace), Bridge.Admissible b d H k e D
    a x → Bridge.Admissible b d H k e D a y → Exchange.Link (Bridge.Edge H (Bridge.Admissible b d
    H k e D a)) x y :=
  @Bridge.connected
#print axioms Bridge.connected

-- Envelope.liftResidual
example : ∀ {H k d e : Nat} {p a D v : Exchange.Trace} {b : Exchange.Rules}, Bridge.Clock H d a →
    Exchange.Fits b d p → ∀ {f : Nat}, k ≤ p d → p d + e = k + f → Bridge.Residual H e D
    (Bridge.stretch a p) v → Bridge.Residual H f D (Bridge.stretch a fun i ↦ min (p i) k) fun t ↦
    v t + (p (a t) - k) :=
  @Envelope.liftResidual
#print axioms Envelope.liftResidual

-- Envelope.reduce
example : ∀ {H k d e : Nat} {p a D : Exchange.Trace} {b : Exchange.Rules} (K : Nat → Prop),
    Bridge.Clock H d a → Exchange.Fits b d p → p d = k → K k → (∀ (q : Exchange.Trace),
    Exchange.Fits b d q → K (q d) → k ≤ q d) → ∀ (z : Exchange.Trace), Envelope.All b d H (k + e)
    D a K z ↔ Bridge.Admissible b d H k e D a z :=
  @Envelope.reduce
#print axioms Envelope.reduce

-- Envelope.attains
example : ∀ {H e : Nat} {D R : Exchange.Trace}, 0 < H → D 0 = 0 → Bridge.Capacity H D R → R H + e
    ≤ D H → (∃ u, Bridge.Residual H e D R u ∧ Envelope.few H e R = Bridge.plus R u) ∧ ∃ u,
    Bridge.Residual H e D R u ∧ Envelope.many D R e = Bridge.plus R u :=
  @Envelope.attains
#print axioms Envelope.attains

-- Envelope.bounded
example : ∀ {H e : Nat} {D R v : Exchange.Trace}, Bridge.Residual H e D R v → ∀ (i : Nat),
    Envelope.few H e R i ≤ Bridge.plus R v i ∧ Bridge.plus R v i ≤ Envelope.many D R e i :=
  @Envelope.bounded
#print axioms Envelope.bounded

-- Envelope.endpoints
example : ∀ {H k d e : Nat} {p q a D : Exchange.Trace} {b : Exchange.Rules}, 0 < H → D 0 = 0 →
    Bridge.Clock H d a → (∀ (r : Exchange.Trace), Exchange.Fits b d r → r d = k → Bridge.Capacity
    H D (Bridge.stretch a r)) → k + e ≤ D H → Exchange.Fits b d p → Exchange.Fits b d q → p d = k
    → q d = k → (∀ (r : Exchange.Trace), Exchange.Fits b d r → r d = k → Exchange.under p r ∧
    Exchange.under r q) → Bridge.Admissible b d H k e D a (Envelope.few H e (Bridge.stretch a p))
    ∧ Bridge.Admissible b d H k e D a (Envelope.many D (Bridge.stretch a q) e) ∧ ∀ (z :
    Exchange.Trace), Bridge.Admissible b d H k e D a z → ∀ (i : Nat), Envelope.few H e
    (Bridge.stretch a p) i ≤ z i ∧ z i ≤ Envelope.many D (Bridge.stretch a q) e i :=
  @Envelope.endpoints
#print axioms Envelope.endpoints

-- Envelope.interpolation
example : ∀ {H : Nat} {G : Exchange.Trace → Prop} {x y : Exchange.Trace}, Exchange.Link
    (Bridge.Edge H G) x y → ∀ (cost : Exchange.Trace → Nat), (∀ (u v : Exchange.Trace),
    Bridge.Edge H G u v → cost u ≤ cost v + 1 ∧ cost v ≤ cost u + 1) → ∀ (t : Nat), cost x < t →
    t ≤ cost y → ∃ z, G z ∧ cost z = t :=
  @Envelope.interpolation
#print axioms Envelope.interpolation

-- Envelope.daily
example : ∀ (n j : Nat) (z : Exchange.Trace) (h : Nat), Envelope.area n (Exchange.raise z j) h ≤
    Envelope.area n z h ∧ Envelope.area n z h ≤ Envelope.area n (Exchange.raise z j) h + if j < h
    then 1 else 0 :=
  @Envelope.daily
#print axioms Envelope.daily

-- Envelope.noHoles
example : ∀ {H k d e : Nat} {p a D : Exchange.Trace} {b : Exchange.Rules} (K : Nat → Prop), 0 < H
    → Bridge.Clock H d a → 0 < e → (∀ (r : Exchange.Trace), Exchange.Fits b d r → r d = k →
    Bridge.Capacity H D (Bridge.stretch a r)) → k + e ≤ D H → Exchange.Fits b d p → p d = k → K k
    → (∀ (q : Exchange.Trace), Exchange.Fits b d q → K (q d) → k ≤ q d) → ∀ (x y :
    Exchange.Trace), Envelope.All b d H (k + e) D a K x → Envelope.All b d H (k + e) D a K y → ∀
    (n t : Nat), Envelope.area n x H ≤ t → t ≤ Envelope.area n y H → ∃ z, Envelope.All b d H (k +
    e) D a K z ∧ Envelope.area n z H = t :=
  @Envelope.noHoles
#print axioms Envelope.noHoles

-- Components.cost
example : ∀ (w p : Exchange.Trace) (j n : Nat), Components.dist w p (Exchange.raise p j) n = if j
    < n then w j else 0 :=
  @Components.cost
#print axioms Components.cost

-- Components.obstruction
example : ∀ (w p q : Exchange.Trace) (j d : Nat), j < d → p j ≠ q j → w j ≤ Components.dist w p q
    d :=
  @Components.obstruction
#print axioms Components.obstruction

-- Components.partition
example : ∀ {p q w : Exchange.Trace} {d k t : Nat} {b : Exchange.Rules}, Exchange.Fits b d p →
    Exchange.Fits b d q → p d = k → q d = k → (Exchange.Link (Components.close b d k t w) p q ↔ ∀
    (i : Nat), i < d → w i > t → p i = q i) :=
  @Components.partition
#print axioms Components.partition

-- Certificate.bound
example : ∀ (o : Certificate.Profile), Certificate.Ledger o → ∀ (x : Nat), o x ≤
    Certificate.limit x :=
  @Certificate.bound
#print axioms Certificate.bound

-- Certificate.merge
example : ∀ {a b c d k : Nat}, a ≤ c + k → b ≤ d + k → min a b ≤ min c d + k :=
  @Certificate.merge
#print axioms Certificate.merge

-- Certificate.sharp
example : Certificate.Ledger Certificate.limit :=
  @Certificate.sharp
#print axioms Certificate.sharp

-- Certificate.monotone
example : ∀ (f g : Certificate.Profile), (∀ (i : Nat), f i ≤ g i) → ∀ (l : List (Nat × Nat)),
    Certificate.integral f l ≤ Certificate.integral g l :=
  @Certificate.monotone
#print axioms Certificate.monotone

-- Certificate.totals
example : Certificate.integral (fun r ↦ 50 - r) Certificate.calendar = 10740 ∧
    Certificate.integral Certificate.limit Certificate.calendar = 2361 :=
  @Certificate.totals
#print axioms Certificate.totals

-- Certificate.certificate
example : ∀ (o : Certificate.Profile), Certificate.Ledger o → ∀ (ctrl treated backup : Nat), ctrl
    ≤ Certificate.integral (fun r ↦ 50 - r) Certificate.calendar + Certificate.integral o
    Certificate.calendar → 15423 ≤ treated → 13901 ≤ backup → ctrl ≤ 13101 ∧ ctrl + 2322 ≤
    treated ∧ ctrl + 800 ≤ backup :=
  @Certificate.certificate
#print axioms Certificate.certificate

-- Priority.monotone
example : ∀ {s : Priority.System} {d : Nat} {p : Priority.Row}, Priority.Valid s d p → ∀ (i j :
    Nat), i ≤ j → j ≤ d → p i ≤ p j :=
  @Priority.monotone
#print axioms Priority.monotone

-- Priority.reach
example : ∀ {s : Priority.System} {d n h : Nat} {v : Nat → Priority.Row}, Priority.History s d n
    h v → ∀ (i m w : Nat), i ≤ d → m ≤ n → v 0 i < w → w ≤ v m i → ∃ t, t < m ∧ v t i + 1 = w ∧ v
    (t + 1) i = w :=
  @Priority.reach
#print axioms Priority.reach

-- Priority.noRepeat
example : ∀ {s : Priority.System} {d n h : Nat} {v : Nat → Priority.Row}, Priority.History s d n
    h v → ∀ (i t u : Nat), i < d → t < u → u < n → v u i < v (u + 1) i → h < v (u + 1) i → (∀ (j
    : Nat), i ≤ j → j < d → v 0 j < v (t + 1) j) → False :=
  @Priority.noRepeat
#print axioms Priority.noRepeat

-- Priority.internal
example : ∀ {s : Priority.System} {d n h : Nat} {v : Nat → Priority.Row}, Priority.History s d n
    h v → ∀ (i : Nat), i + 1 < d → v 0 i < v n i → h ≤ v n i → v n (i + 1) - 1 ≤ s.gate (i + 1)
    (v n i - 1) :=
  @Priority.internal
#print axioms Priority.internal

-- Priority.validShift
example : ∀ {s : Priority.System} {d n h : Nat} {v : Nat → Priority.Row}, Priority.History s d n
    h v → ∀ (b : Nat), 0 < b → b < d → v 0 d = v n d → h ≤ v n b → v n (b - 1) < v n b → (∀ (i :
    Nat), b ≤ i → i < d → v 0 i < v n i) → Priority.Valid s d (Priority.shift d b (v n)) ∧
    Priority.shift d b (v n) d = v n d :=
  @Priority.validShift
#print axioms Priority.validShift

-- FirstSmaller.earliest
example : ∀ (P : Nat → Prop) (lo hi : Nat), lo ≤ hi → P hi → ∃ j, lo ≤ j ∧ j ≤ hi ∧ P j ∧ ∀ (i :
    Nat), lo ≤ i → i < j → ¬P i :=
  @FirstSmaller.earliest
#print axioms FirstSmaller.earliest

-- FirstSmaller.change
example : ∀ {a : FirstSmaller.Schedule}, FirstSmaller.Run a → ∀ (t i : Nat), t < a.count → a.x (t
    + 1) i = a.x t i ∨ a.dest t ≤ i ∧ i < a.src t ∧ a.x t i + 1 = a.rank t ∧ a.x (t + 1) i =
    a.rank t :=
  @FirstSmaller.change
#print axioms FirstSmaller.change

-- FirstSmaller.nondecreasing
example : ∀ {a : FirstSmaller.Schedule}, FirstSmaller.Run a → ∀ (t u i : Nat), t ≤ u → u ≤
    a.count → a.x t i ≤ a.x u i :=
  @FirstSmaller.nondecreasing
#print axioms FirstSmaller.nondecreasing

-- FirstSmaller.higherLong
example : ∀ {a : FirstSmaller.Schedule}, FirstSmaller.Run a → ∀ (i j : Nat), i < j → j < a.count
    → a.rank j < a.rank i → FirstSmaller.Guard a j → FirstSmaller.Long a i :=
  @FirstSmaller.higherLong
#print axioms FirstSmaller.higherLong

-- FirstSmaller.raised
example : ∀ {a : FirstSmaller.Schedule}, FirstSmaller.Run a → ∀ (i : Nat), i < a.count →
    FirstSmaller.Long a i → ∀ (p : Nat), a.dest i ≤ p → p < a.d → a.x 0 p < a.x (i + 1) p :=
  @FirstSmaller.raised
#print axioms FirstSmaller.raised

-- FirstSmaller.blocked
example : ∀ {a : FirstSmaller.Schedule}, FirstSmaller.Run a → ∀ (t j : Nat), t ≤ j → j < a.count
    → a.rank j < a.rank t → (∀ (i : Nat), t ≤ i → i < j → ¬a.rank i < a.rank t) →
    FirstSmaller.Guard a j ∧ ∃ p, a.src j ≤ p ∧ p < a.d ∧ a.x t p = a.x 0 p :=
  @FirstSmaller.blocked
#print axioms FirstSmaller.blocked

-- FirstSmaller.pinpoint
example : ∀ {a : FirstSmaller.Schedule}, FirstSmaller.Run a → ∀ (t j : Nat), t ≤ j → j < a.count
    → a.rank j < a.rank t → (∀ (i : Nat), t ≤ i → i < j → ¬a.rank i < a.rank t) → ∀ (p : Nat),
    a.src j ≤ p → p < a.d → a.x t p = a.x 0 p → a.rank t = a.x 0 p + 1 :=
  @FirstSmaller.pinpoint
#print axioms FirstSmaller.pinpoint

-- FirstSmaller.passing
example : ∀ {a : FirstSmaller.Schedule}, FirstSmaller.Run a → ∀ (t n : Nat), t < n → n < a.count
    → a.rank n < a.rank t → ∃ p, p < a.d ∧ a.x t p = a.x 0 p ∧ a.rank t = a.x 0 p + 1 :=
  @FirstSmaller.passing
#print axioms FirstSmaller.passing

-- FirstSmaller.history
example : ∀ {a : FirstSmaller.Schedule}, FirstSmaller.Run a → ∀ (n : Nat), n < a.count →
    FirstSmaller.Guard a n → Priority.History a.law a.d n (a.rank n) a.x :=
  @FirstSmaller.history
#print axioms FirstSmaller.history

-- FirstSmaller.allShifts
example : ∀ {a : FirstSmaller.Schedule}, FirstSmaller.Run a → ∀ (n : Nat), n < a.count →
    FirstSmaller.Guard a n → Priority.Valid a.law a.d (Priority.shift a.d (a.src n) (a.x n)) ∧
    Priority.shift a.d (a.src n) (a.x n) a.d = a.x n a.d :=
  @FirstSmaller.allShifts
#print axioms FirstSmaller.allShifts

-- Singleton.step
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ (t i : Nat), t < a.count → a.x (t + 1) i = a.x t i ∨ a.dest t ≤
    i ∧ i < a.src t ∧ a.x t i + 1 = a.rank t ∧ a.x (t + 1) i = a.rank t :=
  @Singleton.step
#print axioms Singleton.step

-- Singleton.grows
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ (t n i : Nat), t ≤ n → n ≤ a.count → a.x t i ≤ a.x n i :=
  @Singleton.grows
#print axioms Singleton.grows

-- Singleton.terminal
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ (n : Nat), n ≤ a.count → a.x n a.d = a.x 0 a.d :=
  @Singleton.terminal
#print axioms Singleton.terminal

-- Singleton.cross
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ (n i l : Nat), n ≤ a.count → a.x 0 i < l → l ≤ a.x n i → ∃ t, t
    < n ∧ a.dest t ≤ i ∧ i < a.src t ∧ a.rank t = l :=
  @Singleton.cross
#print axioms Singleton.cross

-- Singleton.noSkip
example : ∀ {a : FirstSmaller.Schedule} {tests : Singleton.Demand} {v : Priority.Row},
    Singleton.Good a tests v → ∀ (u b l i : Nat), b ≤ a.d → tests u b l → u < i → i ≤ b → v (i -
    1) < l → v i ≤ l :=
  @Singleton.noSkip
#print axioms Singleton.noSkip

-- Singleton.paste
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ {x y : Priority.Row}, Singleton.Good a tests x → Singleton.Good
    a tests y → ∀ (p : Nat), 0 < p → p ≤ a.d → 0 < c p → x (p - 1) + 1 = y p → Singleton.Good a
    tests fun i ↦ if i < p then x i else y i :=
  @Singleton.paste
#print axioms Singleton.paste

-- Singleton.noInterior
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ (t p : Nat), t < a.count → a.dest t < p → p < a.src t → c p = 0
    :=
  @Singleton.noInterior
#print axioms Singleton.noInterior

-- Singleton.occupied
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ (t : Nat), t < a.count → 0 < c (a.dest t) ∧ 0 < c (a.src t) :=
  @Singleton.occupied
#print axioms Singleton.occupied

-- Singleton.pivotUnique
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ {l i j : Nat}, Singleton.Pivot a tests l i → Singleton.Pivot a
    tests l j → i = j :=
  @Singleton.pivotUnique
#print axioms Singleton.pivotUnique

-- Singleton.noHigherUnit
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ (n t : Nat), n < a.count → FirstSmaller.Guard a n → t < n →
    a.src t = a.dest t + 1 → a.rank t ≤ a.rank n :=
  @Singleton.noHigherUnit
#print axioms Singleton.noHigherUnit

-- Singleton.pivotBound
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → Singleton.Augmented a → ∀ (n l j : Nat), n < a.count →
    FirstSmaller.Guard a n → Singleton.Pivot a tests l j → l ≤ a.x n j → l ≤ a.rank n ∧ a.x n j ≤
    a.rank n :=
  @Singleton.pivotBound
#print axioms Singleton.pivotBound

-- Singleton.sandwich
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → Singleton.Augmented a → ∀ (n : Nat), n < a.count →
    FirstSmaller.Guard a n → ∀ (i : Nat), i ≤ a.d → a.x 0 i ≤ Priority.shift a.d (a.src n) (a.x
    n) i ∧ Priority.shift a.d (a.src n) (a.x n) i ≤ a.x n i :=
  @Singleton.sandwich
#print axioms Singleton.sandwich

-- Singleton.baseShift
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → Singleton.Augmented a → ∀ (n : Nat), n < a.count →
    FirstSmaller.Guard a n → Priority.Valid a.law a.d (Priority.shift a.d (a.src n) (a.x n)) :=
  @Singleton.baseShift
#print axioms Singleton.baseShift

-- Singleton.slackNeeded
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → Singleton.Actual a tests → Singleton.Augmented a :=
  @Singleton.slackNeeded
#print axioms Singleton.slackNeeded

-- Singleton.localNeeded
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → Singleton.Actual a tests → Singleton.Local a tests :=
  @Singleton.localNeeded
#print axioms Singleton.localNeeded

-- Singleton.skipForces
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → Singleton.Augmented a → ∀ (n u v l i : Nat), n < a.count →
    FirstSmaller.Guard a n → tests u v l → u ≤ i → i + 1 ≤ v → Priority.shift a.d (a.src n) (a.x
    n) i < l → l < Priority.shift a.d (a.src n) (a.x n) (i + 1) → l = a.rank n ∧ Singleton.Pivot
    a tests l i ∧ a.src n ≤ i ∧ l + 2 ≤ a.x n (i + 1) :=
  @Singleton.skipForces
#print axioms Singleton.skipForces

-- Singleton.localEnough
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → Singleton.Augmented a → Singleton.Local a tests → Singleton.Actual
    a tests :=
  @Singleton.localEnough
#print axioms Singleton.localEnough

-- Singleton.localIff
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → (Singleton.Actual a tests ↔ Singleton.Augmented a ∧
    Singleton.Local a tests) :=
  @Singleton.localIff
#print axioms Singleton.localIff

-- LastArrow.latest
example : ∀ (P : Nat → Prop) (n : Nat), (∃ i, i < n ∧ P i) → ∃ j, j < n ∧ P j ∧ ∀ (i : Nat), i <
    n → P i → i ≤ j :=
  @LastArrow.latest
#print axioms LastArrow.latest

-- LastArrow.lastExists
example : ∀ {a : FirstSmaller.Schedule} (l j n : Nat), LastArrow.Candidate a l j n → ∃ e,
    LastArrow.FinalGuard a l j e ∧ n ≤ e :=
  @LastArrow.lastExists
#print axioms LastArrow.lastExists

-- LastArrow.triggerAt
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ (l j n : Nat), Singleton.Pivot a tests l j → n ≤ a.count → l + 2
    ≤ a.x n (j + 1) → ∃ f, LastArrow.Trigger a l j f ∧ f < n :=
  @LastArrow.triggerAt
#print axioms LastArrow.triggerAt

-- LastArrow.unique
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ {l e f q t : Nat}, LastArrow.Arrow a tests l e f →
    LastArrow.Arrow a tests l q t → e = q ∧ f = t :=
  @LastArrow.unique
#print axioms LastArrow.unique

-- LastArrow.rankBounds
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → ∀ {l e f : Nat}, LastArrow.Arrow a tests l e f → 0 < l ∧ l + 2 ≤
    a.x 0 a.d ∧ a.rank e = l ∧ a.rank f = l + 2 :=
  @LastArrow.rankBounds
#print axioms LastArrow.rankBounds

-- LastArrow.localToOrder
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → Singleton.Local a tests → LastArrow.Ordered a tests :=
  @LastArrow.localToOrder
#print axioms LastArrow.localToOrder

-- LastArrow.orderToLocal
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → LastArrow.Ordered a tests → Singleton.Local a tests :=
  @LastArrow.orderToLocal
#print axioms LastArrow.orderToLocal

-- LastArrow.exactOrders
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {tests : Singleton.Demand},
    Singleton.Walk a c tests → (Singleton.Actual a tests ↔ Singleton.Augmented a ∧
    LastArrow.Ordered a tests) :=
  @LastArrow.exactOrders
#print axioms LastArrow.exactOrders

-- Hits.unpack
example : ∀ {t : Hits.Test} {d : Nat} {x : Priority.Row} {s : Priority.System}, Priority.Valid
    (Hits.insert s t) d x → t.hi ≤ d → Priority.Valid s d x ∧ Singleton.Hit x t.lo t.hi t.level
    :=
  @Hits.unpack
#print axioms Hits.unpack

-- Hits.pack
example : ∀ {t : Hits.Test} {d : Nat} {x : Priority.Row} {s : Priority.System}, Priority.Valid s
    d x → t.hi ≤ d → Singleton.Hit x t.lo t.hi t.level → Priority.Valid (Hits.insert s t) d x :=
  @Hits.pack
#print axioms Hits.pack

-- Hits.faithful
example : ∀ {d : Nat} {x : Priority.Row} {s : Priority.System} {ts : List Hits.Test}, (∀ (t :
    Hits.Test), t ∈ ts → t.hi ≤ d) → (Priority.Valid (Hits.compile s ts) d x ↔ Priority.Valid s d
    x ∧ ∀ (t : Hits.Test), t ∈ ts → Singleton.Hit x t.lo t.hi t.level) :=
  @Hits.faithful
#print axioms Hits.faithful

-- Hits.anyRow
example : ∀ {x : Priority.Row} {ts : List Hits.Test} (a : FirstSmaller.Schedule), (∀ (t :
    Hits.Test), t ∈ ts → t.hi ≤ a.d) → (Priority.Valid (Hits.compile a.law ts) a.d x ↔
    Singleton.Good a (Hits.demands ts) x) :=
  @Hits.anyRow
#print axioms Hits.anyRow

-- Hits.shiftedOrders
example : ∀ {ts : List Hits.Test} {a : FirstSmaller.Schedule} {c : Priority.Row}, Singleton.Walk
    a c (Hits.demands ts) → ((∀ (n : Nat), n < a.count → FirstSmaller.Guard a n → Priority.Valid
    (Hits.compile a.law ts) a.d (Priority.shift a.d (a.src n) (a.x n))) ↔ Singleton.Augmented a ∧
    LastArrow.Ordered a (Hits.demands ts)) :=
  @Hits.shiftedOrders
#print axioms Hits.shiftedOrders

-- Fixed.reverse
example : ∀ {a b : FirstSmaller.Schedule}, Fixed.Same a b → Fixed.Same b a :=
  @Fixed.reverse
#print axioms Fixed.reverse

-- Fixed.decreasing
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {ts : Singleton.Demand},
    Singleton.Walk a c ts → ∀ {i j : Nat}, i < j → j < a.count → a.rank i = a.rank j → a.src j <
    a.src i :=
  @Fixed.decreasing
#print axioms Fixed.decreasing

-- Fixed.transport
example : ∀ {a b : FirstSmaller.Schedule} {c g : Priority.Row} {ts : Singleton.Demand},
    Singleton.Walk a c ts → Singleton.Walk b g ts → Fixed.Same a b → ∀ {l e f i j : Nat},
    LastArrow.Arrow a ts l e f → i < b.count → j < b.count → Fixed.label a e = Fixed.label b i →
    Fixed.label a f = Fixed.label b j → LastArrow.Arrow b ts l i j :=
  @Fixed.transport
#print axioms Fixed.transport

-- Fixed.sameEdges
example : ∀ {a b : FirstSmaller.Schedule} {c g : Priority.Row} {ts : Singleton.Demand},
    Singleton.Walk a c ts → Singleton.Walk b g ts → Fixed.Same a b → ∀ {u z : Fixed.Label},
    Fixed.Edge a ts u z → Fixed.Edge b ts u z :=
  @Fixed.sameEdges
#print axioms Fixed.sameEdges

-- Fixed.fixedGraph
example : ∀ {a b : FirstSmaller.Schedule} {c g : Priority.Row} {ts : Singleton.Demand},
    Singleton.Walk a c ts → Singleton.Walk b g ts → Fixed.Same a b → (Singleton.Actual b ts ↔
    Singleton.Augmented b ∧ Fixed.Respects a ts b) :=
  @Fixed.fixedGraph
#print axioms Fixed.fixedGraph

-- Fixed.compiledGraph
example : ∀ {a b : FirstSmaller.Schedule} {c g : Priority.Row} {tests : List Hits.Test},
    Singleton.Walk a c (Hits.demands tests) → Singleton.Walk b g (Hits.demands tests) →
    Fixed.Same a b → ((∀ (n : Nat), n < b.count → FirstSmaller.Guard b n → Priority.Valid
    (Hits.compile b.law tests) b.d (Priority.shift b.d (b.src n) (b.x n))) ↔ Singleton.Augmented
    b ∧ Fixed.Respects a (Hits.demands tests) b) :=
  @Fixed.compiledGraph
#print axioms Fixed.compiledGraph

-- Fixed.bound
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {ts : Singleton.Demand} (w :
    Singleton.Walk a c ts) (x y : Fixed.Links a ts), Fixed.index w x = Fixed.index w y → x = y :=
  @Fixed.bound
#print axioms Fixed.bound

-- Orders.cleanIff
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event}, Orders.Frame b → b.ordinary
    s → Orders.Ready b s e → Orders.Guard b e → (Orders.Clear b s e ↔ Priority.Valid b.law b.d
    (Priority.shift b.d e.src s.x)) :=
  @Orders.cleanIff
#print axioms Orders.cleanIff

-- Orders.commute
example : ∀ (s : Orders.State) (e f : Orders.Event), Orders.takeStep (Orders.takeStep s e) f =
    Orders.takeStep (Orders.takeStep s f) e :=
  @Orders.commute
#print axioms Orders.commute

-- Orders.readyAfter
example : ∀ {b : Orders.Board} {s : Orders.State} {e f : Orders.Event}, Orders.Ready b s f → f ≠
    e → Orders.Ready b (Orders.takeStep s e) f :=
  @Orders.readyAfter
#print axioms Orders.readyAfter

-- Orders.readyBefore
example : ∀ {b : Orders.Board} {s : Orders.State} {e f : Orders.Event}, Orders.Frame b →
    Orders.Ready b (Orders.takeStep s e) f → f.rank < e.rank → Orders.Ready b s f :=
  @Orders.readyBefore
#print axioms Orders.readyBefore

-- Orders.separated
example : ∀ {b : Orders.Board} {s : Orders.State} {e f : Orders.Event}, Orders.Frame b →
    b.ordinary s → Orders.Ready b s e → Orders.Ready b s f → e.rank < f.rank → e.src ≤ f.dest :=
  @Orders.separated
#print axioms Orders.separated

-- Orders.higherStillEnabled
example : ∀ {b : Orders.Board} {s : Orders.State} {e f : Orders.Event}, Orders.Frame b →
    b.ordinary s → Orders.Ready b s e → Orders.Enabled b s f → e.rank < f.rank → Orders.Enabled b
    (Orders.takeStep s e) f :=
  @Orders.higherStillEnabled
#print axioms Orders.higherStillEnabled

-- Orders.persists
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event} (p : Nat), Orders.Bad b s p
    → (Orders.takeStep s e).x p = s.x p → Orders.Bad b (Orders.takeStep s e) p :=
  @Orders.persists
#print axioms Orders.persists

-- Orders.obstruction
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event}, ¬Orders.Clear b s e →
    Orders.Guard b e ∧ ∃ p, e.src ≤ p ∧ p < b.d ∧ Orders.Bad b s p :=
  @Orders.obstruction
#print axioms Orders.obstruction

-- Orders.blockedLower
example : ∀ {b : Orders.Board} {s : Orders.State} {e f : Orders.Event}, Orders.Frame b →
    b.ordinary s → Orders.Ready b s e → Orders.Guard b e → Orders.Enabled b s f → ∀ (p : Nat),
    e.src ≤ p → p < b.d → Orders.Bad b s p → s.x p < f.rank :=
  @Orders.blockedLower
#print axioms Orders.blockedLower

-- Orders.belowFixed
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event}, Orders.Frame b → b.ordinary
    s → Orders.Ready b s e → ∀ (p : Nat), s.x p + 1 < e.rank → (Orders.takeStep s e).x p = s.x p
    :=
  @Orders.belowFixed
#print axioms Orders.belowFixed

-- Orders.existsMin
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event}, Orders.Enabled b s e → ∃ f,
    Orders.Minimum b s f :=
  @Orders.existsMin
#print axioms Orders.existsMin

-- Orders.tailCut
example : ∀ {b : Orders.Board} {s : Orders.State} (u z : List Orders.Event), Orders.Success b s
    (u ++ z) → Orders.Steps b s u ∧ Orders.Success b (Orders.follow s u) z :=
  @Orders.tailCut
#print axioms Orders.tailCut

-- Orders.appear
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event} (w : List Orders.Event),
    Orders.Success b s w → s.pending e → e ∈ w :=
  @Orders.appear
#print axioms Orders.appear

-- Orders.firstLow
example : ∀ {e : Orders.Event} (w : List Orders.Event), e ∈ w → ∃ u f v, w = u ++ f :: v ∧
    Orders.Higher e u ∧ f.rank ≤ e.rank :=
  @Orders.firstLow
#print axioms Orders.firstLow

-- Orders.liftLow
example : ∀ {b : Orders.Board} {s : Orders.State} {e f : Orders.Event}, Orders.Frame b → ∀ (u :
    List Orders.Event), Orders.Higher e u → f.rank ≤ e.rank → Orders.Ready b (Orders.follow s u)
    f → Orders.Ready b s f :=
  @Orders.liftLow
#print axioms Orders.liftLow

-- Orders.persistPrefix
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event}, Orders.Frame b → ∀ (u :
    List Orders.Event), b.ordinary s → Orders.Steps b s u → Orders.Higher e u → ∀ (p : Nat), s.x
    p < e.rank → Orders.Bad b s p → Orders.Bad b (Orders.follow s u) p :=
  @Orders.persistPrefix
#print axioms Orders.persistPrefix

-- Orders.cutMinimum
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event}, Orders.Frame b → b.ordinary
    s → Orders.Minimum b s e → ∀ (w : List Orders.Event), Orders.Success b s w → ∃ u z, w = u ++
    e :: z ∧ Orders.Higher e u :=
  @Orders.cutMinimum
#print axioms Orders.cutMinimum

-- Orders.insertion
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event}, Orders.Frame b → ∀ (u z :
    List Orders.Event), b.ordinary s → Orders.Ready b s e → Orders.Higher e u → Orders.Success b
    s (u ++ e :: z) → Orders.Success b (Orders.takeStep s e) (u ++ z) :=
  @Orders.insertion
#print axioms Orders.insertion

-- Orders.forcedRank
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event}, Orders.Frame b → b.ordinary
    s → Orders.Ready b s e → Orders.Guard b e → ∀ (p : Nat), e.src ≤ p → p < b.d → Orders.Bad b s
    p → ∀ (w : List Orders.Event), Orders.Success b s w → ∃ f, Orders.Ready b s f ∧ f.rank = s.x
    p + 1 :=
  @Orders.forcedRank
#print axioms Orders.forcedRank

-- Orders.afterCount
example : ∀ {b : Orders.Board} {s : Orders.State} {f : Orders.Event}, Orders.Frame b → b.ordinary
    s → Orders.Ready b s f → ∀ (p : Nat), p < b.d → s.x p < f.rank → p < f.src :=
  @Orders.afterCount
#print axioms Orders.afterCount

-- Orders.atRightmostBad
example : ∀ {b : Orders.Board} {s : Orders.State} {e g : Orders.Event}, Orders.Frame b →
    b.ordinary s → Orders.Ready b s e → Orders.Guard b e → ∀ (p : Nat), e.src ≤ p → p < b.d →
    Orders.Bad b s p → (∀ (i : Nat), p < i → i < b.d → ¬Orders.Bad b s i) → ∀ (w : List
    Orders.Event), Orders.Success b s w → Orders.Minimum b s g → g.rank = s.x p + 1 :=
  @Orders.atRightmostBad
#print axioms Orders.atRightmostBad

-- Orders.noNewAt
example : ∀ {b : Orders.Board} {s : Orders.State} {f : Orders.Event}, Orders.Frame b → b.ordinary
    s → Orders.Ready b s f → ∀ (p : Nat), p < b.d → ¬Orders.Bad b s p → Orders.Bad b
    (Orders.takeStep s f) p → p + 1 = f.dest ∧ (Orders.takeStep s f).x p = s.x p ∧ b.law.gate (p
    + 1) (s.x p - 1) < f.rank - 1 :=
  @Orders.noNewAt
#print axioms Orders.noNewAt

-- Orders.lowerReady
example : ∀ {b : Orders.Board} {s : Orders.State} {e f g : Orders.Event}, Orders.Frame b →
    b.ordinary s → Orders.Enabled b s e → Orders.Ready b s f → e.rank < f.rank → g.rank ≤ e.rank
    → Orders.Enabled b (Orders.takeStep s f) g → Orders.Enabled b s g :=
  @Orders.lowerReady
#print axioms Orders.lowerReady

-- Orders.lastDeparture
example : ∀ {b : Orders.Board} {s : Orders.State} {e f g : Orders.Event}, Orders.Frame b →
    Orders.Room b → b.ordinary s → Orders.Minimum b s e → Orders.Enabled b s f → e.rank < f.rank
    → Orders.Minimum b (Orders.takeStep s f) g → ∀ (z : List Orders.Event), Orders.Success b
    (Orders.takeStep s f) z → g.rank < f.rank ∧ Orders.Enabled b s g :=
  @Orders.lastDeparture
#print axioms Orders.lastDeparture

-- Orders.liftInsert
example : ∀ {b : Orders.Board} {s : Orders.State} {e : Orders.Event} {x y : Orders.Word} {n :
    Nat}, Orders.Enabled b s e → Orders.Route b (Orders.takeStep s e) Orders.Insert x y n →
    Orders.Route b s Orders.Insert (e :: x) (e :: y) n :=
  @Orders.liftInsert
#print axioms Orders.liftInsert

-- Orders.greedySuccess
example : ∀ {b : Orders.Board} {s : Orders.State} {x : Orders.Word}, Orders.Greedy b s x →
    Orders.Success b s x :=
  @Orders.greedySuccess
#print axioms Orders.greedySuccess

-- Orders.uniqueGreedy
example : ∀ {b : Orders.Board} {s : Orders.State} {x y : Orders.Word}, Orders.Frame b →
    b.ordinary s → Orders.Greedy b s x → Orders.Greedy b s y → x = y :=
  @Orders.uniqueGreedy
#print axioms Orders.uniqueGreedy

-- Orders.toGreedy
example : ∀ {b : Orders.Board} {s : Orders.State} {x : Orders.Word}, Orders.Frame b → b.ordinary
    s → Orders.Success b s x → ∃ w m, Orders.Greedy b s w ∧ Orders.Route b s Orders.Insert x w m
    ∧ m ≤ List.length x ∧ w.length = List.length x :=
  @Orders.toGreedy
#print axioms Orders.toGreedy

-- Orders.insertionBound
example : ∀ {b : Orders.Board} {s : Orders.State} {x y : Orders.Word}, Orders.Frame b →
    b.ordinary s → Orders.Success b s x → Orders.Success b s y → ∃ m, Orders.Route b s
    Orders.Insert x y m ∧ m ≤ 2 * List.length x :=
  @Orders.insertionBound
#print axioms Orders.insertionBound

-- Orders.countBound
example : ∀ (r : Nat) (w : Orders.Word), Orders.lowerCount r w ≤ List.length w :=
  @Orders.countBound
#print axioms Orders.countBound

-- Orders.invBound
example : ∀ (w : Orders.Word), 2 * Orders.inversions w + List.length w ≤ List.length w *
    List.length w :=
  @Orders.invBound
#print axioms Orders.invBound

-- Orders.reduces
example : ∀ {x y : Orders.Word}, Orders.SwapDown x y → List.length x = List.length y ∧
    Orders.inversions y + 1 = Orders.inversions x ∧ ∀ (r : Nat), Orders.lowerCount r y =
    Orders.lowerCount r x :=
  @Orders.reduces
#print axioms Orders.reduces

-- Orders.descent
example : ∀ {b : Orders.Board} {s : Orders.State} {x : Orders.Word}, Orders.Frame b → Orders.Room
    b → b.ordinary s → Orders.Success b s x → Orders.Greedy b s x ∨ ∃ z, Orders.SwapDown x z ∧
    Orders.Success b s z :=
  @Orders.descent
#print axioms Orders.descent

-- Orders.swapToGreedy
example : ∀ {b : Orders.Board} {s : Orders.State} {x : Orders.Word}, Orders.Frame b → Orders.Room
    b → b.ordinary s → Orders.Success b s x → ∃ w m, Orders.Greedy b s w ∧ Orders.Route b s
    Orders.SwapDown x w m ∧ m ≤ Orders.inversions x ∧ w.length = List.length x :=
  @Orders.swapToGreedy
#print axioms Orders.swapToGreedy

-- Orders.adjacentBound
example : ∀ {b : Orders.Board} {s : Orders.State} {x y : Orders.Word}, Orders.Frame b →
    Orders.Room b → b.ordinary s → Orders.Success b s x → Orders.Success b s y → ∃ m,
    Orders.Route b s Orders.SwapDown x y m ∧ m ≤ List.length x * (List.length x - 1) :=
  @Orders.adjacentBound
#print axioms Orders.adjacentBound

-- Orders.greedyIff
example : ∀ {b : Orders.Board} {s : Orders.State}, Orders.Frame b → b.ordinary s → ((∃ w,
    Orders.Success b s w) ↔ ∃ w, Orders.Greedy b s w ∧ ∀ (z : List Orders.Event), Orders.Greedy b
    s z → w = z) :=
  @Orders.greedyIff
#print axioms Orders.greedyIff

-- Orders.weakAfter
example : ∀ {b : Orders.Board} {p : Priority.Row} {s : Orders.State} {e f : Orders.Event},
    Orders.Weak b p s f → f ≠ e → Orders.Weak b p (Orders.takeStep s e) f :=
  @Orders.weakAfter
#print axioms Orders.weakAfter

-- Orders.weakMinimum
example : ∀ {b : Orders.Board} {p : Priority.Row} {s : Orders.State} {e : Orders.Event},
    Orders.Weak b p s e → ∃ f, Orders.Best b p s f :=
  @Orders.weakMinimum
#print axioms Orders.weakMinimum

-- Orders.bringWeak
example : ∀ {b : Orders.Board} {p : Priority.Row} {s : Orders.State} {e : Orders.Event} {x :
    Orders.Word}, Orders.Relaxed b p s x → Orders.Weak b p s e → ∃ z, Orders.Relaxed b p
    (Orders.takeStep s e) z ∧ List.length z + 1 = List.length x :=
  @Orders.bringWeak
#print axioms Orders.bringWeak

-- Orders.chooseWeak
example : ∀ {b : Orders.Board} {p : Priority.Row} {s : Orders.State} {x : Orders.Word},
    Orders.Relaxed b p s x → ∃ z, Orders.FastestRank b p s z ∧ List.length z = List.length x :=
  @Orders.chooseWeak
#print axioms Orders.chooseWeak

-- Orders.exactToWeak
example : ∀ {b : Orders.Board} {p : Priority.Row} {s : Orders.State} {x : Orders.Word},
    Orders.Frame b → b.ordinary s → Orders.BornLeast b p → s.x b.d = p b.d → Orders.Success b s x
    → Orders.Relaxed b p s x :=
  @Orders.exactToWeak
#print axioms Orders.exactToWeak

-- Orders.eventEq
example : ∀ (w : Orders.Word) (i : Nat) (hi : i < List.length w), Orders.eventAt w i = w[i] :=
  @Orders.eventEq
#print axioms Orders.eventEq

-- Orders.stateStep
example : ∀ (s : Orders.State) (w : Orders.Word) (i : Nat), i < List.length w → Orders.stateAt s
    w (i + 1) = Orders.takeStep (Orders.stateAt s w i) (Orders.eventAt w i) :=
  @Orders.stateStep
#print axioms Orders.stateStep

-- Orders.prefixTrace
example : ∀ {b : Orders.Board} {s : Orders.State} {w : Orders.Word} {base : Priority.Row},
    Orders.Frame b → b.ordinary s → Orders.FastestRank b base s w → ∀ (i : Nat), i ≤ List.length
    w → b.ordinary (Orders.stateAt s w i) ∧ Orders.FastestRank b base (Orders.stateAt s w i)
    (List.drop i w) :=
  @Orders.prefixTrace
#print axioms Orders.prefixTrace

-- Orders.bestAt
example : ∀ {b : Orders.Board} {s : Orders.State} {w : Orders.Word} {base : Priority.Row},
    Orders.Frame b → b.ordinary s → Orders.FastestRank b base s w → ∀ (i : Nat), i < List.length
    w → Orders.Best b base (Orders.stateAt s w i) (Orders.eventAt w i) :=
  @Orders.bestAt
#print axioms Orders.bestAt

-- Orders.pendingWord
example : ∀ {b : Orders.Board} {s : Orders.State} {w : Orders.Word} {base : Priority.Row},
    Orders.FastestRank b base s w → ∀ (e : Orders.Event), s.pending e ↔ e ∈ w :=
  @Orders.pendingWord
#print axioms Orders.pendingWord

-- Orders.pendingAt
example : ∀ {b : Orders.Board} {s : Orders.State} {w : Orders.Word} {base : Priority.Row},
    Orders.Frame b → b.ordinary s → Orders.FastestRank b base s w → ∀ (i : Nat), i ≤ List.length
    w → ∀ (e : Orders.Event), (Orders.stateAt s w i).pending e ↔ ∃ j, i ≤ j ∧ j < List.length w ∧
    Orders.eventAt w j = e :=
  @Orders.pendingAt
#print axioms Orders.pendingAt

-- Orders.nextIn
example : ∀ {b : Orders.Board} {s : Orders.State} {w : Orders.Word} {base : Priority.Row},
    Orders.Frame b → b.ordinary s → Orders.FastestRank b base s w → ∀ (i j : Nat), i ≤ j → j <
    List.length w → (Orders.stateAt s w i).pending (Orders.eventAt w j) :=
  @Orders.nextIn
#print axioms Orders.nextIn

-- Orders.bundle
example : ∀ {b : Orders.Board} {s : Orders.State} {w : Orders.Word}, Orders.Frame b → b.ordinary
    s → Orders.Comparable b s → Orders.FastestRank b s.x s w → FirstSmaller.Run (Orders.dataOf b
    s w) :=
  @Orders.bundle
#print axioms Orders.bundle

-- Orders.fromRelaxation
example : ∀ {b : Orders.Board} {s : Orders.State} {w : Orders.Word}, Orders.Frame b → b.ordinary
    s → Orders.Comparable b s → Orders.FastestRank b s.x s w → Orders.Success b s w :=
  @Orders.fromRelaxation
#print axioms Orders.fromRelaxation

-- Orders.orderExistence
example : ∀ {b : Orders.Board} {s : Orders.State}, Orders.Frame b → b.ordinary s →
    Orders.Comparable b s → Orders.BornLeast b s.x → ((∃ w, Orders.Relaxed b s.x s w) ↔ ∃ w,
    Orders.Success b s w) :=
  @Orders.orderExistence
#print axioms Orders.orderExistence

-- Flat.rowsOK
example : ∀ (z : Flat.Node), z ∈ Flat.tab → Flat.verifiedNode z :=
  @Flat.rowsOK
#print axioms Flat.rowsOK

-- Flat.agree
example : ∀ {s : Orders.State} {z : Flat.Node} {e : Orders.Event}, Flat.matchesNode s z →
    (Orders.Ready Flat.bd s e ↔ Flat.allowed z e) :=
  @Flat.agree
#print axioms Flat.agree

-- Flat.prior
example : ∀ (e f : Orders.Event), Flat.bd.before e f → e.rank ≤ f.rank :=
  @Flat.prior
#print axioms Flat.prior

-- Flat.instanceOK
example : Orders.Frame Flat.bd :=
  @Flat.instanceOK
#print axioms Flat.instanceOK

-- Flat.rootOK
example : Flat.bd.ordinary Flat.start :=
  @Flat.rootOK
#print axioms Flat.rootOK

-- Flat.checkIff
example : ∀ (s : Orders.State) (todo w : Orders.Word), (∀ (f : Orders.Event), s.pending f ↔ f ∈
    todo) → (Flat.check s todo w ↔ Orders.Success Flat.bd s w) :=
  @Flat.checkIff
#print axioms Flat.checkIff

-- Flat.words
example : Orders.Success Flat.bd Flat.start [Flat.A, Flat.B, Flat.C, Flat.D] ∧ Orders.Success
    Flat.bd Flat.start [Flat.A, Flat.C, Flat.D, Flat.B] ∧ ¬Orders.Success Flat.bd Flat.start
    [Flat.A, Flat.C, Flat.B, Flat.D] :=
  @Flat.words
#print axioms Flat.words

-- Flat.flatGate
example : ¬Orders.Room Flat.bd :=
  @Flat.flatGate
#print axioms Flat.flatGate

-- Flat.isolated
example : ∀ {w z : Orders.Word}, Orders.Success Flat.bd Flat.start w → Orders.SwapDown w z → (w =
    Flat.names ↔ z = Flat.names) :=
  @Flat.isolated
#print axioms Flat.isolated

-- Flat.separate
example : ∀ {w z : Orders.Word} {n : Nat}, Orders.Route Flat.bd Flat.start Orders.SwapDown w z n
    → (w = Flat.names ↔ z = Flat.names) :=
  @Flat.separate
#print axioms Flat.separate

-- Flat.disconnected
example : Orders.Frame Flat.bd ∧ Flat.bd.ordinary Flat.start ∧ ¬Orders.Room Flat.bd ∧
    Orders.Success Flat.bd Flat.start Flat.names ∧ Orders.Success Flat.bd Flat.start [Flat.A,
    Flat.C, Flat.D, Flat.B] ∧ ¬∃ n, Orders.Route Flat.bd Flat.start Orders.SwapDown Flat.names
    [Flat.A, Flat.C, Flat.D, Flat.B] n :=
  @Flat.disconnected
#print axioms Flat.disconnected

-- OneEdge.mustLow
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {ts : Singleton.Demand},
    Singleton.Walk a c ts → Singleton.Augmented a → ∀ {l j : Nat}, Singleton.Pivot a ts l j →
    OneEdge.Lowest a l :=
  @OneEdge.mustLow
#print axioms OneEdge.mustLow

-- OneEdge.transfer
example : ∀ {a b : FirstSmaller.Schedule} {g : Priority.Row} {ts : Singleton.Demand},
    Singleton.Walk b g ts → Fixed.Same a b → Singleton.Augmented b → ∀ {l j : Nat},
    Singleton.Pivot a ts l j → OneEdge.Lowest a l :=
  @OneEdge.transfer
#print axioms OneEdge.transfer

-- OneEdge.one
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {ts : Singleton.Demand},
    Singleton.Walk a c ts → ∀ {u v s t : Fixed.Label}, OneEdge.Selected a ts u v →
    OneEdge.Selected a ts s t → u = s ∧ v = t :=
  @OneEdge.one
#print axioms OneEdge.one

-- OneEdge.locate
example : ∀ {a : FirstSmaller.Schedule} {c : Priority.Row} {ts : Singleton.Demand},
    Singleton.Walk a c ts → ∀ {r : Nat} {u v : Fixed.Label}, r < a.count ∧ FirstSmaller.Guard a r
    → OneEdge.Lowest a (a.rank r) → OneEdge.Selected a ts u v → u.fst = a.rank r ∧ v.fst = a.rank
    r + 2 :=
  @OneEdge.locate
#print axioms OneEdge.locate

-- OneEdge.singleGraph
example : ∀ {a b : FirstSmaller.Schedule} {c g : Priority.Row} {ts : Singleton.Demand},
    Singleton.Walk a c ts → Singleton.Walk b g ts → Fixed.Same a b → (Singleton.Actual b ts ↔
    Singleton.Augmented b ∧ OneEdge.Checks a ts b) :=
  @OneEdge.singleGraph
#print axioms OneEdge.singleGraph

-- OneEdge.oneGraph
example : ∀ {a b : FirstSmaller.Schedule} {c g : Priority.Row} {tests : List Hits.Test},
    Singleton.Walk a c (Hits.demands tests) → Singleton.Walk b g (Hits.demands tests) →
    Fixed.Same a b → (∀ (u z s t : Fixed.Label), OneEdge.Selected a (Hits.demands tests) u z →
    OneEdge.Selected a (Hits.demands tests) s t → u = s ∧ z = t) ∧ ((∀ (n : Nat), n < b.count →
    FirstSmaller.Guard b n → Priority.Valid (Hits.compile b.law tests) b.d (Priority.shift b.d
    (b.src n) (b.x n))) ↔ Singleton.Augmented b ∧ OneEdge.Checks a (Hits.demands tests) b) :=
  @OneEdge.oneGraph
#print axioms OneEdge.oneGraph

-- Sharp.checkIff
example : ∀ (late : Bool) (x : Priority.Row), Sharp.check x ↔ Singleton.Good (Sharp.board late)
    Sharp.tests x :=
  @Sharp.checkIff
#print axioms Sharp.checkIff

-- Sharp.audited
example : ∀ (late : Bool), Sharp.table (Sharp.board late) :=
  @Sharp.audited
#print axioms Sharp.audited

-- Sharp.beyond
example : ∀ (late : Bool) (n i : Nat), 6 < i → Sharp.path late n i = 3 :=
  @Sharp.beyond
#print axioms Sharp.beyond

-- Sharp.betweenEnds
example : ∀ (late : Bool) {z : Priority.Row}, Singleton.Good (Sharp.board late) Sharp.tests z →
    Singleton.Between 6 (Sharp.path late 0) (Sharp.path late 4) z :=
  @Sharp.betweenEnds
#print axioms Sharp.betweenEnds

-- Sharp.noMiddle
example : ∀ {x y z : Priority.Row} {d s r : Nat}, Priority.Valid Sharp.law 6 z → d < s → s ≤ 6 →
    s ≤ d + 2 ∧ Sharp.cap (d + 1) = 0 ∨ s = d + 1 → (∀ (i : Nat), d ≤ i → i < s → x i + 1 = r ∧ y
    i = r) → (∀ (i : Nat), i < d ∨ s ≤ i → y i = x i) → Singleton.Between 6 x y z →
    Singleton.EqualOn 6 z x ∨ Singleton.EqualOn 6 z y :=
  @Sharp.noMiddle
#print axioms Sharp.noMiddle

-- Sharp.walk
example : ∀ (late : Bool), Singleton.Walk (Sharp.board late) Sharp.cap Sharp.tests :=
  @Sharp.walk
#print axioms Sharp.walk

-- Sharp.slack
example : ∀ (late : Bool), Singleton.Augmented (Sharp.board late) :=
  @Sharp.slack
#print axioms Sharp.slack

-- Sharp.same
example : Fixed.Same (Sharp.board false) (Sharp.board true) :=
  @Sharp.same
#print axioms Sharp.same

-- Sharp.good
example : Singleton.Actual (Sharp.board false) Sharp.tests :=
  @Sharp.good
#print axioms Sharp.good

-- Sharp.bad
example : ¬Singleton.Actual (Sharp.board true) Sharp.tests :=
  @Sharp.bad
#print axioms Sharp.bad

-- Sharp.sharp
example : Singleton.Walk (Sharp.board false) Sharp.cap Sharp.tests ∧ Singleton.Walk (Sharp.board
    true) Sharp.cap Sharp.tests ∧ Fixed.Same (Sharp.board false) (Sharp.board true) ∧
    Singleton.Augmented (Sharp.board false) ∧ Singleton.Augmented (Sharp.board true) ∧
    Singleton.Actual (Sharp.board false) Sharp.tests ∧ ¬Singleton.Actual (Sharp.board true)
    Sharp.tests ∧ OneEdge.Selected (Sharp.board false) Sharp.tests (1, 1, 3) (3, 4, 6) :=
  @Sharp.sharp
#print axioms Sharp.sharp

-- SharpFamily.reduce
example : ∀ (p : Nat) (b : Bool) {z : Priority.Row}, Singleton.Good (SharpFamily.fam p b)
    Sharp.tests z → Singleton.Good (Sharp.board b) Sharp.tests (SharpFamily.liftRow 0 z) :=
  @SharpFamily.reduce
#print axioms SharpFamily.reduce

-- SharpFamily.expand
example : ∀ (p : Nat) (b : Bool) {z : Priority.Row}, Singleton.Good (Sharp.board b) Sharp.tests z
    → Singleton.Good (SharpFamily.fam p b) Sharp.tests (SharpFamily.liftRow p z) :=
  @SharpFamily.expand
#print axioms SharpFamily.expand

-- SharpFamily.ends
example : ∀ (p : Nat) (b : Bool) {z : Priority.Row}, Singleton.Good (SharpFamily.fam p b)
    Sharp.tests z → Singleton.Between 6 ((SharpFamily.fam p b).x 0) ((SharpFamily.fam p b).x 4) z
    :=
  @SharpFamily.ends
#print axioms SharpFamily.ends

-- SharpFamily.walk
example : ∀ (p : Nat) (b : Bool), Singleton.Walk (SharpFamily.fam p b) (SharpFamily.cap p)
    Sharp.tests :=
  @SharpFamily.walk
#print axioms SharpFamily.walk

-- SharpFamily.compatible
example : ∀ (p : Nat), Fixed.Same (SharpFamily.fam p false) (SharpFamily.fam p true) :=
  @SharpFamily.compatible
#print axioms SharpFamily.compatible

-- SharpFamily.grade
example : ∀ (p : Nat) (b : Bool), SharpFamily.Graded (SharpFamily.fam p b) :=
  @SharpFamily.grade
#print axioms SharpFamily.grade

-- SharpFamily.slack
example : ∀ (p : Nat) (b : Bool), Singleton.Augmented (SharpFamily.fam p b) :=
  @SharpFamily.slack
#print axioms SharpFamily.slack

-- SharpFamily.switch
example : ∀ (p : Nat) (b : Bool) (n : Nat), Priority.shift 6 ((SharpFamily.fam p b).src n)
    ((SharpFamily.fam p b).x n) = SharpFamily.liftRow p (Priority.shift 6 ((Sharp.board b).src n)
    ((Sharp.board b).x n)) :=
  @SharpFamily.switch
#print axioms SharpFamily.switch

-- SharpFamily.success
example : ∀ (p : Nat), Singleton.Actual (SharpFamily.fam p false) Sharp.tests :=
  @SharpFamily.success
#print axioms SharpFamily.success

-- SharpFamily.failure
example : ∀ (p : Nat), ¬Singleton.Actual (SharpFamily.fam p true) Sharp.tests :=
  @SharpFamily.failure
#print axioms SharpFamily.failure

-- SharpFamily.needed
example : ∀ (p : Nat), ∃ u v, OneEdge.Selected (SharpFamily.fam p false) Sharp.tests u v :=
  @SharpFamily.needed
#print axioms SharpFamily.needed

-- SharpFamily.everyK
example : ∀ (k : Nat), 3 ≤ k → ∃ p, (SharpFamily.fam p false).x 0 (SharpFamily.fam p false).d = k
    ∧ Singleton.Walk (SharpFamily.fam p false) (SharpFamily.cap p) Sharp.tests ∧ Singleton.Walk
    (SharpFamily.fam p true) (SharpFamily.cap p) Sharp.tests ∧ (∀ (b : Bool) (z : Priority.Row),
    Singleton.Good (SharpFamily.fam p b) Sharp.tests z → Singleton.Between 6 ((SharpFamily.fam p
    b).x 0) ((SharpFamily.fam p b).x 4) z) ∧ Fixed.Same (SharpFamily.fam p false)
    (SharpFamily.fam p true) ∧ SharpFamily.Graded (SharpFamily.fam p false) ∧ SharpFamily.Graded
    (SharpFamily.fam p true) ∧ Singleton.Augmented (SharpFamily.fam p false) ∧
    Singleton.Augmented (SharpFamily.fam p true) ∧ Singleton.Actual (SharpFamily.fam p false)
    Sharp.tests ∧ ¬Singleton.Actual (SharpFamily.fam p true) Sharp.tests ∧ ∃ u v,
    OneEdge.Selected (SharpFamily.fam p false) Sharp.tests u v :=
  @SharpFamily.everyK
#print axioms SharpFamily.everyK

