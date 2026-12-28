import Orders

/-! The two adjacent exchanges, proved from the bad-column definition.
No successful suffix is inferred from ordinary or relaxed readiness. -/

open Priority
namespace Orders
variable {b : Board} {s : State} {e f g : Event}

/-- All bad columns persist unless the value there rises. In a successful
suffix from a blocked ordinary event the next rank above that count is ready. -/
theorem forcedRank (r : Frame b) (v : b.ordinary s)
    (he : Ready b s e) (gu : Guard b e) (p : Nat) (ep : e.src ≤ p) (pd : p < b.d)
    (bad : Bad b s p) (w : List Event) (ok : Success b s w) :
    ∃ f, Ready b s f ∧ f.rank = s.x p + 1 := by
  induction w generalizing s with
  | nil => exact False.elim (ok e he.1)
  | cons f w ih =>
    rw [Success] at ok
    have above := blockedLower r v he gu ok.1 p ep pd bad
    by_cases hit : f.rank = s.x p + 1
    · exact ⟨f,ok.1.1,hit⟩
    have eq := belowFixed r v ok.1.1 p (by omega)
    have ne : e ≠ f := by
      intro same
      subst e
      exact ok.1.2 gu p ep pd bad
    obtain ⟨j,ready,rank⟩ :=
      ih (r.advance _ _ v ok.1.1) (readyAfter he ne) (persists p bad eq) ok.2
    rw [eq] at rank
    exact ⟨j,readyBefore r ready (by omega),rank⟩

theorem afterCount (r : Frame b) (v : b.ordinary s) (hf : Ready b s f)
    (p : Nat) (pd : p < b.d) (small : s.x p < f.rank) : p < f.src := by
  apply Classical.byContradiction
  intro no
  have := (r.place _ _ v hf).2.2.2
  have := Priority.monotone (r.valid _ v) f.src p (by omega) (by omega)
  omega

theorem atRightmostBad (r : Frame b) (v : b.ordinary s)
    (he : Ready b s e) (gu : Guard b e) (p : Nat) (ep : e.src ≤ p) (pd : p < b.d)
    (bad : Bad b s p) (clean : ∀ i, p < i → i < b.d → ¬Bad b s i)
    (w : List Event) (ok : Success b s w) (mg : Minimum b s g) :
    g.rank = s.x p + 1 := by
  obtain ⟨u,ru,rank⟩ := forcedRank r v he gu p ep pd bad w ok
  have higher := afterCount r v ru p pd (by omega)
  have := mg.2 u ⟨ru,fun _ i si id ↦ clean i (by omega) id⟩
  have := blockedLower r v he gu mg.1 p ep pd bad
  omega

theorem noNewAt (r : Frame b) (v : b.ordinary s) (hf : Ready b s f) (p : Nat)
    (pd : p < b.d) (old : ¬Bad b s p) (bad : Bad b (takeStep s f) p) :
    p+1 = f.dest ∧ (takeStep s f).x p = s.x p ∧
    b.law.gate (p+1) (s.x p-1) < f.rank-1 := by
  have monot : s.x p ≤ (takeStep s f).x p := by simp [takeStep]
  have grow := b.law.mono (p+1) _ _
    (Nat.sub_le_sub_right monot 1)
  unfold Bad follows at old bad
  have enter : f.dest ≤ p+1 ∧ p+1 < f.src := by
    apply Classical.byContradiction
    intro no
    have eq : (takeStep s f).x (p+1) = s.x (p+1) := by simp [takeStep,bump,no]
    rw [eq] at bad
    omega
  have atEnter : (takeStep s f).x (p+1) = f.rank := by
    simpa [takeStep,bump,enter] using r.block s f v hf (p+1) enter.1 enter.2
  have loc := r.place s f v hf
  rw [ite_eq_left (by omega : p+1 < b.d),atEnter] at bad
  have first : p+1 = f.dest := by
    by_cases inside : f.dest ≤ p
    · have interval : f.dest ≤ p ∧ p < f.src := by omega
      have same : (takeStep s f).x p = f.rank := by
        simpa [takeStep,bump,interval] using r.block s f v hf p inside (by omega)
      have := b.law.stays (p+1) ((takeStep s f).x p - 1)
      omega
    omega
  have unchanged : (takeStep s f).x p = s.x p := by
    simp [takeStep,bump,show ¬(f.dest ≤ p ∧ p < f.src) by omega]
  rw [unchanged] at bad
  exact ⟨first,unchanged,by omega⟩

/-- The upper-rank move can clear no earlier obstruction against a
competitor of rank at most the previously enabled minimum. -/
theorem lowerReady (r : Frame b) (v : b.ordinary s) (he : Enabled b s e)
    (hf : Ready b s f) (gt : e.rank < f.rank) (lo : g.rank ≤ e.rank)
    (new : Enabled b (takeStep s f) g) : Enabled b s g := by
  have ordinary := readyBefore r new.1 (by omega)
  refine ⟨ordinary,?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨gu,p,src,pd,bad⟩ := obstruction no
  have := blockedLower r v ordinary gu he p src pd bad
  have eq := belowFixed r v hf p (by omega)
  exact new.2 gu p src pd (persists p bad eq)

/-- At the last departure from the priority order a successful greedy tail
must begin with a lower event already enabled BEFORE the departure. -/
theorem lastDeparture (r : Frame b) (room : Room b) (v : b.ordinary s)
    (minE : Minimum b s e) (first : Enabled b s f) (gt : e.rank < f.rank)
    (minG : Minimum b (takeStep s f) g) (z : List Event)
    (ok : Success b (takeStep s f) z) :
    g.rank < f.rank ∧ Enabled b s g := by
  by_cases lo : g.rank ≤ e.rank
  · exact ⟨by omega,lowerReady r v minE.1 first.1 gt lo minG.1⟩
  have ne : e ≠ f := by intro eq; subst e; omega
  have readyE := readyAfter minE.1.1 ne
  have notClear : ¬Clear b (takeStep s f) e := by
    intro h
    have := minG.2 e ⟨readyE,h⟩
    omega
  obtain ⟨guard,p,ep,pd,bad⟩ := obstruction notClear
  have clean := minE.1.2 guard
  obtain ⟨pos,eq,ineq⟩ := noNewAt r v first.1 p pd (clean p ep pd) bad
  have later : ∀ i, p < i → i < b.d → ¬Bad b (takeStep s f) i := by
    intro i pi lim fail
    have wrong := (noNewAt r v first.1 i lim (clean i (by omega) lim) fail).1
    omega
  have after := r.advance _ _ v first.1
  have next := atRightmostBad r after readyE guard p ep pd bad later z ok minG
  rw [eq] at next
  have loc := r.place _ _ v minE.1.1
  have top := Priority.monotone (r.valid _ v) e.src p ep (by omega)
  have block := r.block _ _ v minE.1.1 e.dest (by omega) (by omega)
  have start := b.law.stays (p+1) (s.x p-1)
  have strict := room s f v first.1 (s.x p-1) (by omega)
  rw [← pos] at strict
  have below : g.rank < f.rank := by omega
  have rg := readyBefore r minG.1.1 below
  have src := afterCount r v rg p pd (by omega)
  exact ⟨below,rg,fun _ i gi id ↦ clean i (by omega) id⟩

end Orders
