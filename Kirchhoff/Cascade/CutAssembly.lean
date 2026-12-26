module

public import Kirchhoff.Cascade.CutFamilies

@[expose] public section

/-!
# Explicit data of the four continued connections

The tuple of native cuts stays available after the choice of periodic
frequency factors. The states, times, and coefficients used to choose
the passive lines are evaluated on these very same cuts.
-/

noncomputable section

namespace Kirchhoff.Cascade.CutAssembly

open Set Function Filter Modal Modal.Mark Factors MarkTemplates BoundedContinuousFunction
open scoped Topology

abbrev pair (r : Fin 4) (d : Bool) := inclusion d r
abbrev Rates (r : Fin 4) := Fin (modes r) → ℝ
abbrev Chart (r : Fin 4) := Coords (inclusion false r 0)
abbrev Branches (r : Fin 4) := Cut (inclusion false r 0) (inclusion true r 0)

/-- A continued branch in its true active coordinates. The two endpoints
are prescribed by the supported marks and their sign choices. -/
structure Family (a f g β E : ℝ) (y : Key → Pair) (T : Key → ℝ) (r : Fin 4) where
  b : Branches r
  v : Bool → Fin 2 → ℝ
  signs : ∀ d i, v d i ^ 2 = 1
  W : Set (Rates r)
  isOpen : IsOpen W
  near : W ∈ 𝓝 (active (Profile.nominal a f g r))
  x : Rates r → ℤ →ᵇ Chart r
  continuous : ContinuousOn x W
  μ : ℝ
  C : ℝ
  K : ℝ
  rate : 0 < μ
  nonneg : 0 ≤ C
  positive : 0 < K
  continued : ∀ h ∈ W, b.Continued μ C K (Cut.params β E h) (x h)
    (Cut.markedLeft a r (pair r) y v h) (b.markedRight a r (pair r) y v h)
  marks : ∀ h ∈ W,
    let p := Cut.params β E h
    let l := Cut.markedLeft a r (pair r) y v h
    let u := b.markedRight a r (pair r) y v h
    start (p,l) = Cut.markedState a r (pair r) y v false h ∧
    start (b.target (p,u)) = Cut.markedState a r (pair r) y v true h ∧
    b.time 0 (p,l) = Cut.markedTime a r (pair r) T false h ∧
    b.time 2 (p,u) = Cut.markedTime a r (pair r) T true h

abbrev System (a f g β E : ℝ) (y : Key → Pair) (T : Key → ℝ) :=
  (r : Fin 4) → Family a f g β E y T r

variable {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
    (P : System a f g β E y T)

def U : Set EdgeData :=
  {e | e ∈ range (Profile.template a f g e.1) ∧ active e ∈ (P e.1).W}

def w (e : EdgeData) : State (Fin 3) :=
  liftState (placement e.1) (Cut.initial β E (active e) ((P e.1).x (active e)))

def L (e : EdgeData) : ℕ → ℝ :=
  (P e.1).b.leftTimes (Cut.params β E (active e)) ((P e.1).x (active e))

def R (e : EdgeData) : ℕ → ℝ :=
  (P e.1).b.rightTimes (Cut.params β E (active e)) ((P e.1).x (active e))

theorem template_mem (r : Fin 4) :
    Profile.template a f g r ⁻¹' U P ∈ 𝓝 (fun _ => 1) := by
  have hn := (P r).near
  rw [← placement_active] at hn
  have hc := (continuous_activeFreq (placement r)).comp (Profile.continuous_template a f g r)
  apply mem_of_superset (hc.continuousAt.preimage_mem_nhds hn)
  intro x hx
  refine ⟨⟨x, rfl⟩, ?_⟩
  change active (Profile.template a f g r x) ∈ (P r).W
  rw [← placement_active]
  exact hx

private def phaseState (r : Fin 4) (e : EdgeData) : State (Fin 3) :=
  let h := activeFreq (placement r) e
  liftState (placement r) (Cut.initial β E h ((P r).x h))

private theorem phaseState_eq (e : EdgeData) : phaseState P e.1 e = w P e := by
  simp only [phaseState, w, placement_active]

theorem continuousOn_w : ContinuousOn (w P) (U P) := by
  intro e he
  have hi := Cut.continuousOn_initial (β := β) (E := E) (B := (P e.1).b)
    (P e.1).continuous (fun h hh => ((P e.1).continued h hh).toOrbit)
  have hmm : activeFreq (placement e.1) e ∈ (P e.1).W := by
    rw [placement_active]
    exact he.2
  have hc : ContinuousAt (phaseState P e.1) e :=
    ((continuous_embedding (placement e.1)).comp_continuousOn hi).continuousAt
      ((P e.1).isOpen.mem_nhds hmm) |>.comp (continuous_activeFreq (placement e.1)).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply hc.congr
  have hphase : ∀ᶠ x : EdgeData in 𝓝 e, x.1 = e.1 :=
    ((isOpen_discrete ({e.1} : Set (Fin 4))).preimage continuous_fst).mem_nhds
      (show e.1 ∈ ({e.1} : Set (Fin 4)) from rfl)
  filter_upwards [hphase] with x hx
  exact (congrArg (fun r => phaseState P r x) hx.symm).trans (phaseState_eq P x)

theorem tails {e : EdgeData} (he : e ∈ U P) :
    HasTails a β y T e (w P e) (L P e) (R P e) ∧
      SignLifts.Oriented β e (w P e) (L P e) (R P e) := by
  have heq := Cut.edge_active (pair := pair e.1)
    (placement e.1) (placement_inclusion e.1) he.1
  rw [placement_active] at heq
  obtain ⟨hl, hu, ht, ht'⟩ := (P e.1).marks (active e) he.2
  have hc := ((P e.1).continued (active e) he.2).activeTails
    (P e.1).rate (P e.1).signs hl hu ht ht'
  rw [heq] at hc
  apply ActiveTails.embed (pair := pair e.1) (u := (P e.1).v)
    (placement e.1) (placement_inclusion e.1)
  rw [placement_active]
  exact hc

theorem certify :
    (∀ r : Fin 4, Profile.template a f g r ⁻¹' U P ∈ 𝓝 (fun _ => 1)) ∧
    ContinuousOn (w P) (U P) ∧ ∀ e ∈ U P, HasTails a β y T e (w P e) (L P e) (R P e) ∧
      SignLifts.Oriented β e (w P e) (L P e) (R P e) :=
  ⟨template_mem P, continuousOn_w P, fun _ he => tails P he⟩

include P in
theorem edgeFamilies : EdgeFamilies a f g β y T :=
  ⟨U P, w P, L P, R P, certify P⟩

end Kirchhoff.Cascade.CutAssembly
