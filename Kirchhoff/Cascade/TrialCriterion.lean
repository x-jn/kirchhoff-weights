module

public import Kirchhoff.Cascade.TrialTaylor
public import Kirchhoff.Cascade.TrialActiveLift
public import Kirchhoff.Cascade.TrialThreshold
public import Kirchhoff.Cascade.FarSolve
public import Kirchhoff.Cascade.MarkedProjection
public import Kirchhoff.Cascade.ProfileBounds

@[expose] public section

set_option linter.concreteInstances false

/-!
# Conditions on the marked profiles for the simultaneous active solve

The ideal period at a switch fixes the exterior line. The same period
occurs in the itinerary and in the variational frame. The data below use
identities of these periods, so the direction and gap estimates do not
need to be supplied separately for each finite problem.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open Gluing Filter MarkedFrames

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {N J b : ℕ} {w : ℕ → ℕ} {kind : Wiring.Edge N → K}
    {α κ μ B C M D₀ η : ℝ}
    {I : ∀ k, S k} {hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val}
    {F : Maps S} {A : Derivatives S} {D : Data N w Pair}
    {β E a L U l u m v r : ℝ} {Ω : Label → ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
    {τ time : Stops N w} {p : HalfStay.Route}

/-- The physical limiting period of each retained mode. -/
abbrev Periods (S : K → Type*) := ∀ k, S k → Directions.PairOp

variable {P Q : Periods S}


/-- The two external slots (when present) are tested on their own sides
of the switch. The single internal slot is identified across each join. -/
structure Geometry (I : ∀ k, S k)
    (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    (P Q : Periods S) (p : HalfStay.Route) (w : ℕ → ℕ) : Prop where
  shared : ∀ e f : Wiring.Edge N, f.val = e.val+1 →
    Q (kind e) (I (kind e)) = P (kind f) (I (kind f))
  leftPeriod : ∀ (e : Wiring.Edge N) (j : S (kind e)), j ≠ I (kind e) →
    p.U (modeAt I hc (left w e) j).val (chart (left w e)) = Directions.ofPairOp (P (kind e) j)
  rightPeriod : ∀ (e : Wiring.Edge N) (j : S (kind e)), j ≠ I (kind e) →
    p.U (modeAt I hc (right w e) j).val (chart (right w e)) = Directions.ofPairOp (Q (kind e) j)

/-- A finite family of variational problems independent of the waits,
cutoff, and trial input. -/
structure Profiles (A : Derivatives S) (P Q : Periods S) (μ : ℝ) : Prop where
  kernel : ∀ k, UniformInverse.TrivialKernel (A k)
  left : ∀ k, UniformInverse.Profile.AtMark (A k)
    (Wiring.block (frames P k)) atBot μ
  right : ∀ k, UniformInverse.Profile.AtMark (A k)
    (Wiring.block (frames Q k)) atTop μ
  hyper_left : ∀ k j, Block (P k j)
  hyper_right : ∀ k j, Block (Q k j)


theorem Profiles.bound [Finite K] (h : Profiles A P Q μ) (hμ : 0 < μ) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ k i, ‖A k i‖ ≤ D₀ :=
  UniformInverse.Profile.derivative_bound (W := fun k => UniformInverse.Space (S k))
    (A := A) (S := S) hμ h.left h.right

theorem Geometry.directions (h : Geometry I hc P Q p w) (hp : Profiles A P Q μ) :
    SwitchDirections (N := N) (w := w) p (selected p) :=
  (selected_directions I hc hp.hyper_left hp.hyper_right h.leftPeriod h.rightPeriod).1

theorem Geometry.projection (h : Geometry I hc P Q p w) (hp : Profiles A P Q μ)
    {q : ℝ} (hη : 0 < η) (hl : ∀ k, Margin (P k) q η) (hr : ∀ k, Margin (Q k) q η)
    {T : ℕ → Mode N → Transfer}
    (ht : ∀ s : Node N w, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) →
      ‖boundaryRow b T s i (selected p s i) - normal 1 (selected p s i)‖ ≤ η / 8) :
    Wiring.ProjectionGap I (frames P) (frames Q) (rows (w := w) I hc b T (selected p)) (η/4) := by
  obtain ⟨_, h₁, h₂⟩ :=
    selected_directions (w := w) (p := p) I hc hp.hyper_left hp.hyper_right
      h.leftPeriod h.rightPeriod
  exact projection_gap (w := w) (T := T) (b := b) (v := selected p) I hc hη hp.hyper_left hp.hyper_right hl hr h₁ h₂ ht


/-- Conditions on the truncated reference and the local stopped arcs.
The last condition only compares an individual shot to its ideal return.
It does not use any solution of the finite matching equations. -/
structure Sections [Kirchhoff.Cascade.Growth] (I : ∀ k, S k)
    (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    (F : Maps S) (A : Derivatives S) (P Q : Periods S)
    (p : HalfStay.Route) (α μ κ B C M β E a L U l u m v r : ℝ) (J : ℕ)
    (Ω : Label → ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (D : Data N w Pair) (τ : Stops N w) : Prop where
  alpha : D.α = α
  delta : D.δ = δ κ J
  radius : D.R = R α J
  waits : ∀ j, H J (j / 4) ≤ (w j : ℝ)
  geometry : Geometry I hc P Q p w
  along : Along I hc D F A
  endpoints : Residual.ReferenceDecay D μ B
  tails : TailDecay I hc D μ B
  comparison : ∀ time : Stops N w, Far.Flights β E a κ L U l u m v r J Ω ω σ D τ time →
    ∀ x ∈ D.box, Comparisons I hc D F β E ω σ time C M x

end Kirchhoff.Cascade.Trial.Active
