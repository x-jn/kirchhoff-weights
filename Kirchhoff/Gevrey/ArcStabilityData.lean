module

public import Kirchhoff.Gevrey.Orbit
public import Kirchhoff.Gevrey.DuhamelOrbit

@[expose] public section

/-!
# Uniform comparison of two steps in physical labels

The truncation lengths and the two wait schedules need not agree. A common
edge and the common source and target sections identify the active slots.
The passive slots of each input are extended by zero beyond its cutoff.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ArcStability

open Cascade Trial Set

variable {B : Box} {K : ℕ} {p : Pattern B K}

/-- The ideal return in a physical slot, at its own nominal time. -/
def returned (o : Orbit p) (s : Node o.N o.w) (i : ↥(activeModes s)) : Gluing.Pair :=
  Gluing.slot (TrialArc.ideal B.β B.E o.x s (Far.idealRates p.freq B.a s)
    (p.nominal o.x s)) i

def ActiveDiff (o o' : Orbit p) (s : Node o.N o.w) (s' : Node o'.N o'.w)
    (D : ℝ) : Prop :=
  ∀ (i : Mode o.N) (i' : Mode o'.N), i.val = i'.val → i.val ∈ activeAt (edge s) →
    ‖o.x s i - o'.x s' i'‖ ≤ D

/-- Both time and state errors are compared with the corresponding ideal
differences. The coefficient difference holds on the entire common interval. -/
structure Result (o o' : Orbit p) (s t : Node o.N o.w) (s' t' : Node o'.N o'.w)
    (C δ D : ℝ) : Prop where
  coefficient : ∀ u ∈ Icc 0 B.D,
    |Modal.coeff B.β (o.arc s u) - Modal.coeff B.β (o'.arc s' u)| ≤ C * D
  duration : |o.time s - o'.time s'| ≤ C * D
  time_error : |o.time s - o'.time s' - (p.nominal o.x s - p.nominal o'.x s')| ≤ δ * D
  output : ∀ (i : ↥(activeModes s)) (i' : ↥(activeModes s')), i.val.val = i'.val.val →
    i.val ≠ markMode t →
    ‖o.x t i.val - o'.x t' i'.val - (returned o s i - returned o' s' i')‖ ≤ δ * D

/-- A uniform conclusion over all cutoffs and schedules at the same scale. -/
def Stable (p : Pattern B K) (L C δ : ℝ) (J : ℕ) : Prop :=
  ∀ (o o' : Orbit p), o.J = J → o'.J = J → o.R = o'.R →
    ∀ (s t : Node o.N o.w) (s' t' : Node o'.N o'.w),
    Step s t → Step s' t' → edge s = edge s' → chart s = chart s' → chart t = chart t' →
    ∀ D : ℝ, 0 ≤ D → ActiveDiff o o' s s' D →
    Duhamel.PassiveDiff o o' s s' D →
    |p.nominal o.x s - p.nominal o'.x s'| ≤ L * D →
    Result o o' s t s' t' C δ D

/-- Consecutive returns in the same chart only require a bound on the
active increment and on the prescribed slow variation. -/
def Adjacent (p : Pattern B K) (L C δ : ℝ) (J : ℕ) : Prop :=
  ∀ (o : Orbit p), o.J = J → ∀ (s t u : Node o.N o.w),
    Step s t → Step t u → chart s = chart t → chart t = chart u →
    ∀ D : ℝ, 0 ≤ D → B.tol J (gen s) ≤ D →
    (∀ i : Mode o.N, i.val ∈ activeAt (edge s) → ‖o.x s i - o.x t i‖ ≤ D) →
    |p.nominal o.x s - p.nominal o.x t| ≤ L * D →
    Result o o s t t u C δ D

end Kirchhoff.Gevrey.ArcStability
