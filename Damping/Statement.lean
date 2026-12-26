module

public import Damping.LocalDefs
public import Damping.OsgoodRunning
public import Damping.StringDefs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Statements in a scalar spectral representation

The Lebesgue integrability criterion is used with monotone, nonnegative
profiles only. The endpoint 1 has Lebesgue measure zero in that criterion,
but it can be an atom of the measure of the data.
-/
noncomputable section
namespace Damping

open Set MeasureTheory

/-- These are precisely the high-frequency growth and order assumptions of
the dichotomy. Outside the stated domains the extensions are irrelevant. -/
def RegularDamping (γ : ℝ → ℝ) : Prop :=
  MonotoneOn γ (Ici 0) ∧ (∀ x ≥ 0, 0 ≤ γ x) ∧
  ∃ θ : ℝ, θ < 1 ∧ MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)

def Weight (φ : ℝ → ℝ) : Prop :=
  MonotoneOn φ (Ici 1) ∧ ∀ x ≥ 1, 0 ≤ φ x

def Converges (γ φ : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x : ℝ => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1)

def KirchhoffLaw (m : ℝ → ℝ) : Prop :=
  LocallyLipschitzOn (Ici 0) m ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ s ≥ 0, μ ≤ m s

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exponential integrability on the high spectrum with the radius already
absorbed into the weight. -/
def HasData (ν : Measure Y) (ω : Y → ℝ) (φ : ℝ → ℝ) (u₀ v₀ : Y → E) : Prop :=
  IntegrableOn (fun y => ω y * Real.exp (φ (ω y)) *
    (‖ω y • u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2)) {y | 1 ≤ ω y} ν

/-- A spectral solution and uniqueness on every common time interval.
The equality is outside a single null set for each pair of solutions. -/
def GloballySolvable (ν : Measure Y) (ω g : Y → ℝ) (m : ℝ → ℝ) (u₀ v₀ : Y → E) : Prop :=
  ∃ u v, Local.IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v ∧
    ∀ J : Set ℝ, J.OrdConnected → ∀ w z, Local.IsSolution ν ω g m J 0 u₀ v₀ w z →
      ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → u t y = w t y ∧ v t y = z t y

def Decay (ν : Measure Y) (ω g : Y → ℝ) (u₀ v₀ : Y → E) (u v : ℝ → Y → E) : Prop :=
  ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ),
    ‖ω y • u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤
      C * Real.exp (-κ * g y * t) * (‖ω y • u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2)

/-- The hypotheses of Theorem 2.1 in the multiplication representation.
Divergence via right-endpoint lower sums permits a direct Osgood argument. -/
def GlobalProfiles (γ δ φ : ℝ → ℝ) : Prop :=
  Measurable γ ∧ (∀ x ≥ 0, 0 ≤ γ x) ∧
  (∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x)) ∧
  Weight δ ∧ ContinuousOn δ (Ici 1) ∧ (∀ x ≥ 1, δ x ≤ γ x) ∧
  Weight φ ∧ ContinuousOn φ (Ici 1) ∧
  Osgood.Diverges (fun x => φ x + δ x) (Osgood.running δ)

/-- The implication for a given spectral representation in the divergent case. -/
def PositiveCase (ν : Measure Y) (ω : Y → ℝ) (γ φ m : ℝ → ℝ)
    (u₀ v₀ : Y → E) : Prop :=
  RegularDamping γ → Weight φ → ¬ Converges γ φ → KirchhoffLaw m →
  Measurable ω → (∀ y, 0 ≤ ω y) → Local.InDomain ν ω u₀ v₀ →
  (∃ r > (0 : ℝ), HasData ν ω (fun z => r * φ z) u₀ v₀) →
  GloballySolvable ν ω (γ ∘ ω) m u₀ v₀

/-- The negative case concerns one operator and one law. -/
def NegativeCase (γ φ : ℝ → ℝ) : Prop :=
  RegularDamping γ → Weight φ → Converges γ φ → String.Counterexample γ φ

end Damping
