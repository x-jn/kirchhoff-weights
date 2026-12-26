module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Spectral weights and damping in the Kirchhoff equation

The displacement, its velocity and the initial data in the finite case
are chosen together, before all regularity exponents. Frequencies are
those of the nonnegative square root of the operator. All time derivatives
at the initial point are right derivatives.

The proofs are supplied independently by Solution. For each statement,
compare the corresponding theorem of the same name in Kirchhoff.Registration.
-/

@[expose] public section
noncomputable section

/-! ## Integral criterion -/

namespace Kirchhoff.Registration
open MeasureTheory Set

/-- Damping is nonnegative and nondecreasing. The ratio controls its high-frequency growth. -/
def DampingProfile (γ : ℝ → ℝ) : Prop :=
  MonotoneOn γ (Ici 0) ∧ (∀ x ≥ 0, 0 ≤ γ x) ∧
  ∃ θ : ℝ, θ < 1 ∧ MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)

/-- A high-frequency weight may have jumps or be constant on intervals. -/
def Weight (φ : ℝ → ℝ) : Prop :=
  MonotoneOn φ (Ici 1) ∧ ∀ x ≥ 1, 0 ≤ φ x

/-- The threshold is a nonnegative Lebesgue integral, possibly infinite. -/
def criterion (γ φ : ℝ → ℝ) : ENNReal :=
  ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal ((1 + γ r) * (φ r + γ r) / r ^ 2)

/-- Strict hyperbolicity and local Lipschitz continuity on the nonnegative half-line. -/
def Law (m : ℝ → ℝ) : Prop :=
  LocallyLipschitzOn (Ici 0) m ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ s ≥ 0, μ ≤ m s

end Kirchhoff.Registration

/-! ## Spectral representation and solution concept -/

namespace Kirchhoff.Registration
open MeasureTheory
variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Y] {ν : Measure Y}

/-- Nonnegativity on the operator domain over the real or complex field. -/
def Nonnegative (A : H →ₗ.[𝕜] H) : Prop :=
  ∀ x : A.domain, 0 ≤ RCLike.re (inner 𝕜 (x : H) (A x))

/-- The square of the frequency represents the entire graph of the operator. -/
def Represents (A : H →ₗ.[𝕜] H) (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ) : Prop :=
  Measurable ω ∧ (∀ y, 0 ≤ ω y) ∧
    ∀ x z : H, (x,z) ∈ A.graph ↔ ∀ᵐ y ∂ν, U z y = (ω y)^2 • U x y

/-- The multiplier with real symbol w takes x to z. -/
def Multiplies (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (w : Y → ℝ) (x z : H) : Prop :=
  ∀ᵐ y ∂ν, U z y = w y • U x y

/-- Membership in the domain of A^q. Negative q is used only with a spectral gap. -/
def InPower (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ) (q : ℝ) (x : H) : Prop :=
  ∃ z, Multiplies U (fun y => (ω y) ^ (2 * q)) x z

/-- The scalar spectral measure of the frequency at x. -/
def scalarMeasure (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ) (x : H) : Measure ℝ :=
  (ν.withDensity (fun y => ENNReal.ofReal (‖U x y‖ ^ 2))).map ω

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open Set Filter MeasureTheory
open scoped Topology
universe v k u
variable {𝕜 : Type k} {H : Type u} {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [MeasurableSpace Y] {ν : Measure Y}

/-- The graph norm is continuous. The equations hold off one null set, including at frequency zero. -/
def IsSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure Y) (ω g : Y → ℝ) (m : ℝ → ℝ) (J : Set ℝ) (a : ℝ)
    (u₀ v₀ : Y → E) (u v : ℝ → Y → E) : Prop :=
  let d (r : ℝ) (x y : E) := (1+r) * (‖r • x‖^2 + ‖y‖^2)
  let c (t : ℝ) := m (∫ y, ‖ω y • u t y‖^2 ∂ν)
  a ∈ J ∧ (∀ t ∈ J, AEStronglyMeasurable (u t) ν ∧ AEStronglyMeasurable (v t) ν ∧
    Integrable (fun y => ‖u t y‖^2) ν ∧ Integrable (fun y => d (ω y) (u t y) (v t y)) ν) ∧
  (∀ t ∈ J, Tendsto (fun s => ∫ y, (‖u s y - u t y‖^2 +
    d (ω y) (u s y-u t y) (v s y-v t y)) ∂ν) (𝓝[J] t) (𝓝 0)) ∧
  ∀ᵐ y ∂ν, u a y = u₀ y ∧ v a y = v₀ y ∧
    (∀ t ∈ J, HasDerivWithinAt (fun s => u s y) (v t y) J t) ∧
    ∀ t ∈ J, HasDerivWithinAt (fun s => v s y)
      ((-(ω y*c t)) • (ω y • u t y) - (2*g y) • v t y) J t

/-- The physical curves and their fractional powers are continuous in the original space. -/
def Evolution (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω g : Y → ℝ) (m : ℝ → ℝ) (J : Set ℝ)
    (p q : H) (P Q : ℝ → H) : Prop :=
  P 0 = p ∧ Q 0 = q ∧ ContinuousOn P J ∧ ContinuousOn Q J ∧
  (letI : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
   ∀ t ∈ J, HasDerivWithinAt P (Q t) J t) ∧
  (∃ X V : ℝ → H, ContinuousOn X J ∧ ContinuousOn V J ∧
    ∀ t ∈ J, Multiplies U (fun y => ω y ^ (2 * (3/4 : ℝ))) (P t) (X t) ∧
      Multiplies U (fun y => ω y ^ (2 * (1/4 : ℝ))) (Q t) (V t)) ∧
  ∃ f h : ℝ → Y → 𝕜, IsSolution ν ω g m J 0 (U p) (U q) f h ∧
    ∀ t ∈ J, ⇑(U (P t)) =ᵐ[ν] f t ∧ ⇑(U (Q t)) =ᵐ[ν] h t

/-- Every competing spectral solution agrees on the common forward interval. -/
def UniqueEvolution (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω g : Y → ℝ) (m : ℝ → ℝ)
    (p q : H) (P Q : ℝ → H) : Prop :=
  Evolution U ω g m (Ici 0) p q P Q ∧
    ∀ J : Set ℝ, J.OrdConnected → ∀ R S, Evolution U ω g m J p q R S →
      ∀ t ∈ J, 0 ≤ t → P t = R t ∧ Q t = S t

/-- A spectral model exists. The same two Hilbert curves solve the problem in every model. -/
def GlobalCurves (A : H →ₗ.[𝕜] H) (γ m : ℝ → ℝ) (p q : H) (P Q : ℝ → H) : Prop :=
  (∃ (Z : Type u) (_ : MeasurableSpace Z) (μ : Measure Z)
    (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ) (ω : Z → ℝ),
      Represents A U ω ∧ UniqueEvolution U ω (γ ∘ ω) m p q P Q) ∧
  ∀ (Z : Type v) [MeasurableSpace Z] (μ : Measure Z)
    (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ) (ω : Z → ℝ), Represents A U ω →
      UniqueEvolution U ω (γ ∘ ω) m p q P Q
end Kirchhoff.Registration

/-! ## Global existence and uniqueness -/

namespace Kirchhoff.Registration
open MeasureTheory Set
universe vGlobal kGlobal uGlobal
variable {𝕜 : Type kGlobal} {H : Type uGlobal} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H]

/-- Weighted high-frequency energy in spectral coordinates. The endpoint one is included. -/
def SpectralData (A : H →ₗ.[𝕜] H) (φ : ℝ → ℝ) (p q : H) : Prop :=
  ∀ (Y : Type uGlobal) [MeasurableSpace Y] (ν : Measure Y)
    (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ), Represents A U ω →
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x^3) ∂scalarMeasure U ω p) +
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x) ∂scalarMeasure U ω q) < ⊤

/-- Divergence gives global existence and uniqueness at any positive radius. -/
theorem globalThreshold [CompleteSpace H] (A : H →ₗ.[𝕜] H) (hA : IsSelfAdjoint A)
    (hn : Nonnegative A) (p q : H) {γ φ m : ℝ → ℝ}
    (hγ : DampingProfile γ) (hφ : Weight φ) (hm : Law m) (hdiv : criterion γ φ = ⊤)
    (hdata : ∃ r > (0 : ℝ), SpectralData A (fun x => r * φ x) p q) :
    ∃ P Q : ℝ → H, GlobalCurves.{vGlobal,kGlobal,uGlobal} A γ m p q P Q := by sorry

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open Set MeasureTheory
universe vData uData
/-- A model exists without any condition on the data. One may test the moments in any model. -/
theorem spectralModels {𝕜 : Type*} {H : Type uData} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : H →ₗ.[𝕜] H)
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) :
    (∃ (Z : Type uData) (_ : MeasurableSpace Z) (μ : Measure Z)
      (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ) (ξ : Z → ℝ), Represents A V ξ) ∧
    ∀ (Y : Type vData) [MeasurableSpace Y] (ν : Measure Y) (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν)
      (ω : Y → ℝ), Represents A U ω → ∀ (φ : ℝ → ℝ) (p q : H), SpectralData A φ p q ↔
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x^3) ∂scalarMeasure U ω p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x) ∂scalarMeasure U ω q) < ⊤ := by sorry

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set
universe kOsc uOsc vOsc

/-- Extend the continuous nondecreasing integrator constantly below one. -/
def stieltjesWeight {W : ℝ → ℝ} (h : MonotoneOn W (Ici 1)) (hc : ContinuousOn W (Ici 1)) :
    StieltjesFunction ℝ where
  toFun := fun t => W (max 1 t)
  mono' := fun x y hxy => h (mem_Ici.mpr (le_max_left 1 x)) (mem_Ici.mpr (le_max_left 1 y))
    (max_le_max_left 1 hxy)
  right_continuous' := fun _ => (hc.comp_continuous (continuous_const.max continuous_id)
    (fun x => mem_Ici.mpr (le_max_left (1 : ℝ) x))).continuousWithinAt

/-- The Stieltjes criterion. A spectral gap and a positive minorant give uniform exponential rates. -/
theorem globalStieltjes {μ G : ℝ} (hμ : 0 < μ) (hG : 0 ≤ G) :
  ∃ κ > (0 : ℝ), ∀ (𝕜 : Type kOsc) (H : Type uOsc) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : H →ₗ.[𝕜] H),
    IsSelfAdjoint A → Nonnegative A → ∀ (γ ρ φ m : ℝ → ℝ) (p q : H),
    Measurable (fun x : Ici (0 : ℝ) => γ x) → (∀ x ≥ 0, 0 ≤ γ x) →
    (∀ x ≥ 0, γ x ≤ G * (1+x)) →
    ∀ (hρ : Weight ρ) (hcρ : ContinuousOn ρ (Ici 1)), (∀ x ≥ 1, ρ x ≤ γ x) →
    ∀ (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1)),
    (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / sSup ((fun t => t / (1 + ρ t)) '' Icc 1 x))
      ∂(stieltjesWeight (W := fun x => φ x + ρ x) (hφ.1.add hρ.1) (hcφ.add hcρ)).measure) = ⊤ →
    LocallyLipschitzOn (Ici 0) m → (∀ x ≥ 0, μ ≤ m x) → SpectralData A φ p q →
    ∃ P Q, GlobalCurves.{vOsc,kOsc,uOsc} A γ m p q P Q ∧
      ({s : 𝕜 | ¬ ∃ R : H →L[𝕜] H, (∀ y, (R y,y + s • R y) ∈ A.graph) ∧
        ∀ x z, (x,z) ∈ A.graph → R (z - s • x) = x} ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1 →
      (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ ρ x) →
      ∃ C > (0 : ℝ), ∀ (Y : Type vOsc) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        ∀ u v, IsSolution ν ξ (γ ∘ ξ) m (Ici 0) 0 (V p) (V q) u v →
        ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ), ‖ξ y • u t y‖^2 + ‖v t y‖^2 ≤
          C * Real.exp (-κ * γ (ξ y) * t) * (‖ξ y • V p y‖^2 + ‖V q y‖^2)) := by sorry

end Kirchhoff.Registration

/-! ## The Dirichlet string -/

namespace Kirchhoff.Registration
open MeasureTheory Set Filter
open scoped Topology ContDiff

/-- Zero-based indices enumerate the positive Dirichlet frequencies. -/
def frequency (n : ℕ) : ℝ := (n : ℝ) + 1
/-- The normalized real eigenfunction of the fixed-end string. -/
def sineMode (n : ℕ) (x : ℝ) := Real.sqrt (2 / Real.pi) * Real.sin (frequency n * x)
/-- Fourier coefficient in the real orthonormal sine basis. -/
def sineCoeff (f : ℝ → ℝ) (n : ℕ) := ∫ x in Ioo 0 Real.pi, f x * sineMode n x
/-- The time derivative is taken from the right at zero. -/
def timeDerivative (u : ℝ → ℝ → ℝ) (t x : ℝ) := derivWithin (fun s => u s x) (Ici 0) t
/-- Squared norm of the spatial derivative. -/
def stringStrain (f : ℝ → ℝ) := ∫ x in Ioo 0 Real.pi, deriv f x ^ 2
/-- Doubled Kirchhoff energy for the law m(s) = 1 + s. -/
def stringEnergy (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  (∫ x in Ioo 0 Real.pi, timeDerivative u t x ^ 2) + stringStrain (u t) + stringStrain (u t)^2 / 2
/-- Action of a spectral multiplier on a sine series, used with convergence below. -/
def stringMultiplier (γ f : ℝ → ℝ) (x : ℝ) :=
  ∑' n, γ (frequency n) * sineCoeff f n * sineMode n x
/-- Classical Dirichlet equation with damping 2γ(√A)u′, including the initial time. -/
def StringClassical (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (T : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 Real.pi) ∧
  (∀ x ∈ Icc 0 Real.pi, u 0 x = f x ∧ timeDerivative u 0 x = g x) ∧
  ∀ t ∈ Ico 0 T, u t 0 = 0 ∧ u t Real.pi = 0 ∧
    IntegrableOn (fun x => deriv (u t) x ^ 2) (Ioo 0 Real.pi) ∧
    IntegrableOn (fun x => timeDerivative u t x ^ 2) (Ioo 0 Real.pi) ∧
    (∀ x ∈ Icc 0 Real.pi,
      HasDerivWithinAt (fun s => u s x) (timeDerivative u t x) (Ici 0) t ∧
      HasDerivWithinAt (fun s => timeDerivative u s x)
        (timeDerivative (timeDerivative u) t x) (Ici 0) t ∧
      HasSum (fun n => γ (frequency n) * sineCoeff (timeDerivative u t) n * sineMode n x)
        (stringMultiplier γ (timeDerivative u t) x)) ∧
    ∀ x ∈ Ioo 0 Real.pi, HasDerivAt (u t) (deriv (u t) x) x ∧
      HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x ∧
      timeDerivative (timeDerivative u) t x + 2 * stringMultiplier γ (timeDerivative u t) x +
        (1 + stringStrain (u t)) * (-deriv (deriv (u t)) x) = 0
/-- Domain of the q-th power of the positive Dirichlet Laplacian. -/
def StringDomain (q : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) ∧
    Summable (fun n => (frequency n ^ (2*q) * sineCoeff f n)^2)
/-- Squared L² norm of that power on its domain. -/
def stringPowerSq (q : ℝ) (f : ℝ → ℝ) := ∑' n, (frequency n ^ (2*q) * sineCoeff f n)^2
/-- All positive radii and polynomial moments for one pair. -/
def AllStringData (φ f g : ℝ → ℝ) : Prop :=
  ∀ Θ q : ℝ, 0 < Θ → 0 < q → Summable (fun n =>
    Real.exp (Θ * φ (frequency n)) * frequency n ^ q * (sineCoeff f n ^ 2 + sineCoeff g n ^ 2))
/-- Every power exists before T. The energy pair (√A u,u′) has no strong left limit,
and every positive excess order diverges along the full left-hand filter. -/
def StringBlowup (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → StringDomain q (u t) ∧ StringDomain q (timeDerivative u t)) ∧
  (∀ a b : ℕ → ℝ, Summable (fun n => a n ^ 2 + b n ^ 2) →
    let d := fun t n => (frequency n * sineCoeff (u t) n - a n)^2 +
      (sineCoeff (timeDerivative u t) n - b n)^2
    (∀ t ∈ Ico 0 T, Summable (d t)) ∧ ¬ Tendsto (fun t => ∑' n, d t n) (𝓝[<] T) (𝓝 0)) ∧
  ∀ σ : ℝ, 0 < σ → Tendsto (fun t =>
    stringPowerSq (1/2 + σ) (u t) + stringPowerSq σ (timeDerivative u t)) (𝓝[<] T) atTop
end Kirchhoff.Registration

/-! ## Finite time blow-up and the undamped threshold -/

namespace Kirchhoff.Registration
open MeasureTheory Set Filter
open scoped Topology ContDiff

/-- The positive frequencies occupy slots 1, 2, … in the graph-continuous system. -/
def StringModes (γ : ℝ → ℝ) (J : Set ℝ) (f g : ℝ → ℝ) (u v : ℝ → ℕ → ℝ) : Prop :=
  let a (h : ℝ → ℝ) (n : ℕ) := Nat.casesOn n (0 : ℝ) (sineCoeff h)
  IsSolution Measure.count (fun n : ℕ => (n : ℝ)) (fun n : ℕ => γ n)
    (fun x => 1+x) J 0 (a f) (a g) u v
/-- The field and its derivative have exactly the asserted spectral coordinates. -/
def StringExpansion (J : Set ℝ) (w : ℝ → ℝ → ℝ) (u v : ℝ → ℕ → ℝ) : Prop :=
  ∀ t ∈ J, ∀ n, sineCoeff (w t) n = u t (n+1) ∧ sineCoeff (timeDerivative w t) n = v t (n+1)

/-- The squared L² norm of the square root of the damping acting on the actual velocity. -/
def stringDissipation (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in Ioo 0 Real.pi, stringMultiplier (fun r => Real.sqrt (γ r)) (timeDerivative u t) x ^ 2

/-- One classical solution realizes all positive exponents simultaneously.
The prescribed lifetime and total energy loss bounds can both be arbitrarily small. -/
theorem shortStringBlowup {γ φ : ℝ → ℝ} (hγ : DampingProfile γ) (hφ : Weight φ)
    (hfin : criterion γ φ < ⊤) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ T ∈ Ioo 0 τ, ∃ f g u, AllStringData φ f g ∧ StringClassical γ u T f g ∧
      StringBlowup u T ∧ stringEnergy u 0 = 2002000 ∧
      (∃ a b, StringModes γ (Ico 0 T) f g a b ∧ StringExpansion (Ico 0 T) u a b) ∧
      (∀ J : Set ℝ, J.OrdConnected → T ∈ J → ¬ ∃ a b, StringModes γ J f g a b) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => stringMultiplier γ (timeDerivative u p.1) p.2)
        (Ico 0 T ×ˢ Icc 0 Real.pi) ∧
      (∀ t ∈ Ico 0 T,
        (∀ x ∈ Icc 0 Real.pi, HasSum (fun n => Real.sqrt (γ (frequency n)) *
          sineCoeff (timeDerivative u t) n * sineMode n x)
          (stringMultiplier (fun r => Real.sqrt (γ r)) (timeDerivative u t) x)) ∧
        HasSum (fun n => γ (frequency n) * sineCoeff (timeDerivative u t) n ^ 2)
          (stringDissipation γ u t) ∧
        IntegrableOn (fun x => stringMultiplier (fun r => Real.sqrt (γ r))
          (timeDerivative u t) x ^ 2) (Ioo 0 Real.pi) ∧
        HasDerivWithinAt (stringEnergy u) (-4 * stringDissipation γ u t) (Ici 0) t ∧
        IntervalIntegrable (stringDissipation γ u) volume 0 t ∧
        stringEnergy u t + 4 * (∫ r in (0 : ℝ)..t, stringDissipation γ u r) = stringEnergy u 0) ∧
      IntegrableOn (stringDissipation γ u) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, stringDissipation γ u t) < ε ∧
      (∃ L > 0, Tendsto (stringEnergy u) (𝓝[<] T) (𝓝 L) ∧
        L + 4 * (∫ t in Ico 0 T, stringDissipation γ u t) = stringEnergy u 0) ∧
      ∀ R : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ F : Finset ℕ, (∀ n ∈ F, R ≤ frequency n) ∧
        1001/2 ≤ ∑ n ∈ F, ((frequency n * sineCoeff (u t) n)^2 +
          sineCoeff (timeDerivative u t) n ^ 2) := by sorry

/-- At zero damping the test reduces to the undamped weight integral. -/
theorem criterionZero (φ : ℝ → ℝ) :
    criterion (fun _ => 0) φ = ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2) := by sorry

/-- Exact undamped threshold for blow-up with conservation and no strong energy trace. -/
theorem undampedStringBlowup {φ : ℝ → ℝ} (hφ : Weight φ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤ ↔
      ∃ T > 0, ∃ f g u, AllStringData φ f g ∧ StringClassical (fun _ => 0) u T f g ∧
        (∀ t ∈ Ico 0 T, stringEnergy u t = stringEnergy u 0) ∧ StringBlowup u T := by sorry

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open Set MeasureTheory
open scoped lp
/-- The two data carry polynomial weights of orders three and one, respectively. -/
def StringInitialEnergy (φ : ℝ → ℝ) (r : ℝ) (f g : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) ∧ MemLp g 2 (volume.restrict (Ioo 0 Real.pi)) ∧
  Summable (fun n => Real.exp (r * φ (frequency n)) * frequency n *
    (frequency n ^ 2 * sineCoeff f n ^ 2 + sineCoeff g n ^ 2))

/-- Global undamped evolution. The four Hilbert curves are the sine coordinates of
A^(3/4)u, A^(1/4)v, A^(1/4)u and A^(-1/4)v. The last derivative encodes the equation. -/
def GlobalString (f g : ℝ → ℝ) : Prop :=
  ∃ u v : ℝ → ℝ → ℝ, u 0 =ᵐ[volume.restrict (Ioo 0 Real.pi)] f ∧
    v 0 =ᵐ[volume.restrict (Ioo 0 Real.pi)] g ∧
    (∀ t ≥ 0, Continuous (u t) ∧ u t 0 = 0 ∧ u t Real.pi = 0 ∧
      MemLp (u t) 2 (volume.restrict (Ioo 0 Real.pi)) ∧
      MemLp (v t) 2 (volume.restrict (Ioo 0 Real.pi)) ∧
      Summable (fun n => (frequency n * sineCoeff (u t) n)^2) ∧ ∀ n,
        HasDerivWithinAt (fun s => sineCoeff (u s) n) (sineCoeff (v t) n) (Ici 0) t ∧
        HasDerivWithinAt (fun s => sineCoeff (v s) n)
          (-(1 + ∑' j, (frequency j * sineCoeff (u t) j)^2) * frequency n ^ 2 *
            sineCoeff (u t) n) (Ici 0) t) ∧
    ∃ X V Q P : ℝ → ℓ²(ℕ, ℝ),
      (∀ t ≥ 0, ∀ n, X t n = Real.sqrt (frequency n) * (frequency n * sineCoeff (u t) n)) ∧
      (∀ t ≥ 0, ∀ n, V t n = Real.sqrt (frequency n) * sineCoeff (v t) n) ∧
      (∀ t ≥ 0, ∀ n, Q t n = frequency n * sineCoeff (u t) n / Real.sqrt (frequency n)) ∧
      (∀ t ≥ 0, ∀ n, P t n = sineCoeff (v t) n / Real.sqrt (frequency n)) ∧
      ContinuousOn X (Ici 0) ∧ ContinuousOn V (Ici 0) ∧
      ContinuousOn Q (Ici 0) ∧ ContinuousOn P (Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt Q (V t) (Ici 0) t) ∧ ∀ t ≥ 0, HasDerivWithinAt P
        ((-(1 + ∑' n, (frequency n * sineCoeff (u t) n)^2)) • X t) (Ici 0) t

/-- The undamped threshold for global strong solvability at some positive data radius. -/
theorem globalStringThreshold {φ : ℝ → ℝ} (hφ : Weight φ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) = ⊤ ↔
      ∀ f g, (∃ r > 0, StringInitialEnergy φ r f g) → GlobalString f g := by sorry

end Kirchhoff.Registration

/-! ## Odd periodic Denjoy–Carleman classes -/

namespace Kirchhoff.Registration
open Set Filter
open scoped ContDiff

/-- Normalized positive log-convex sequence with diverging roots. -/
def CarlemanSequence (M : ℕ → ℝ) : Prop :=
  M 0 = 1 ∧ (∀ k, 0 < M k) ∧ (∀ k, M (k+1)^2 ≤ M k * M (k+2)) ∧
    Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop

/-- A smooth real odd function of period 2π. -/
def OddPeriodic (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ Function.Periodic F (2 * Real.pi) ∧ ∀ x, F (-x) = -F x

/-- One constant controls every derivative at every point. -/
def DerivativeBound (M : ℕ → ℝ) (F : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k x, |iteratedDeriv k F x| ≤ C * B^k * M k

/-- An odd periodic extension satisfies the bound for some positive base. -/
def Roumieu (M : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F, EqOn F f (Icc 0 Real.pi) ∧ OddPeriodic F ∧ ∃ B > 0, DerivativeBound M F B

/-- A single extension satisfies the bound for every positive base. -/
def Beurling (M : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F, EqOn F f (Icc 0 Real.pi) ∧ OddPeriodic F ∧ ∀ B > 0, DerivativeBound M F B

/-- In the odd periodic Roumieu class a zero jet at one point forces vanishing. -/
def QuasiAnalytic (M : ℕ → ℝ) : Prop :=
  ∀ F, OddPeriodic F → (∃ B > 0, DerivativeBound M F B) →
    (∃ x, ∀ k, iteratedDeriv k F x = 0) → ∀ y, F y = 0

/-- Associated logarithmic function, evaluated at positive arguments. -/
def associatedLog (M : ℕ → ℝ) (t : ℝ) : ℝ := ⨆ k : ℕ, Real.log (t^k / M k)

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set
open scoped ContDiff
variable {M : ℕ → ℝ}
/-- Odd periodic and unrestricted uniqueness have the same quotient and integral tests. -/
theorem carlemanCriteria (h : CarlemanSequence M) :
    (QuasiAnalytic M ↔ ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → (∃ B > 0, DerivativeBound M F B) →
      (∃ x, ∀ k, iteratedDeriv k F x = 0) → ∀ y, F y = 0) ∧
    (QuasiAnalytic M ↔ ¬ Summable (fun k : ℕ => M k / M (k+1))) ∧
    ∀ B : ℝ, 0 < B → (QuasiAnalytic M ↔
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (associatedLog M (x/B) / x^2)) = ⊤) := by sorry

/-- Quasi-analyticity characterizes global strong solvability for all Roumieu pairs. -/
theorem roumieuGlobalThreshold (h : CarlemanSequence M) :
    QuasiAnalytic M ↔ ∀ f g, Roumieu M f → Roumieu M g → GlobalString f g := by sorry

/-- One smooth undamped trajectory realizes the prescribed data on every finite strip. -/
theorem roumieuGlobalSmooth (h : CarlemanSequence M) (hq : QuasiAnalytic M)
    {f g : ℝ → ℝ} (hf : Roumieu M f) (hg : Roumieu M g) :
    ∃ u, (∀ T > 0, StringClassical (fun _ => 0) u T f g) ∧
      (∀ t ≥ 0, ∀ q : ℝ, StringDomain q (u t) ∧ StringDomain q (timeDerivative u t)) ∧
      ∀ t ≥ 0, stringEnergy u t = stringEnergy u 0 := by sorry

/-- One singular Beurling pair works for all radii of a common dominating weight. -/
theorem beurlingBlowup (h : CarlemanSequence M) :
    ¬ QuasiAnalytic M ↔ ∃ T f g u, 0 < T ∧ Beurling M f ∧ Beurling M g ∧
      StringClassical (fun _ => 0) u T f g ∧ StringBlowup u T ∧ ¬ GlobalString f g ∧
      (∀ t ∈ Ico 0 T, stringEnergy u t = stringEnergy u 0) ∧
      ∃ φ, Weight φ ∧ (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤ ∧
        AllStringData φ f g ∧ ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, ∀ x ≥ 1,
          associatedLog M ((k : ℝ) * x) ≤ φ x + D := by sorry

end Kirchhoff.Registration

/-! ## Power damping and the Gevrey threshold -/

namespace Kirchhoff.Registration
open Set MeasureTheory

/-- The damping term is twice this multiplier applied to the velocity. -/
def powerDamping (δ σ x : ℝ) : ℝ := δ * x ^ (2*σ)
/-- Finiteness of the joint squared Gevrey norm at order s and radius r. -/
def GevreyMoment (f g : ℝ → ℝ) (s r : ℝ) : Prop :=
  Summable (fun n => Real.exp (2*r*frequency n^(1/s)) * (sineCoeff f n ^ 2 + sineCoeff g n ^ 2))
/-- One global classical field with both prescribed L² traces and all graph powers. -/
def GlobalDampedString (γ f g : ℝ → ℝ) : Prop :=
  ∃ (w : ℝ → ℝ → ℝ) (u v : ℝ → ℕ → ℝ),
    StringModes γ (Ici 0) f g u v ∧ StringExpansion (Ici 0) w u v ∧
    w 0 =ᵐ[volume.restrict (Ioo 0 Real.pi)] f ∧ timeDerivative w 0 =ᵐ[volume.restrict (Ioo 0 Real.pi)] g ∧
    (∀ T > (0 : ℝ), StringClassical γ w T (w 0) (timeDerivative w 0)) ∧
    ∀ t ≥ (0 : ℝ), ∀ q : ℝ, 0 ≤ q → StringDomain q (w t) ∧ StringDomain q (timeDerivative w t)
end Kirchhoff.Registration

namespace Kirchhoff.Registration
open Set MeasureTheory
universe vPowers kPowers uPowers

/-- The integral classifies global solvability of every weighted Dirichlet datum.
The single-radius hypothesis has powers three and one. -/
theorem dampedStringThreshold {γ φ : ℝ → ℝ} (hγ : DampingProfile γ) (hφ : Weight φ) :
    criterion γ φ = ⊤ ↔ ∀ f g, (∃ r > 0, StringInitialEnergy φ r f g) →
      ∃ a b, StringModes γ (Ici 0) f g a b := by sorry

/-- The derivative-class dichotomy persists under bounded admissible damping. -/
theorem boundedCarleman {γ : ℝ → ℝ} {M : ℕ → ℝ} {G : ℝ}
    (hM : CarlemanSequence M) (hγ : DampingProfile γ) (hb : ∀ x ≥ 1, γ x ≤ G) :
    (QuasiAnalytic M → ∀ f g, Roumieu M f → Roumieu M g → GlobalDampedString γ f g) ∧
    (¬ QuasiAnalytic M → ∀ τ > (0 : ℝ), ∃ T ∈ Ioo 0 τ, ∃ f g w,
      Beurling M f ∧ Beurling M g ∧ StringClassical γ w T f g ∧ StringBlowup w T ∧
      ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ¬ ∃ u v, StringModes γ J f g u v) := by sorry

/-- For every nonnegative self-adjoint operator, graph data suffice at and above
one quarter. Below it every Gevrey order through the critical one suffices. -/
theorem globalPowerDamping {𝕜 : Type kPowers} {H : Type uPowers} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (A : H →ₗ.[𝕜] H) (hA : IsSelfAdjoint A) (hn : Nonnegative A) {m : ℝ → ℝ} (hm : Law m)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) (p q : H)
    (hdata : ∀ (Y : Type uPowers) [MeasurableSpace Y] (ν : Measure Y)
      (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ), Represents A U ω →
      (1/4 ≤ σ ∧ InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∨
      (σ < 1/4 ∧ ∃ s > (0 : ℝ), s ≤ 1/(1-2*σ) ∧ ∀ x, x = p ∨ x = q →
        ∃ r > (0 : ℝ), MemLp (fun y => Real.exp (r * ω y^(1/s)) • U x y) 2 ν)) :
    ∃ P Q : ℝ → H, GlobalCurves.{vPowers,kPowers,uPowers} A (powerDamping δ σ) m p q P Q := by sorry

/-- On a spectrum bounded below by one, power damping from one quarter through
one half puts both components in every real power domain at every positive time. -/
theorem powerSmoothing {𝕜 : Type kPowers} {H : Type uPowers} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (A : H →ₗ.[𝕜] H) (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hgap : {s : 𝕜 | ¬ ∃ R : H →L[𝕜] H, (∀ y, (R y,y + s • R y) ∈ A.graph) ∧
      ∀ x z, (x,z) ∈ A.graph → R (z - s • x) = x} ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1)
    {m : ℝ → ℝ} (hm : Law m) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hle : σ ≤ 1/2)
    (p q : H) {Y : Type vPowers} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ} (hU : Represents A U ω)
    (hp : InPower U ω (3/4) p) (hq : InPower U ω (1/4) q) :
    ∃ P Q, UniqueEvolution U ω (powerDamping δ σ ∘ ω) m p q P Q ∧
      ∀ t > (0 : ℝ), ∀ a : ℝ, InPower U ω a (P t) ∧ InPower U ω a (Q t) := by sorry

/-- One real pair works simultaneously for all supercritical orders and radii,
with arbitrarily short lifetime, small dissipation and no graph continuation. -/
theorem singularPowerDamping {δ σ τ ε : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hτ : 0 < τ) (hε : 0 < ε) :
    let γ := powerDamping δ σ
    ∃ (f g : ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧ f = w 0 ∧ g = timeDerivative w 0 ∧
      StringClassical γ w T f g ∧ StringBlowup w T ∧
      (∃ u v, StringModes γ (Ico 0 T) f g u v ∧ StringExpansion (Ico 0 T) w u v) ∧
      (∀ J : Set ℝ, J.OrdConnected → T ∈ J → ¬ ∃ u v, StringModes γ J f g u v) ∧
      (∀ s r : ℝ, 0 < s → 0 < r → (GevreyMoment f g s r ↔ 1/(1-2*σ) < s)) ∧
      (∀ s > 1/(1-2*σ), ∀ r > (0 : ℝ),
        Summable (fun n => Real.exp (2*r*frequency n^(1/s)) * sineCoeff f n ^ 2) ∧
        Summable (fun n => Real.exp (2*r*frequency n^(1/s)) * sineCoeff g n ^ 2)) ∧
      let d := fun t n => γ (frequency n) * sineCoeff (timeDerivative w t) n ^ 2
      (∀ t ∈ Ico 0 T, Summable (d t)) ∧ IntegrableOn (fun t => ∑' n, d t n) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ∑' n, d t n) < ε := by sorry

/-- Uniqueness on the common forward interval uses only graph-continuous modes. -/
theorem stringModesUnique {γ f g : ℝ → ℝ} (hγ : ∀ n : ℕ, 0 ≤ γ n)
    {J K : Set ℝ} (hJ : J.OrdConnected) (hK : K.OrdConnected) {u v a b : ℝ → ℕ → ℝ}
    (hu : StringModes γ J f g u v) (ha : StringModes γ K f g a b) :
    ∀ t ∈ J ∩ K, 0 ≤ t → u t = a t ∧ v t = b t := by sorry

/-- Both endpoint equalities are on the global side. The reduced integral
test below one quarter applies to every nonnegative nondecreasing weight. -/
theorem powerStringThreshold {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) :
    let γ := powerDamping δ σ
    ((∀ f g, (∀ q > (0 : ℝ), StringDomain q f ∧ StringDomain q g) →
      GlobalDampedString γ f g) ↔ 1/4 ≤ σ) ∧
    (σ < 1/4 → (∀ φ, Weight φ → (criterion γ φ = ⊤ ↔
      ¬ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1))) ∧
      ∀ s > (0 : ℝ), (∀ f g, MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) →
        MemLp g 2 (volume.restrict (Ioo 0 Real.pi)) → (∃ r > (0 : ℝ), GevreyMoment f g s r) →
        GlobalDampedString γ f g) ↔ s ≤ 1/(1-2*σ)) := by sorry

end Kirchhoff.Registration

/-! ## Constant friction in the strong solution class -/

namespace Kirchhoff.Registration
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff

/-- The real Hilbert space of the Dirichlet string. -/
abbrev StringHilbert := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) Real.pi))

/-- The graph of A^q, where A is the positive Dirichlet Laplacian on (0,π). -/
def StringPowerGraph (q : ℝ) (f g : StringHilbert) : Prop :=
  ∀ n : ℕ, sineCoeff g n = frequency n ^ (2*q) * sineCoeff f n

/-- The sine multiplier at q = 1 gives a densely defined positive self-adjoint operator. -/
theorem string_laplacian :
    SeparableSpace StringHilbert ∧ ∃ A : StringHilbert →ₗ.[ℝ] StringHilbert,
      Dense (A.domain : Set StringHilbert) ∧ IsSelfAdjoint A ∧
      (∀ x : A.domain, ‖(x : StringHilbert)‖^2 ≤ inner ℝ (x : StringHilbert) (A x)) ∧
      ∀ f g, (f,g) ∈ A.graph ↔ StringPowerGraph 1 f g := by sorry

/-- Strong solution in the sense of Ghisi–Gobbino (4.3). The pairs with D and B
express C¹ in the graph of A^(1/2) and continuity in the graph of A. -/
def StrongFriction (ε : ℝ) (J : Set ℝ) (x y : StringHilbert) (u : ℝ → StringHilbert) : Prop :=
  0 ∈ J ∧ u 0 = x ∧ derivWithin u J 0 = y ∧ ContDiffOn ℝ 2 u J ∧
  ∃ D B : ℝ → StringHilbert,
    ContDiffOn ℝ 1 (fun t => (u t,D t)) J ∧ ContinuousOn (fun t => (u t,B t)) J ∧
    (∀ t ∈ J, StringPowerGraph (1/2) (u t) (D t) ∧ StringPowerGraph 1 (u t) (B t)) ∧
    ∀ t ∈ J, ε • derivWithin (derivWithin u J) J t + derivWithin u J t +
      (1 + ‖D t‖^2) • B t = 0

/-- For each prescribed positive mass there are smooth data with a unique local
strong solution but no global strong solution. The same data have every Gevrey
radius at every order above one. P and Q record the powers of u and u′. -/
theorem constant_friction_counterexample (ε : ℝ) (hε : 0 < ε) :
    ∃ (x y : StringHilbert) (T : ℝ) (u : ℝ → StringHilbert)
      (P Q : ℝ → ℝ → StringHilbert),
      0 < T ∧
      (∀ q : ℝ, 0 ≤ q → (∃ a, StringPowerGraph q x a) ∧ (∃ b, StringPowerGraph q y b)) ∧
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → ∃ a b : StringHilbert, ∀ n,
        sineCoeff a n = Real.exp (r * frequency n ^ (1/s)) * sineCoeff x n ∧
        sineCoeff b n = Real.exp (r * frequency n ^ (1/s)) * sineCoeff y n) ∧
      StrongFriction ε (Ico 0 T) x y u ∧
      (∃ w : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (Function.uncurry w) (Ico 0 T ×ˢ Icc 0 Real.pi) ∧
        (∀ t ∈ Ico 0 T, u t =ᵐ[volume.restrict (Ioo 0 Real.pi)] w t ∧
          derivWithin u (Ico 0 T) t =ᵐ[volume.restrict (Ioo 0 Real.pi)] timeDerivative w t) ∧
        (∀ t ∈ Ico 0 T, w t 0 = 0 ∧ w t Real.pi = 0) ∧
        (∀ t ∈ Ico 0 T, IntegrableOn (fun z => deriv (w t) z ^ 2) (Ioo 0 Real.pi)) ∧
        ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo 0 Real.pi, ε * timeDerivative (timeDerivative w) t z +
          timeDerivative w t z + (1 + stringStrain (w t)) * (-deriv (deriv (w t)) z) = 0) ∧
      (∀ S : ℝ, 0 < S → S ≤ T → ∀ v, StrongFriction ε (Ico 0 S) x y v →
        EqOn u v (Ico 0 S)) ∧
      (∀ t ∈ Ico 0 T, P t 0 = u t ∧ Q t 0 = derivWithin u (Ico 0 T) t ∧
        ∀ q : ℝ, 0 ≤ q → StringPowerGraph q (P t 0) (P t q) ∧
          StringPowerGraph q (Q t 0) (Q t q)) ∧
      (∀ b : ℝ, 0 < b →
        Tendsto (fun t => ‖P t (1/2 + b)‖^2 + ‖Q t b‖^2) (𝓝[<] T) atTop) ∧
      (¬ ∃ a d v : StringHilbert, StringPowerGraph (1/2) a d ∧
        Tendsto (fun t => ((P t 0,P t (1/2)),Q t 0)) (𝓝[<] T) (𝓝 ((a,d),v))) ∧
      (¬ ∃ v, StrongFriction ε (Icc 0 T) x y v) ∧
      ¬ ∃ v, StrongFriction ε (Ici 0) x y v := by sorry

end Kirchhoff.Registration

/-! ## Relatively dense spectra, including continuous spectra -/

namespace Kirchhoff.Registration
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
universe uOperator vOperator
variable {H : Type uOperator} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The high spectrum of the square root has bounded gaps. A frequency belongs
to this spectrum when the shift by its square has no bounded two-sided inverse. -/
def SpectralCover (A : H →ₗ.[ℝ] H) : Prop :=
  ∃ C > 0, ∃ r₀ > 0, ∀ r : ℝ, r₀ ≤ r → ∃ w : ℝ, 0 ≤ w ∧ |w-r| ≤ C ∧
    ¬ ∃ R : H →L[ℝ] H, (∀ y, (R y,y + w^2 • R y) ∈ A.graph) ∧
      ∀ x z, (x,z) ∈ A.graph → R (z - w^2 • x) = x

/-- Twice the mechanical energy for the law m(s) = 1 + s. -/
def operatorEnergy (L Q : ℝ → H) (t : ℝ) : ℝ :=
  ‖Q t‖^2 + (‖L t‖^2 + (‖L t‖^2)^2/2)

/-- The maximal solution in one spectral model, with the high projection,
weighted moments and full left divergence. Each graph curve is smooth in both coordinates. -/
def OperatorCoordinates {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ) (γ φ : ℝ → ℝ)
    (T : ℝ) (P Q L D : ℝ → H) : Prop :=
  let J := Ico 0 T
  let μ := fun t => scalarMeasure U ξ (P t) + scalarMeasure U ξ (Q t)
  Evolution U ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) P Q ∧
  (∀ I : Set ℝ, I.OrdConnected → ∀ X V,
    Evolution U ξ (γ ∘ ξ) (fun s => 1+s) I (P 0) (Q 0) X V →
      ∀ t ∈ J ∩ I, P t = X t ∧ Q t = V t) ∧
  (∀ I : Set ℝ, I.OrdConnected → T ∈ I →
    ¬ ∃ X V, Evolution U ξ (γ ∘ ξ) (fun s => 1+s) I (P 0) (Q 0) X V) ∧
  (∀ t ∈ J, Multiplies U ξ (P t) (L t) ∧ Multiplies U (γ ∘ ξ) (Q t) (D t) ∧
    (∀ᵐ y ∂ν, ξ y < 1 → U (P t) y = 0 ∧ U (Q t) y = 0) ∧
    (∀ B : Set ℝ, MeasurableSet B → (μ t B = 0 ↔ μ 0 B = 0)) ∧
    (∀ b : ℝ, 0 < μ t (Ioi b)) ∧
    Integrable (fun y => γ (ξ y) * ‖U (Q t) y‖^2) ν ∧
    (∫ y, γ (ξ y) * ‖U (Q t) y‖^2 ∂ν) = ⟪D t,Q t⟫_ℝ) ∧
  (∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
    (∫⁻ r in Ici (1:ℝ), ENNReal.ofReal (Real.exp (Θ * φ r) * r^q) ∂(μ 0)) < ⊤) ∧
  (∀ q : ℝ, 0 ≤ q → ∃ X V : ℝ → H,
    ContDiffOn ℝ ∞ (fun t => (P t,X t)) J ∧ ContDiffOn ℝ ∞ (fun t => (Q t,V t)) J ∧
    ∀ t ∈ J, Multiplies U (fun y => ξ y ^ (2*q)) (P t) (X t) ∧
      Multiplies U (fun y => ξ y ^ (2*q)) (Q t) (V t) ∧ HasDerivWithinAt X (V t) J t) ∧
  ∀ b : ℝ, 0 < b → ∃ X V : ℝ → H,
    (∀ t ∈ J, Multiplies U (fun y => ξ y ^ (2*(1/2+b))) (P t) (X t) ∧
      Multiplies U (fun y => ξ y ^ (2*b)) (Q t) (V t)) ∧
    Tendsto (fun t => ‖X t‖^2 + ‖V t‖^2) (𝓝[<] T) atTop

/-- One real solution for all powers and all spectral models, with a concrete
model as a witness. Its energy has a positive limit, but the strain and
velocity have no joint strong limit. The total dissipation is at most ε. -/
def OperatorBreakdown (A : H →ₗ.[ℝ] H) (γ φ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ P Q L D R Z : ℝ → H,
    let J := Ico 0 T
    let rate := fun t => ⟪D t,Q t⟫_ℝ
    ContDiffOn ℝ ∞ P J ∧ ContDiffOn ℝ ∞ Q J ∧ ContDiffOn ℝ ∞ L J ∧
    ContDiffOn ℝ ∞ D J ∧ ContDiffOn ℝ ∞ R J ∧ ContDiffOn ℝ ∞ Z J ∧
    (∀ t ∈ J, HasDerivWithinAt P (Q t) J t ∧ HasDerivWithinAt Q (Z t) J t ∧
      (P t,R t) ∈ A.graph ∧ Z t + (2:ℝ) • D t + (1 + ‖L t‖^2) • R t = 0) ∧
    IntegrableOn rate J ∧ 4 * (∫ s in J, rate s) ≤ ε ∧
    (∀ t ∈ J, 0 ≤ rate t ∧ HasDerivWithinAt (operatorEnergy L Q) (-4 * rate t) J t ∧
      operatorEnergy L Q t + 4 * (∫ s in (0:ℝ)..t, rate s) = operatorEnergy L Q 0) ∧
    (∃ e : ℝ, 0 < e ∧ Tendsto (operatorEnergy L Q) (𝓝[<] T) (𝓝 e) ∧
      e + 4 * (∫ s in J, rate s) = operatorEnergy L Q 0) ∧
    (γ = (fun _ => 0) → ∀ t ∈ J, operatorEnergy L Q t = operatorEnergy L Q 0) ∧
    (∀ x v, ¬ (Tendsto L (𝓝[<] T) (𝓝 x) ∧ Tendsto Q (𝓝[<] T) (𝓝 v))) ∧
    (∃ (Y : Type uOperator) (_ : MeasurableSpace Y) (ν : Measure Y)
      (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ), Represents A U ξ ∧
        OperatorCoordinates U ξ γ φ T P Q L D) ∧
    ∀ (Y : Type vOperator) [MeasurableSpace Y] (ν : Measure Y)
      (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ), Represents A U ξ →
        OperatorCoordinates U ξ γ φ T P Q L D

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set
universe uRealOp vRealOp
variable {H : Type uRealOp} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {ε : ℝ}

/-- For each positive dissipation budget one smooth real solution works for every
exponent. The high spectrum may be purely continuous. -/
theorem operator_threshold (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hc : SpectralCover A) (hγ : DampingProfile γ) (hφ : Weight φ) (hε : 0 < ε) :
    OperatorBreakdown.{uRealOp,vRealOp} A γ φ ε ↔ criterion γ φ < ⊤ := by sorry

/-- At zero damping the operator threshold reduces to the integral of φ/r²,
and the resulting solution conserves its energy. -/
theorem undamped_operator_threshold (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hc : SpectralCover A) (hφ : Weight φ) :
    OperatorBreakdown.{uRealOp,vRealOp} A (fun _ => 0) φ 0 ↔
    (∫⁻ r in Ici (1:ℝ), ENNReal.ofReal (φ r / r^2)) < ⊤ := by sorry

end Kirchhoff.Registration

/-! ## Dirichlet and Neumann Laplacians on open sets -/

namespace Kirchhoff.Registration
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
variable {d : ℕ}

/-- Euclidean coordinates, with Lebesgue volume. -/
abbrev RegionPoint (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- The real Hilbert space of the open set. -/
abbrev RegionL2 (Ω : Set (RegionPoint d)) := Lp ℝ 2 (volume.restrict Ω)
/-- Ambient Hilbert space for the function and its weak gradient. -/
abbrev SobolevPair (Ω : Set (RegionPoint d)) :=
  WithLp 2 (RegionL2 Ω × PiLp 2 (fun _ : Fin d => RegionL2 Ω))

/-- The ordinary coordinate derivative on an open set. -/
def regionPartial (i : Fin d) (f : RegionPoint d → ℝ) (x : RegionPoint d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The graph of the gradient on compactly supported smooth tests. -/
def testGradients (Ω : Set (RegionPoint d)) : Set (SobolevPair Ω) :=
  {p | ∃ f : RegionPoint d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
    ⇑p.fst =ᵐ[volume.restrict Ω] f ∧ ∀ i, ⇑(p.snd i) =ᵐ[volume.restrict Ω] regionPartial i f}

/-- Dirichlet closes the test graph. Neumann uses the full weak gradient graph. -/
def sobolevGraph (Ω : Set (RegionPoint d)) (dirichlet : Bool) : Set (SobolevPair Ω) :=
  if dirichlet then closure (testGradients Ω) else
    {p | ∀ q ∈ testGradients Ω, ∀ i, ⟪p.snd i,q.fst⟫_ℝ = -⟪p.fst,q.snd i⟫_ℝ}

/-- The full operator graph of the nonnegative variational Laplacian. -/
def VariationalLaplacian (Ω : Set (RegionPoint d)) (dirichlet : Bool)
    (A : RegionL2 Ω →ₗ.[ℝ] RegionL2 Ω) : Prop :=
  ∀ u f, (u,f) ∈ A.graph ↔ ∃ p ∈ sobolevGraph Ω dirichlet, p.fst = u ∧
    ∀ q ∈ sobolevGraph Ω dirichlet, ⟪p.snd,q.snd⟫_ℝ = ⟪f,q.fst⟫_ℝ

/-- A smooth local defining function with positive side inside the open set. -/
def RegionDefining (Ω : Set (RegionPoint d)) (x : RegionPoint d)
    (U : Set (RegionPoint d)) (ρ : RegionPoint d → ℝ) : Prop :=
  IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧ fderiv ℝ ρ x ≠ 0 ∧
    ∀ y ∈ U, y ∈ Ω ↔ 0 < ρ y
end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set
open scoped ContDiff
universe vRegion
variable {d : ℕ} {Ω : Set (RegionPoint d)}

/-- Both variational realizations on every nonempty open set in positive
dimension have bounded frequency gaps and satisfy the full operator threshold. -/
theorem euclidean_threshold (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (dirichlet : Bool) :
    ∃ A : RegionL2 Ω →ₗ.[ℝ] RegionL2 Ω,
      VariationalLaplacian Ω dirichlet A ∧ IsSelfAdjoint A ∧ Nonnegative A ∧ SpectralCover A ∧
      (∀ γ φ : ℝ → ℝ, DampingProfile γ → Weight φ → ∀ ε : ℝ, 0 < ε →
        (OperatorBreakdown.{0,vRegion} A γ φ ε ↔ criterion γ φ < ⊤)) ∧
      ∀ φ : ℝ → ℝ, Weight φ →
        (OperatorBreakdown.{0,vRegion} A (fun _ => 0) φ 0 ↔
          (∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (φ r / r^2)) < ⊤) := by sorry

/-- The four fields of a trajectory satisfying OperatorCoordinates solve the equation pointwise.
On a bounded smooth open set they extend smoothly to the boundary with
zero value or zero normal derivative. -/
theorem euclidean_representatives (ho : IsOpen Ω) {dirichlet : Bool}
    {A : RegionL2 Ω →ₗ.[ℝ] RegionL2 Ω} (hA : VariationalLaplacian Ω dirichlet A)
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {U : RegionL2 Ω ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
    {ξ : Y → ℝ} {γ φ : ℝ → ℝ} {T : ℝ} {P Q L D : ℝ → RegionL2 Ω}
    (hU : Represents A U ξ) (hc : OperatorCoordinates U ξ γ φ T P Q L D) :
    let J := Ico 0 T
    ∃ (Z : ℝ → RegionL2 Ω) (F V B W : ℝ × RegionPoint d → ℝ),
      (∀ G ∈ ({F,V,B,W} : Set (ℝ × RegionPoint d → ℝ)), ContDiffOn ℝ ∞ G (J ×ˢ Ω)) ∧
      (∀ t ∈ J, HasDerivWithinAt Q (Z t) J t ∧
        (fun x => F (t,x)) =ᵐ[volume.restrict Ω] P t ∧
        (fun x => V (t,x)) =ᵐ[volume.restrict Ω] Q t ∧
        (fun x => B (t,x)) =ᵐ[volume.restrict Ω] Z t ∧
        (fun x => W (t,x)) =ᵐ[volume.restrict Ω] D t ∧
        let u := fun x => F (t,x)
        let strain := fun x => ∑ i, regionPartial i u x ^ 2
        IntegrableOn strain Ω ∧ (∫ x in Ω, strain x) = ‖L t‖ ^ 2 ∧
        ∀ x ∈ Ω, HasDerivWithinAt (fun s => F (s,x)) (V (t,x)) J t ∧
          HasDerivWithinAt (fun s => V (s,x)) (B (t,x)) J t ∧
          B (t,x) + 2 * W (t,x) - (1 + ∫ y in Ω, strain y) *
            (∑ i, regionPartial i (regionPartial i u) x) = 0) ∧
      (Bornology.IsBounded Ω → (∀ x ∈ frontier Ω, ∃ S ρ, RegionDefining Ω x S ρ) →
        ∀ G ∈ ({F,V,B,W} : Set (ℝ × RegionPoint d → ℝ)),
          ContDiffOn ℝ ∞ G (J ×ˢ closure Ω) ∧ ∀ t ∈ J, ∀ x ∈ frontier Ω,
            if dirichlet then G (t,x) = 0 else ∀ S ρ, RegionDefining Ω x S ρ →
              fderivWithin ℝ (fun y => G (t,y)) (closure Ω) x
                (‖gradient ρ x‖⁻¹ • gradient ρ x) = 0) := by sorry

end Kirchhoff.Registration

/-! ## Riemannian manifolds and powers of the operator -/

namespace Kirchhoff.Registration
open MeasureTheory Set Bundle
open scoped ContDiff Manifold RealInnerProductSpace
universe uGeom
/-- Real coordinate space with its standard scalar product. -/
abbrev ChartModel (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {M : Type uGeom} [TopologicalSpace M] [ChartedSpace (ChartModel d) M]
  [IsManifold 𝓘(ℝ, ChartModel d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ChartModel d) ∞ (ChartModel d)
    (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The matrix m is the pullback metric, ρ the volume density, and B identifies
covectors with Euclidean components in a common measurable orthonormal frame. -/
def MetricCharts (ν : Measure M) (m B : M → ChartModel d → ChartModel d →L[ℝ] ChartModel d)
    (ρ : M → ChartModel d → ℝ) : Prop :=
  ∀ i : M,
    let c := chartAt (ChartModel d) i
    let η := (ν.restrict c.source).map c
    η.restrict c.target = (volume.restrict c.target).withDensity (fun y => ENNReal.ofReal (ρ i y)) ∧
    (∀ u, AEStronglyMeasurable (fun y => B i y u) η) ∧
    (∀ y ∈ c.target,
      let D := mfderiv 𝓘(ℝ, ChartModel d) 𝓘(ℝ, ChartModel d) c.symm y
      ρ i y = Real.sqrt (LinearMap.det (m i y).toLinearMap) ∧
      ∀ u v, ⟪m i y u,v⟫ = r.g.inner (c.symm y) (D u) (D v) ∧
        ⟪B i y u,B i y v⟫ = ⟪(m i y).inverse u,v⟫) ∧
    ∀ F : M → ℝ, ContMDiff 𝓘(ℝ, ChartModel d) 𝓘(ℝ, ℝ) ∞ F →
      ∀ p ∈ c.source,
        let a := chartAt (ChartModel d) p
        B i (c p) (gradient (F ∘ c.symm) (c p)) = B p (a p) (gradient (F ∘ a.symm) (a p))

/-- A function and the orthonormal components of its gradient, with the graph norm. -/
abbrev ManifoldPair (d : ℕ) (ν : Measure M) := WithLp 2 (Lp ℝ 2 ν × Lp (ChartModel d) 2 ν)

/-- Distributional gradient tested against a scalar bump times the metric
gradient of each coordinate. Both tests are extended by zero outside the chart. -/
def WeakGradientGraph (ν : Measure M) (m B : M → ChartModel d → ChartModel d →L[ℝ] ChartModel d)
    (ρ : M → ChartModel d → ℝ) : Set (ManifoldPair d ν) :=
  {p | ∀ i : M,
    let c := chartAt (ChartModel d) i
    ∀ j : Fin d, ∀ f : ChartModel d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ c.target →
    let e := fun k : Fin d => (EuclideanSpace.single k 1 : ChartModel d)
    let a := fun y => (m i y).inverse (e j)
    let div := fun x => ((∑ k, fderiv ℝ (fun y => ρ i y * a y k) x (e k)) / ρ i x) * f x +
      ∑ k, a x k * fderiv ℝ f x (e k)
    ∃ (w : Lp (ChartModel d) 2 ν) (z : Lp ℝ 2 ν),
      ⇑w =ᵐ[ν] c.source.indicator (fun q => f (c q) • B i (c q) (e j)) ∧
      ⇑z =ᵐ[ν] c.source.indicator (div ∘ c) ∧ ⟪p.ofLp.2,w⟫ = -⟪p.ofLp.1,z⟫}

/-- The Neumann space is the full weak graph. For Dirichlet take the closure
of its compactly supported smooth functions in the same norm. -/
def ManifoldForm (ν : Measure M) (m B : M → ChartModel d → ChartModel d →L[ℝ] ChartModel d)
    (ρ : M → ChartModel d → ℝ) (dirichlet : Bool) : Set (ManifoldPair d ν) :=
  let W := WeakGradientGraph ν m B ρ
  if dirichlet then closure {p ∈ W | ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, ChartModel d) 𝓘(ℝ, ℝ) ∞ F ∧
    HasCompactSupport F ∧ F =ᵐ[ν] p.ofLp.1} else W

/-- The exact variational graph of the nonnegative Laplace operator. -/
def ManifoldLaplacian {ν : Measure M} (S : Set (ManifoldPair d ν))
    (A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν) : Prop :=
  ∀ x f, (x,f) ∈ A.graph ↔ ∃ u ∈ S, u.ofLp.1 = x ∧
    ∀ v ∈ S, ⟪u.ofLp.2,v.ofLp.2⟫ = ⟪f,v.ofLp.1⟫

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set Bundle
open scoped ContDiff Manifold RealInnerProductSpace
universe uChart
variable {d : ℕ} {M : Type uChart} [TopologicalSpace M] [ChartedSpace (ChartModel d) M]
  [IsManifold 𝓘(ℝ, ChartModel d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ChartModel d) ∞ (ChartModel d)
    (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- A smooth space-time solution. The strain is the squared tangent-gradient
integral, and the Laplacian is given in divergence form in every chart. -/
def ManifoldClassical {ν : Measure M} (m : M → ChartModel d → ChartModel d →L[ℝ] ChartModel d)
    (ρ : M → ChartModel d → ℝ) (T : ℝ) (P Q L D : ℝ → Lp ℝ 2 ν) : Prop :=
  let J := Ico 0 T
  let smooth := fun f : ℝ × M → ℝ =>
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ChartModel d)) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ univ)
  ∃ (A : ℝ → Lp ℝ 2 ν) (F V Z W : ℝ × M → ℝ), smooth F ∧ smooth V ∧ smooth Z ∧ smooth W ∧
  ∀ t ∈ J,
    let f := fun p => F (t,p)
    HasDerivWithinAt P (Q t) J t ∧ HasDerivWithinAt Q (A t) J t ∧
    (fun p => Z (t,p)) =ᵐ[ν] A t ∧ f =ᵐ[ν] P t ∧ (fun p => V (t,p)) =ᵐ[ν] Q t ∧ (fun p => W (t,p)) =ᵐ[ν] D t ∧
    (∀ p, HasDerivWithinAt (fun s => F (s,p)) (V (t,p)) J t ∧
      HasDerivWithinAt (fun s => V (s,p)) (Z (t,p)) J t) ∧
    (∃ g : ∀ p : M, TangentSpace 𝓘(ℝ, ChartModel d) p,
      (∀ p v, ⟪g p,v⟫ = (mfderiv 𝓘(ℝ, ChartModel d) 𝓘(ℝ, ℝ) f p v : ℝ)) ∧
      Integrable (fun p => ‖g p‖^2) ν ∧ ‖L t‖^2 = ∫ p, ‖g p‖^2 ∂ν) ∧
    ∀ i : M,
      let c := chartAt (ChartModel d) i
      ∀ p ∈ c.source, Z (t,p) + 2 * W (t,p) = (1 + ‖L t‖^2) *
        ((∑ j, fderiv ℝ (fun y => ρ i y * (m i y).inverse (gradient (f ∘ c.symm) y) j)
          (c p) (EuclideanSpace.single j 1)) / ρ i (c p))

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory
universe uFractional

/-- One pair works for every supercritical order and every radius, including
all orders above one at zero damping. This applies to either Laplace realization. -/
theorem operator_power_domains {H : Type uFractional} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (ha : IsSelfAdjoint A) (hn : Nonnegative A) (hc : SpectralCover A)
    {δ σ ε : ℝ} (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hε : 0 < ε) :
    let γ := fun x : ℝ => δ * x ^ (2*σ)
    ∃ φ, Weight φ ∧ OperatorBreakdown.{uFractional,uFractional} A γ φ ε ∧
    ∀ (Y : Type uFractional) [MeasurableSpace Y] (ν : Measure Y) (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν)
      (ξ : Y → ℝ), Represents A U ξ → ∀ T P Q L D, OperatorCoordinates U ξ γ φ T P Q L D →
      ∀ s > (if δ = 0 then 1 else 1/(1-2*σ)), ∀ r > (0 : ℝ), ∀ x, x = P 0 ∨ x = Q 0 →
        MemLp (fun y => Real.exp (r * ξ y ^ (1/s)) • U x y) 2 ν := by sorry

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set Bundle
open scoped ContDiff Manifold RealInnerProductSpace
universe uGeom vGeom
variable {d : ℕ} {M : Type uGeom} [TopologicalSpace M] [ChartedSpace (ChartModel d) M]
  [IsManifold 𝓘(ℝ, ChartModel d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ChartModel d) ∞ (ChartModel d)
    (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Both variational Laplacians on any nonempty positive-dimensional Riemannian
manifold satisfy the operator threshold. The same curves solve the physical
equation smoothly, even when the metric is incomplete. -/
theorem manifold_operators [Nonempty M] (hd : 0 < d) :
    ∃ (ν : Measure M) (m B : M → ChartModel d → ChartModel d →L[ℝ] ChartModel d)
      (ρ : M → ChartModel d → ℝ), MetricCharts ν m B ρ ∧
      ν.IsOpenPosMeasure ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ dirichlet : Bool, ∃ A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν,
        ManifoldLaplacian (ManifoldForm ν m B ρ dirichlet) A ∧
        IsSelfAdjoint A ∧ Nonnegative A ∧ SpectralCover A ∧
        (∀ γ φ, DampingProfile γ → Weight φ → ∀ ε > (0:ℝ),
          (OperatorBreakdown.{uGeom,vGeom} A γ φ ε ↔ criterion γ φ < ⊤)) ∧
        (∀ φ, Weight φ → (OperatorBreakdown.{uGeom,vGeom} A (fun _ => 0) φ 0 ↔
          (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤)) ∧
        ∀ (Y : Type uGeom) [MeasurableSpace Y] (μ : Measure Y)
          (U : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ) (ξ : Y → ℝ), Represents A U ξ →
          ∀ γ φ T P Q L D, OperatorCoordinates U ξ γ φ T P Q L D →
            ManifoldClassical m ρ T P Q L D := by sorry

end Kirchhoff.Registration
