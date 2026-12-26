module

public import Damping.Carleman
public import Damping.GlobalResults
public import Unified.JoinThreshold
public import Unified.ZeroDomain
public import Unified.ZeroEnergy
public import Weights.GlobalSine
public import Damping.CyclicIntrinsic
public import Damping.DichotomyIndependent
public import Damping.FrictionSharpEndpoint
public import Damping.GlobalGraph
public import Damping.GlobalUniform
public import Damping.PowersOperatorData
public import Damping.PowersSharpResults
public import Damping.SineTerminal
public import Damping.SpectralCommon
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
public import Unified.Criterion
public import Unified.JoinManifolds
public import Unified.JoinOperator
public import Unified.JoinString
public import Weights.BoundaryChartDefining
public import Weights.BoundaryRegularModelPDE
public import Weights.BoundaryRegularModelPowerLaw
public import Weights.GlobalLimitSmoothDC

@[expose] public section

/-!
# Spectral weights and damping in the Kirchhoff equation

The mathematical statements and definitions appear in the order of the
independent specification. The connecting lemmas transfer results from the
spectral and geometric constructions.
-/

/-! ## Integral criterion -/

noncomputable section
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

end

/-! ## Spectral representation and solution concept -/

noncomputable section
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

end

noncomputable section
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

end

noncomputable section
namespace Kirchhoff.Registration

open MeasureTheory Set

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ}
    {J : Set ℝ} {m : ℝ → ℝ}

theorem isSolution_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E} :
    IsSolution ν ω g m J a u₀ v₀ u v ↔ Damping.Local.IsSolution ν ω g m J a u₀ v₀ u v := by
  constructor
  · rintro ⟨ht,hd,hc,he⟩
    refine ⟨ht,?_,hc,?_⟩
    · intro t h
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hd t h
      exact ⟨h₁,h₂,h₃,h₄⟩
    · filter_upwards [he] with y hy
      exact ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2⟩
  intro h
  refine ⟨h.start,?_,h.cont,?_⟩
  · intro t ht
    have hd := h.domain t ht
    exact ⟨hd.measU,hd.measV,hd.disp,hd.weighted⟩
  · filter_upwards [h.modes] with y hy
    exact ⟨hy.initialU,hy.initialV,hy.du,hy.dv⟩

universe v k u
variable {𝕜 : Type k} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {p q : H} {P Q : ℝ → H}

theorem evolution_iff :
    Evolution U ω g m J p q P Q ↔ Damping.Spectral.Evolution U ω g m J p q P Q := by
  constructor
  · rintro ⟨hp,hq,hP,hQ,hd,hg,f,h,hsol,hcoord⟩
    exact ⟨⟨hp,hq⟩,⟨hP,hQ⟩,hd,hg,f,h,isSolution_iff.mp hsol,hcoord⟩
  intro h
  obtain ⟨f,w,hsol,hcoord⟩ := h.modal
  exact ⟨h.initial.1,h.initial.2,h.cont.1,h.cont.2,h.derivative,h.graphs,
    f,w,isSolution_iff.mpr hsol,hcoord⟩

theorem uniqueEvolution_iff :
    UniqueEvolution U ω g m p q P Q ↔ Damping.Spectral.UniqueEvolution U ω g m p q P Q := by
  simp only [UniqueEvolution,Damping.Spectral.UniqueEvolution,evolution_iff]

theorem globalCurves_of_models {A : H →ₗ.[𝕜] H} {γ : ℝ → ℝ}
    {Z : Type u} [MeasurableSpace Z] {μ : Measure Z}
    {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ} {ξ : Z → ℝ}
    (hV : Damping.Spectral.Represents A V ξ)
    (hs : Damping.Spectral.UniqueEvolution V ξ (γ ∘ ξ) m p q P Q)
    (hall : ∀ (Z : Type v) [MeasurableSpace Z] (μ : Measure Z)
      (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ) (ξ : Z → ℝ), Damping.Spectral.Represents A V ξ →
        Damping.Spectral.UniqueEvolution V ξ (γ ∘ ξ) m p q P Q) :
    GlobalCurves.{v,k,u} A γ m p q P Q := by
  refine ⟨⟨Z,_,μ,V,ξ,hV,uniqueEvolution_iff.mpr hs⟩,?_⟩
  intro W inst ρ U ω hU
  exact uniqueEvolution_iff.mpr (hall W ρ U ω hU)

end Kirchhoff.Registration

end

/-! ## Global existence and uniqueness -/

noncomputable section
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
    ∃ P Q : ℝ → H, GlobalCurves.{vGlobal,kGlobal,uGlobal} A γ m p q P Q := by
  obtain ⟨r,hr,hdata⟩ := hdata
  obtain ⟨s,μ,_,U,ω,hU⟩ := Damping.Spectral.exists_representation hA hn
  have hD := hdata _ (Damping.DirectSum.measure μ) U ω hU
  change (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x^3)
    ∂Damping.Spectral.scalarMeasure U ω p) +
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x)
    ∂Damping.Spectral.scalarMeasure U ω q) < ⊤ at hD
  rw [← hU.intrinsicMeasure_eq hA hn p, ← hU.intrinsicMeasure_eq hA hn q] at hD
  obtain ⟨P,Q,⟨_,_,_,V,ξ,hV,_,hPQ⟩,hall⟩ :=
    Damping.Spectral.dichotomy_positive_independent hA hn hγ hφ hdiv hm ⟨r,hr,hD⟩
  refine ⟨P,Q,globalCurves_of_models hV ⟨hPQ,?_⟩ hall⟩
  intro J hJ R S hRS t ht ht₀
  have hmon : Monotone (fun r : Ici (0 : ℝ) => γ r) :=
    fun x y hxy => hγ.1 x.property y.property hxy
  exact hPQ.independent hRS hV hV hA hn hmon.measurable hγ.2.1 hm ordConnected_Ici hJ ht₀ ht ht₀
end Kirchhoff.Registration

end

noncomputable section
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
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x) ∂scalarMeasure U ω q) < ⊤ := by
  obtain ⟨s,τ,_,V,ξ,hV⟩ := Damping.Spectral.exists_representation hA hn
  refine ⟨⟨_,_,_,V,ξ,hV⟩,?_⟩
  intro Y inst ν U ω hU φ p q
  constructor
  · intro h
    have e (x : H) : scalarMeasure U ω x = scalarMeasure V ξ x :=
      Damping.Spectral.Represents.scalarMeasure_eq hU hV hA hn x
    rw [e p,e q]
    exact h _ _ V ξ hV
  intro h Z inst μ W w hW
  have e (x : H) : scalarMeasure W w x = scalarMeasure U ω x :=
    Damping.Spectral.Represents.scalarMeasure_eq hW hU hA hn x
  rw [e p,e q]
  exact h
end Kirchhoff.Registration

end

noncomputable section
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
          C * Real.exp (-κ * γ (ξ y) * t) * (‖ξ y • V p y‖^2 + ‖V q y‖^2)) := by
  obtain ⟨κ,hκ,hglobal⟩ := Damping.Spectral.stieltjes_global_uniform.{kOsc,uOsc,vOsc} hμ hG
  refine ⟨κ,hκ,?_⟩
  intro 𝕜 H instK instN instI instC A hA hn γ ρ φ m p q hγ hg hgG hρ hcρ hdom hφ hcφ
    hdiv hm hmm hdata
  obtain ⟨s,τ,_,W,w,hW⟩ := Damping.Spectral.exists_representation hA hn
  have hD := hdata _ (Damping.DirectSum.measure τ) W w hW
  change (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x^3)
    ∂Damping.Spectral.scalarMeasure W w p) +
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x)
    ∂Damping.Spectral.scalarMeasure W w q) < ⊤ at hD
  rw [← hW.intrinsicMeasure_eq hA hn p, ← hW.intrinsicMeasure_eq hA hn q] at hD
  obtain ⟨P,Q,⟨_,_,_,U,ω,hU,hs⟩,ha,hdec⟩ := hglobal 𝕜 H A hA hn γ ρ φ m p q
    hγ hg hgG hρ hcρ hdom hφ hcφ hdiv hm hmm hD
  refine ⟨P,Q,globalCurves_of_models hU hs ha,?_⟩
  intro hgap hfloor
  obtain ⟨C,hC,h⟩ := hdec hgap hfloor
  refine ⟨C,hC,?_⟩
  intro Y inst ν V ξ hV u v huv
  exact h Y ν V ξ hV u v (isSolution_iff.mp huv)

end Kirchhoff.Registration

end

/-! ## The Dirichlet string -/

noncomputable section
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

end

noncomputable section
namespace Kirchhoff.Registration
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {u : ℝ → ℝ → ℝ} {γ φ f g : ℝ → ℝ} {T c : ℝ}

theorem ofStringClassical (h : Damping.String.Classical γ u T f g) :
    StringClassical γ u T f g := by
  refine ⟨h.smooth,h.initial,?_⟩
  intro t ht
  exact ⟨(h.boundary t ht).1,(h.boundary t ht).2,(h.integrable t ht).1,
    (h.integrable t ht).2,
    fun x hx => ⟨(h.time t ht x hx).1,(h.time t ht x hx).2,h.damping t ht x hx⟩,
    fun x hx => ⟨(h.space t ht x hx).1,(h.space t ht x hx).2,h.equation t ht x hx⟩⟩

theorem stringClassical_zero_iff :
    StringClassical (fun _ => 0) u T f g ↔ Kirchhoff.SmoothSolution u T f g := by
  constructor
  · rintro ⟨hs,hi,h⟩
    refine ⟨hs,hi,?_,?_,?_,?_,?_⟩
    · intro t ht
      exact ⟨(h t ht).1,(h t ht).2.1⟩
    · intro t ht x hx
      obtain ⟨h₁,h₂,_⟩ := (h t ht).2.2.2.2.1 x hx
      exact ⟨h₁,h₂⟩
    · intro t ht x hx
      obtain ⟨h₁,h₂,_⟩ := (h t ht).2.2.2.2.2 x hx
      exact ⟨h₁,h₂⟩
    · intro t ht
      exact ⟨(h t ht).2.2.1,(h t ht).2.2.2.1⟩
    · intro t ht x hx
      simpa only [stringMultiplier, zero_mul, tsum_zero, mul_zero, add_zero,
        timeDerivative, acceleration, velocity, stringStrain, Kirchhoff.strain, laplacian] using
        ((h t ht).2.2.2.2.2 x hx).2.2
  · intro h
    refine ⟨h.smooth,h.initial,?_⟩
    intro t ht
    refine ⟨(h.boundary t ht).1,(h.boundary t ht).2,(h.integrable t ht).1,
      (h.integrable t ht).2,?_,?_⟩
    · intro x hx
      refine ⟨(h.time t ht x hx).1,(h.time t ht x hx).2,?_⟩
      simp only [stringMultiplier, zero_mul, tsum_zero]
      exact hasSum_zero
    · intro x hx
      refine ⟨(h.space t ht x hx).1,(h.space t ht x hx).2,?_⟩
      simpa only [stringMultiplier, zero_mul, tsum_zero, mul_zero, add_zero,
        timeDerivative, acceleration, velocity, stringStrain, Kirchhoff.strain, laplacian] using
        h.equation t ht x hx

theorem stringBlowup_iff :
    StringBlowup u T ↔
      (∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → InDomain q (u t) ∧ InDomain q (velocity u t)) ∧
      NoStrongTrace u T ∧ ∀ σ : ℝ, 0 < σ →
        Tendsto (fun t => normSq (1/2+σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop :=
  Iff.rfl

theorem ofPhysicalSingularity (h : Damping.String.PhysicalSingularity γ φ T c u) :
    StringClassical γ u T (u 0) (timeDerivative u 0) ∧ StringBlowup u T := by
  exact ⟨ofStringClassical h.equation, stringBlowup_iff.mpr
    ⟨fun t ht q _ => h.domains t ht q,h.noTrace,h.blowup⟩⟩

end Kirchhoff.Registration

end

/-! ## Finite-time blow-up and the undamped threshold -/

noncomputable section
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

open Threshold.Zero in
private theorem stringModes_iff {γ f g : ℝ → ℝ} {J : Set ℝ} {u v : ℝ → ℕ → ℝ} :
    StringModes γ J f g u v ↔ Damping.String.Solves γ J (data f) (data g) u v := by
  let a (h : ℝ → ℝ) (n : ℕ) : ℝ := Nat.casesOn n (0 : ℝ) (sineCoeff h)
  have he (h : ℝ → ℝ) : a h = data h := by
    funext n
    cases n <;> rfl
  change IsSolution Measure.count (fun n : ℕ => (n : ℝ)) (fun n : ℕ => γ n)
    (fun x => 1+x) J 0 (a f) (a g) u v ↔ _
  rw [he,he,isSolution_iff]
  exact ⟨fun h => ⟨rfl,rfl,h⟩,fun h => h.2.2⟩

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
          sineCoeff (timeDerivative u t) n ^ 2) := by
  have hf : Damping.Converges γ φ := (Damping.Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hfin
  obtain ⟨Q,S,hS,hT,hL⟩ := Damping.short_strong_string hγ hφ hf hτ hε
  have h := hS.physical
  rw [show ((1001/2000:ℝ)/2)/(1/2000) = 1001/2 by norm_num] at h
  obtain ⟨hclass,hbl⟩ := ofPhysicalSingularity h
  refine ⟨S.time,⟨h.time_pos,hT⟩,S.field 0,velocity S.field 0,S.field,
    h.data,hclass,hbl,?_,
    ⟨Damping.String.unweight S.displacement,Damping.String.slots S.speed,?_,
      fun _ hmem => S.solves.coefficients S.normalized.rapidX.div_freq S.normalized.rapidV hmem⟩,
    ?_,h.smoothDamping,?_,h.lifetime.1,hL,?_,h.escape⟩
  · change doubledEnergy S.field 0 = _
    rw [S.energy_initial]
    norm_num
  · apply stringModes_iff.mpr
    rw [S.data_initial.1,S.data_initial.2]
    exact S.solves
  · rintro J hJ htm ⟨a,b,hs⟩
    exact S.no_continuation (fun n => hγ.2.1 n (Nat.cast_nonneg _)) J hJ htm
      ⟨a,b,stringModes_iff.mp hs⟩
  · intro t ht
    obtain ⟨hs,hi,he,hd,hb⟩ := h.loss t ht
    refine ⟨?_,?_,hi,hd,hb⟩
    · intro x _
      obtain ⟨G,hG,hg⟩ := Damping.String.damping_bound_of_regular hγ
      have hpos (n : ℕ) := hγ.2.1 (freq n) (freq_pos n).le
      have hm := (Damping.String.rapid_damping (γ := fun r => Real.sqrt (γ r))
        S.normalized.rapidV (add_nonneg zero_le_one hG)
        (Damping.String.sqrt_damping_bound hg hpos)).summable ht
      have hv : sineCoeff (timeDerivative S.field t) = S.speed t :=
        funext fun n => (S.coefficients ht n).2
      unfold stringMultiplier
      rw [hv]
      exact (summable_sineSeries hm x).hasSum
    · change HasSum _ (Damping.String.spatialPower γ S.field t)
      rw [he]
      exact hs.hasSum
  · obtain ⟨L,_,hp,hl,he⟩ := h.lifetime.2
    exact ⟨L,hp,hl,he⟩

/-- At zero damping the test reduces to the undamped weight integral. -/
theorem criterionZero (φ : ℝ → ℝ) :
    criterion (fun _ => 0) φ = ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2) := by
  exact Threshold.zero_formula

/-- Exact undamped threshold for blow-up with conservation and no strong energy trace. -/
theorem undampedStringBlowup {φ : ℝ → ℝ} (hφ : Weight φ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤ ↔
      ∃ T > 0, ∃ f g u, AllStringData φ f g ∧ StringClassical (fun _ => 0) u T f g ∧
        (∀ t ∈ Ico 0 T, stringEnergy u t = stringEnergy u 0) ∧ StringBlowup u T := by
  have hw : Weights.IsWeight φ := ⟨hφ.2,hφ.1⟩
  refine (Threshold.zero_finite_iff hw).trans ((Weights.breakdown_iff_finite hw).symm.trans ?_)
  constructor
  · rintro ⟨T,f,g,u,hT,ha,hu,hd,he,hn,hb⟩
    exact ⟨T,hT,f,g,u,ha,stringClassical_zero_iff.mpr hu,he,stringBlowup_iff.mpr ⟨hd,hn,hb⟩⟩
  · rintro ⟨T,hT,f,g,u,ha,hu,he,h⟩
    obtain ⟨hd,hn,hb⟩ := stringBlowup_iff.mp h
    exact ⟨T,f,g,u,hT,ha,stringClassical_zero_iff.mp hu,hd,he,hn,hb⟩
end Kirchhoff.Registration

end

noncomputable section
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
      ∀ f g, (∃ r > 0, StringInitialEnergy φ r f g) → GlobalString f g := by
  have hw : Weights.IsWeight φ := ⟨hφ.2,hφ.1⟩
  exact (Threshold.zero_top_iff hw).trans (Weights.global_iff_divergent hw).symm
end Kirchhoff.Registration

end

/-! ## Odd periodic Denjoy–Carleman classes -/

noncomputable section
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

end

noncomputable section

private theorem Kirchhoff.Registration.CarlemanSequence.toSequence {M : ℕ → ℝ}
    (h : Kirchhoff.Registration.CarlemanSequence M) : Kirchhoff.Weights.DCSequence M :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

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
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (associatedLog M (x/B) / x^2)) = ⊤) := by
  have hm := h.toSequence
  exact ⟨hm.quasiAnalytic_iff_full_line, hm.quasiAnalytic_iff_not_summable,
    fun B hB => hm.quasiAnalytic_iff_psi_div_top (B := B) hB⟩
/-- Quasi-analyticity characterizes global strong solvability for all Roumieu pairs. -/
theorem roumieuGlobalThreshold (h : CarlemanSequence M) :
    QuasiAnalytic M ↔ ∀ f g, Roumieu M f → Roumieu M g → GlobalString f g := by
  exact Weights.dc_global_iff h.toSequence
/-- One smooth undamped trajectory realizes the prescribed data on every finite strip. -/
theorem roumieuGlobalSmooth (h : CarlemanSequence M) (hq : QuasiAnalytic M)
    {f g : ℝ → ℝ} (hf : Roumieu M f) (hg : Roumieu M g) :
    ∃ u, (∀ T > 0, StringClassical (fun _ => 0) u T f g) ∧
      (∀ t ≥ 0, ∀ q : ℝ, StringDomain q (u t) ∧ StringDomain q (timeDerivative u t)) ∧
      ∀ t ≥ 0, stringEnergy u t = stringEnergy u 0 := by
  obtain ⟨u,hu,hd,he⟩ := Weights.dc_global_smooth h.toSequence hq hf hg
  exact ⟨u,fun T ht => stringClassical_zero_iff.mpr (hu T ht),hd,he⟩
/-- One singular Beurling pair works for all radii of a common dominating weight. -/
theorem beurlingBlowup (h : CarlemanSequence M) :
    ¬ QuasiAnalytic M ↔ ∃ T f g u, 0 < T ∧ Beurling M f ∧ Beurling M g ∧
      StringClassical (fun _ => 0) u T f g ∧ StringBlowup u T ∧ ¬ GlobalString f g ∧
      (∀ t ∈ Ico 0 T, stringEnergy u t = stringEnergy u 0) ∧
      ∃ φ, Weight φ ∧ (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤ ∧
        AllStringData φ f g ∧ ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, ∀ x ≥ 1,
          associatedLog M ((k : ℝ) * x) ≤ φ x + D := by
  have hm := h.toSequence
  constructor
  · intro hn
    have hs := not_not.mp (mt hm.quasiAnalytic_iff_not_summable.mpr hn)
    obtain ⟨φ,hp,hmφ,hi,hdom⟩ := Weights.dc_diagonal hm hs
    have hw : Weights.IsWeight φ := ⟨hp,hmφ⟩
    obtain ⟨T,f,g,u,hT,hd,hu,hq,he,htr,hbl⟩ := Weights.finite_direction φ hw hi
    obtain ⟨hf,hg⟩ := Weights.dc_beurling_of_allData hm hT hu hd hdom
    exact ⟨T,f,g,u,hT,hf,hg,stringClassical_zero_iff.mpr hu,
      stringBlowup_iff.mpr ⟨hq,htr,hbl⟩,
      Weights.no_global_of_noStrongTrace hT hu (hq 0 ⟨le_rfl,hT⟩) htr,he,
      φ,⟨hmφ,hp⟩,(Threshold.zero_finite_iff hw).mpr hi,hd,hdom⟩
  · rintro ⟨T,f,g,u,hT,hf,hg,hu,hb,_⟩
    exact (Weights.dc_breakdown_iff hm).mp
      ⟨T,f,g,u,hT,hf,hg,stringClassical_zero_iff.mp hu,stringBlowup_iff.mp hb⟩
end Kirchhoff.Registration

end

/-! ## Power damping and the Gevrey threshold -/

noncomputable section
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

end

noncomputable section
namespace Kirchhoff.Registration
open Set MeasureTheory Threshold.Zero

private theorem globalDampedString_of_dirichlet {γ f g : ℝ → ℝ}
    (h : Damping.Powers.DirichletSolution γ f g) : GlobalDampedString γ f g := by
  obtain ⟨u,v,h,hf,hg⟩ := h
  obtain ⟨hs,hcl,_,_,_,ht⟩ := h
  refine ⟨Damping.String.wave u,u,v,stringModes_iff.mpr hs,?_,hf,hg,?_,
    fun t hm q _ => (ht t hm).2.1 q⟩
  · intro t hm n
    obtain ⟨he,_,_,_,_,_,hc,_⟩ := ht t hm
    change coeff (Damping.String.wave u t) n = _ ∧ coeff (velocity (Damping.String.wave u) t) n = _
    rw [he]
    exact hc n
  · intro T hT
    have h := ofStringClassical (hcl T hT)
    exact ⟨h.1,fun _ _ => ⟨rfl,rfl⟩,h.2.2⟩

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open Set MeasureTheory
universe vPowers kPowers uPowers

/-- The integral classifies global solvability of every weighted Dirichlet datum.
The single-radius hypothesis has powers three and one. -/
theorem dampedStringThreshold {γ φ : ℝ → ℝ} (hγ : DampingProfile γ) (hφ : Weight φ) :
    criterion γ φ = ⊤ ↔ ∀ f g, (∃ r > 0, StringInitialEnergy φ r f g) →
      ∃ a b, StringModes γ (Ici 0) f g a b := by
  have hw : Weights.IsWeight φ := ⟨hφ.2,hφ.1⟩
  refine (Threshold.all_string_data hγ hw).symm.trans ?_
  constructor
  · rintro hall f g ⟨r,hr,he⟩
    have hi : Weights.InitialEnergy φ r f g := he
    have hm := hi.weighted.moment hw hr
    have hd : Damping.Local.InDomain Measure.count (fun n : ℕ => (n : ℝ))
        (Threshold.Zero.data f) (Threshold.Zero.data g) := by
      rw [Threshold.Zero.domain_iff]
      constructor
      · apply (summable_nat_add_iff 1).mp
        refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hm
        rw [Nat.cast_succ,Threshold.Zero.data_succ]
        change freq n ^ 3 * coeff f n ^ 2 ≤ _
        calc
          _ = freq n * (freq n * coeff f n) ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (freq_pos n).le
      · apply (summable_nat_add_iff 1).mp
        refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hm
        rw [Nat.cast_succ,Threshold.Zero.data_succ]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (freq_pos n).le
    obtain ⟨a,b,hs⟩ := hall _ _ rfl rfl hd ⟨r,hr,(Threshold.Zero.initialEnergy_iff.mp hi).2.2⟩
    exact ⟨a,b,stringModes_iff.mpr hs⟩
  · rintro hall p q hp hq hd ⟨r,hr,hw'⟩
    obtain ⟨f,g,hf,hg,rfl,rfl⟩ := Threshold.Zero.domain_data hp hq hd
    obtain ⟨a,b,hs⟩ := hall f g ⟨r,hr,Threshold.Zero.initialEnergy_iff.mpr ⟨hf,hg,hw'⟩⟩
    exact ⟨a,b,stringModes_iff.mp hs⟩

/-- The derivative-class dichotomy persists under bounded admissible damping. -/
theorem boundedCarleman {γ : ℝ → ℝ} {M : ℕ → ℝ} {G : ℝ}
    (hM : CarlemanSequence M) (hγ : DampingProfile γ) (hb : ∀ x ≥ 1, γ x ≤ G) :
    (QuasiAnalytic M → ∀ f g, Roumieu M f → Roumieu M g → GlobalDampedString γ f g) ∧
    (¬ QuasiAnalytic M → ∀ τ > (0 : ℝ), ∃ T ∈ Ioo 0 τ, ∃ f g w,
      Beurling M f ∧ Beurling M g ∧ StringClassical γ w T f g ∧ StringBlowup w T ∧
      ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ¬ ∃ u v, StringModes γ J f g u v) := by
  have hs := hM.toSequence
  refine ⟨fun hq f g hf hg => globalDampedString_of_dirichlet
    (Damping.Carleman.dirichletSolution hs hγ hb hq hf hg),?_⟩
  intro hn τ hτ
  obtain ⟨T,w,ht,hf,hg,hc,hd,hn',hbl,_,_,_,hbad⟩ :=
    Damping.Carleman.breakdown hs hγ hb hn hτ zero_lt_one
  refine ⟨T,ht,w 0,velocity w 0,w,hf,hg,ofStringClassical hc,
    stringBlowup_iff.mpr ⟨fun t ht q _ => hd t ht q,hn',hbl⟩,?_⟩
  rintro J hJ hT ⟨u,v,h⟩
  exact hbad J hJ hT ⟨u,v,stringModes_iff.mp h⟩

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
    ∃ P Q : ℝ → H, GlobalCurves.{vPowers,kPowers,uPowers} A (powerDamping δ σ) m p q P Q := by
  obtain ⟨_,_,_,U,ω,hU⟩ := Damping.Spectral.exists_representation hA hn
  rcases hdata _ _ U ω hU with ⟨hlo,hp,hq⟩ | ⟨hlt,s,hs,hsc,hd⟩
  · obtain ⟨hp',hq'⟩ := (hU.localDomain_iff_intrinsic hA hn p q).mp
      (hU.domain_iff.mpr ⟨hp,hq⟩)
    obtain ⟨P,Q,⟨_,_,_,V,ξ,hV,he⟩,hall⟩ :=
      Damping.Spectral.global_power_independent.{vPowers} hA hn hδ hlo hle hm hp' hq'
    exact ⟨P,Q,globalCurves_of_models hV he (fun Y _ ν W η hW => (hall Y ν W η hW).2)⟩
  · have hp := (hU.gevrey_iff_intrinsic hA hn s p).mp (hd p (Or.inl rfl))
    have hq := (hU.gevrey_iff_intrinsic hA hn s q).mp (hd q (Or.inr rfl))
    obtain ⟨P,Q,⟨_,_,_,V,ξ,hV,he⟩,hall⟩ :=
      Damping.Spectral.global_power_gevrey_independent.{vPowers} hA hn hδ hσ hlt hs hsc hm hp hq
    exact ⟨P,Q,globalCurves_of_models hV he (fun Y _ ν W η hW => (hall Y ν W η hW).2)⟩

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
      ∀ t > (0 : ℝ), ∀ a : ℝ, InPower U ω a (P t) ∧ InPower U ω a (Q t) := by
  have hu : Damping.Spectral.Represents A U ω := hU
  obtain ⟨hp',hq'⟩ := (hu.localDomain_iff_intrinsic hA hn p q).mp
    (hu.domain_iff.mpr ⟨hp,hq⟩)
  obtain ⟨P,Q,_,hall⟩ := Damping.Spectral.power_decay hA hn hgap hδ hσ hle hm hp' hq'
  obtain ⟨he,_,hs⟩ := hall Y ν U ω hu
  exact ⟨P,Q,uniqueEvolution_iff.mpr he,hs⟩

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
      4 * (∫ t in Ico 0 T, ∑' n, d t n) < ε := by
  obtain ⟨_,S,h,ht,he,_,hm,_⟩ := Damping.Powers.sharp_trajectory hδ hσ hlt hτ hε
  obtain ⟨hc,hb⟩ := ofPhysicalSingularity h.physical
  have hn := fun n : ℕ => Damping.Powers.power_nonneg hδ.le σ (Nat.cast_nonneg n)
  have hd : EqOn (Damping.String.spatialPower (Damping.Powers.power δ σ) S.field)
      (Damping.String.power (Damping.Powers.power δ σ) S.field) (Ico 0 S.time) :=
    fun t hmem => (h.physical.loss t hmem).2.2.1
  rw [setIntegral_congr_fun measurableSet_Ico hd] at he
  refine ⟨S.field 0,velocity S.field 0,S.time,S.field,⟨S.time_pos,ht⟩,rfl,rfl,hc,hb,
    ⟨Damping.String.unweight S.displacement,Damping.String.slots S.speed,?_,
      fun _ hmem => S.solves.coefficients S.normalized.rapidX.div_freq S.normalized.rapidV hmem⟩,
      ?_,hm,fun s hs r hr => ((hm s r
        ((zero_lt_one.trans_le (Damping.Powers.critical_range hσ hlt).1).trans hs) hr).mpr hs).components,
      fun t hmem => (h.physical.loss t hmem).1,
      h.physical.lifetime.1.congr_fun hd measurableSet_Ico,he⟩
  · apply stringModes_iff.mpr
    rw [S.data_initial.1,S.data_initial.2]
    exact S.solves
  · rintro J hJ hT ⟨u,v,hsol⟩
    exact S.no_continuation hn J hJ hT ⟨u,v,stringModes_iff.mp hsol⟩

/-- Uniqueness on the common forward interval uses only graph-continuous modes. -/
theorem stringModesUnique {γ f g : ℝ → ℝ} (hγ : ∀ n : ℕ, 0 ≤ γ n)
    {J K : Set ℝ} (hJ : J.OrdConnected) (hK : K.OrdConnected) {u v a b : ℝ → ℕ → ℝ}
    (hu : StringModes γ J f g u v) (ha : StringModes γ K f g a b) :
    ∀ t ∈ J ∩ K, 0 ≤ t → u t = a t ∧ v t = b t := by
  intro t ht ht₀
  have he := Measure.ae_count_iff.mp ((stringModes_iff.mp hu).2.2.unique (stringModes_iff.mp ha).2.2
    (measurable_of_countable _) (fun n => Nat.cast_nonneg n) hγ Damping.Powers.string_law.1
    zero_lt_one (fun _ hr => le_add_of_nonneg_right hr) hJ hK)
  exact ⟨funext fun n => (he n t ht ht₀).1,funext fun n => (he n t ht ht₀).2⟩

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
        GlobalDampedString γ f g) ↔ s ≤ 1/(1-2*σ)) := by
  have bad (hlt : σ < 1/4) := singularPowerDamping hδ hσ hlt one_pos one_pos
  refine ⟨⟨?_,?_⟩,fun hlt => ⟨fun _ hφ => Damping.Powers.integral_reduced hδ hσ hlt hφ,
    fun s hs => ⟨?_,?_⟩⟩⟩
  · intro hall
    by_contra! hlt
    obtain ⟨_,_,T,w,ht,rfl,rfl,_,hb,_,hno,_⟩ := bad hlt
    obtain ⟨_,u,v,hu,_⟩ := hall _ _ (fun q hq => hb.1 0 (left_mem_Ico.mpr ht.1) q hq.le)
    exact hno _ ordConnected_Ici ht.1.le ⟨u,v,hu⟩
  · intro hlo f g hd
    exact globalDampedString_of_dirichlet (Damping.Powers.smooth_dirichlet hδ hlo hle f g
      (fun q hq => (hd q hq).1) (fun q hq => (hd q hq).2))
  · intro hall
    by_contra! hsc
    obtain ⟨_,_,T,w,ht,rfl,rfl,_,hb,_,hno,hm,_⟩ := bad hlt
    have hd := hb.1 0 (left_mem_Ico.mpr ht.1) 0 le_rfl
    obtain ⟨_,u,v,hu,_⟩ := hall _ _ hd.1.1 hd.2.1 ⟨1,one_pos,(hm s 1 hs one_pos).mpr hsc⟩
    exact hno _ ordConnected_Ici ht.1.le ⟨u,v,hu⟩
  · intro hsc f g hf hg hm
    exact globalDampedString_of_dirichlet
      ((Damping.Powers.gevrey_dirichlet_iff hδ hσ hlt hs).mpr hsc f g hf hg hm)
end Kirchhoff.Registration

end

/-! ## Constant friction in the strong solution class -/

noncomputable section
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
      ∀ f g, (f,g) ∈ A.graph ↔ StringPowerGraph 1 f g := by
  refine ⟨Damping.Friction.string_separable,Damping.Friction.powerOperator 1,
    Damping.Friction.powerOperator_dense _,Damping.Friction.powerOperator_selfAdjoint _,
    Damping.Friction.powerOperator_positive zero_le_one,?_⟩
  intro f g
  rw [Damping.Friction.powerOperator_graph]
  change Dirichlet.Power 1 f g ↔ ∀ n, coeff g n = freq n ^ (2*(1:ℝ)) * coeff f n
  simp only [Dirichlet.Power,Dirichlet.Diagonal,sineBasis_repr]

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
      ¬ ∃ v, StrongFriction ε (Ici 0) x y v := by
  have hp (q : ℝ) (a b : StringHilbert) : StringPowerGraph q a b ↔ Dirichlet.Power q a b := by
    change (∀ n, coeff b n = freq n ^ (2*q) * coeff a n) ↔ _
    simp only [Dirichlet.Power,Dirichlet.Diagonal,sineBasis_repr]
  have hs (J : Set ℝ) (a b : StringHilbert) (v : ℝ → StringHilbert) :
      StrongFriction ε J a b v ↔ Damping.Friction.IsStrong ε J a b v := by
    simp only [StrongFriction,Damping.Friction.IsStrong,hp]
  obtain ⟨x,y,T,w,u,P,Q,hT,he,hpows,hcl,hu,hr,hPQ,hb,hn,_,hc,hg,_⟩ :=
    Damping.Friction.strong_friction_short hε zero_lt_one zero_lt_one
  refine ⟨x,y,T,u,P,Q,hT.1,?_,?_,(hs _ _ _ _).mpr hu,
    ⟨w,hcl.smooth,hr,hcl.boundary,fun t ht => (hcl.integrable t ht).1,hcl.equation⟩,
    ?_,?_,hb,?_,?_,?_⟩
  · simpa only [hp] using hpows
  · intro s hs' r hr'
    obtain ⟨⟨a,ha⟩,⟨b,hb'⟩⟩ := he s hs' r hr'
    refine ⟨a,b,fun n => ?_⟩
    have hn' := And.intro (ha n) (hb' n)
    simp only [sineBasis_repr] at hn'
    exact hn'
  · intro S _ hST v hv t ht
    have ht' : t ∈ Ico 0 T := ⟨ht.1,ht.2.trans_le hST⟩
    exact (hu.unique hε ((hs _ _ _ _).mp hv) ordConnected_Ico ordConnected_Ico
      (uniqueDiffOn_Ico 0 T) (uniqueDiffOn_Ico 0 S) t ⟨ht',ht⟩ ht.1).1
  · intro t ht
    obtain ⟨hP,hQ⟩ := hPQ t ht
    obtain ⟨hx,hy⟩ := hr t ht
    exact ⟨Lp.ext (hP.1.trans hx.symm),Lp.ext (hQ.1.trans hy.symm),
      fun q hq => ⟨(hp _ _ _).mpr (hP.2 q hq),(hp _ _ _).mpr (hQ.2 q hq)⟩⟩
  · simpa only [Dirichlet.HasGraphTrace,hp] using hn
  · simpa only [hs] using hc
  · simpa only [hs] using hg

end Kirchhoff.Registration

end

/-! ## Relatively dense spectra, including continuous spectra -/

noncomputable section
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

end

noncomputable section
namespace Kirchhoff.Registration
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →ₗ.[ℝ] H}

theorem SpectralCover.relativelyDense (h : SpectralCover A) :
    Weights.RelativelyDense (Weights.frequencySpectrum A) := by
  obtain ⟨C,hC,r₀,hr,h⟩ := h
  refine ⟨C,hC,r₀,hr,?_⟩
  intro r hr'
  obtain ⟨w,hw,hwr,hR⟩ := h r hr'
  refine ⟨w,⟨hw,?_⟩,hwr⟩
  rintro ⟨R,hb⟩
  exact hR ⟨R,hb.right,fun _ _ hx => hb.left hx⟩

theorem spectralCover_iff : SpectralCover A ↔
    Weights.RelativelyDense (Weights.frequencySpectrum A) := by
  refine ⟨SpectralCover.relativelyDense,?_⟩
  rintro ⟨C,hC,r₀,hr,h⟩
  refine ⟨C,hC,r₀,hr,?_⟩
  intro r hr'
  obtain ⟨w,⟨hw,hR⟩,hwr⟩ := h r hr'
  refine ⟨w,hw,hwr,?_⟩
  rintro ⟨R,hb,hl⟩
  exact hR ⟨R,hb,fun hx => hl _ _ hx⟩

variable [CompleteSpace H] {γ φ : ℝ → ℝ} {ε T : ℝ} {P Q L D : ℝ → H}
    {hA : IsSelfAdjoint A} {hn : Damping.Spectral.Nonnegative A}

private theorem operator_coordinates
    (h : Damping.Spectral.CommonOutcome hA hn γ φ ε T P Q L D)
    (hγ : DampingProfile γ) {Y : Type v} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ} (hU : Damping.Spectral.Represents A U ξ) :
    OperatorCoordinates U ξ γ φ T P Q L D := by
  obtain ⟨he,hb,_,hm,hu,hnx,_⟩ := h.in_model hU hγ
  have hμ (x : H) : scalarMeasure U ξ x =
      Weights.frequencyMeasure hA (Damping.Spectral.nonnegative_iff.mp hn) x :=
    (Weights.frequencyMeasure_eq_model hA (Damping.Spectral.nonnegative_iff.mp hn) hU x).symm
  unfold OperatorCoordinates
  dsimp only
  refine ⟨evolution_iff.mpr he.solution,?_,?_,?_,?_,?_,hb.2.2⟩
  · exact fun I hI X V hs => hu I hI X V (evolution_iff.mp hs)
  · rintro I hI hT ⟨X,V,hs⟩
    exact hnx I hI hT ⟨X,V,evolution_iff.mp hs⟩
  · intro t ht
    obtain ⟨hx,hd,hr⟩ := hm t ht
    refine ⟨hx,hd,?_,?_,?_,hr⟩
    · obtain ⟨hp,hq⟩ := h.high ht
      rw [Weights.frequencyProjection_eq_model hA (Damping.Spectral.nonnegative_iff.mp hn) hU,
        Damping.Spectral.fixed_iff_zero_off hU.1 measurableSet_Ici] at hp hq
      filter_upwards [hp,hq] with y hy hz hl
      exact ⟨hy (not_le.mpr hl),hz (not_le.mpr hl)⟩
    · intro B hB
      rw [hμ,hμ,hμ,hμ]
      exact h.same_null_sets hB ht
    · intro b
      rw [hμ,hμ]
      exact h.unbounded b ht
  · intro Θ hΘ q hq
    rw [hμ,hμ]
    exact h.data Θ hΘ q hq
  intro q hq
  obtain ⟨_,_,_,_,hpow⟩ := he.equations
  obtain ⟨X,V,hxv,hg⟩ := hpow q hq
  exact ⟨X,V,he.powers.1.1.prodMk hg.smooth.1,he.powers.2.1.prodMk hg.smooth.2,
    fun t ht => ⟨(hxv t ht).1,(hxv t ht).2,hg.derivative t ht⟩⟩

theorem breakdown_of_common
    (h : Damping.Spectral.CommonOutcome hA hn γ φ ε T P Q L D)
    (hγ : DampingProfile γ) : OperatorBreakdown.{u,v} A γ φ ε := by
  obtain ⟨R,Z,hr,hz,he⟩ := h.equation
  obtain ⟨hT,_,_,_,hp,hq,hd,_⟩ := h.intrinsic
  obtain ⟨e,hpos,hlim,htotal,_⟩ := h.retained
  refine ⟨T,hT,P,Q,L,D,R,Z,hp.1,hq.1,h.smooth,hd,hr,hz,he,
    h.balance.integrable,h.balance.total,?_,⟨e,hpos,hlim,htotal⟩,?_,h.noTrace,?_,?_⟩
  · exact fun t ht => ⟨h.balance.rate t ht,h.balance.derivative t ht,h.balance.balance t ht⟩
  · rintro rfl t ht
    exact h.conserved ht
  · obtain ⟨s,μ,_,U,hm,_⟩ := h.model
    exact ⟨_,_,_,U,_,hm.representation,operator_coordinates h hγ hm.representation⟩
  intro Y inst ν U ξ hU
  exact operator_coordinates h hγ (U := U) (ξ := ξ) hU

theorem OperatorBreakdown.finite (h : OperatorBreakdown.{u,v} A γ φ ε)
    (ha : IsSelfAdjoint A) (hp : Nonnegative A) (hγ : DampingProfile γ)
    (hφ : Weight φ) : criterion γ φ < ⊤ := by
  obtain ⟨T,hT,P,Q,L,D,R,Z,_,_,_,_,_,_,_,_,_,_,_,_,_,hm,_⟩ := h
  obtain ⟨Y,inst,ν,U,ξ,hU,hc⟩ := hm
  have hu : Damping.Spectral.Represents A U ξ := hU
  obtain ⟨_,_,hnx,_,hd,_⟩ := hc
  have h₁ := hd 1 one_pos 1 one_pos
  have h₃ := hd 1 one_pos (↑(3:ℕ)) (by norm_num)
  simp only [Real.rpow_one,Measure.restrict_add,lintegral_add_measure,ENNReal.add_lt_top] at h₁
  simp only [Real.rpow_natCast,Measure.restrict_add,lintegral_add_measure,ENNReal.add_lt_top] at h₃
  refine lt_top_iff_ne_top.mpr (fun hI => ?_)
  obtain ⟨X,V,hxv,_⟩ := hu.solvable_of_intrinsic_integral (p := P 0) (q := Q 0)
    ha hp hγ hφ hI Damping.Powers.string_law ⟨1,one_pos,by
      rw [hu.intrinsicMeasure_eq ha hp,hu.intrinsicMeasure_eq ha hp]
      exact ENNReal.add_lt_top.mpr ⟨h₃.1,h₁.2⟩⟩
  exact hnx (Ici 0) ordConnected_Ici hT.le ⟨X,V,evolution_iff.mpr hxv⟩

end Kirchhoff.Registration

end

noncomputable section
namespace Kirchhoff.Registration
open MeasureTheory Set
universe uRealOp vRealOp
variable {H : Type uRealOp} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {ε : ℝ}

/-- For each positive dissipation budget one smooth real solution works for every
exponent. The high spectrum may be purely continuous. -/
theorem operator_threshold (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hc : SpectralCover A) (hγ : DampingProfile γ) (hφ : Weight φ) (hε : 0 < ε) :
    OperatorBreakdown.{uRealOp,vRealOp} A γ φ ε ↔ criterion γ φ < ⊤ := by
  refine ⟨fun h => h.finite hA hn hγ hφ,?_⟩
  intro hI
  have h := Damping.Spectral.operator_blowup hA hn hc.relativelyDense hγ hφ hI ε hε
  obtain ⟨_,_,_,_,_,hw⟩ := h.common hγ
  exact breakdown_of_common hw hγ

/-- At zero damping the operator threshold reduces to the integral of φ/r²,
and the resulting solution conserves its energy. -/
theorem undamped_operator_threshold (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hc : SpectralCover A) (hφ : Weight φ) :
    OperatorBreakdown.{uRealOp,vRealOp} A (fun _ => 0) φ 0 ↔
    (∫⁻ r in Ici (1:ℝ), ENNReal.ofReal (φ r / r^2)) < ⊤ := by
  rw [← Threshold.zero_formula]
  refine ⟨fun h => h.finite hA hn Threshold.zero_regular hφ,?_⟩
  intro hI
  have h := Damping.Spectral.operator_blowup hA hn hc.relativelyDense
    Threshold.zero_regular hφ hI 1 one_pos
  obtain ⟨_,_,_,_,_,hw⟩ := h.zero_loss.common Threshold.zero_regular
  exact breakdown_of_common hw Threshold.zero_regular

end Kirchhoff.Registration

end

/-! ## Dirichlet and Neumann Laplacians on open sets -/

noncomputable section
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

end

noncomputable section
namespace Kirchhoff.Registration.EuclideanBridge
open Weights.Domains Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (RegionPoint d)}

def boundary (dirichlet : Bool) : Boundary :=
  if dirichlet then .dirichlet else .neumann

theorem tests_eq (Ω : Set (RegionPoint d)) :
    testGradients Ω = (testGraph Ω : Set (Pair Ω)) := by
  ext p
  constructor
  · rintro ⟨f,hf,hk,hi,hp,hg⟩
    let φ : Test Ω := ⟨f,hf,hk,hi⟩
    refine ⟨φ,(WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)⟩
    · exact Lp.ext (φ.val_ae.trans hp.symm)
    · exact PiLp.ext fun i => Lp.ext ((φ.grad_ae i).trans (hg i).symm)
  · rintro ⟨φ,rfl⟩
    exact ⟨φ.f,φ.smooth,φ.compact,φ.inside,φ.val_ae,φ.grad_ae⟩

theorem sobolev_eq (Ω : Set (RegionPoint d)) (dirichlet : Bool) :
    sobolevGraph Ω dirichlet = (gradientSpace Ω (boundary dirichlet) : Set (Pair Ω)) := by
  unfold sobolevGraph
  rw [tests_eq]
  cases dirichlet
  · change {p : Pair Ω | ∀ q ∈ (testGraph Ω : Set (Pair Ω)), ∀ i,
      ⟪p.snd i,q.fst⟫ = -⟪p.fst,q.snd i⟫} = (gradientSpace Ω .neumann : Set (Pair Ω))
    rw [gradientSpace_neumann]
    ext p
    constructor
    · exact fun h φ => h φ.pair ⟨φ,rfl⟩
    · rintro h _ ⟨φ,rfl⟩
      exact h φ
  · rfl

theorem variational (ho : IsOpen Ω) (dirichlet : Bool) :
    VariationalLaplacian Ω dirichlet (Weights.Domains.laplacian Ω (boundary dirichlet)) := by
  intro u f
  rw [laplacian_graph ho,sobolev_eq]
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p.val,p.property,hp,fun q hq => h ⟨q,hq⟩⟩
  · rintro ⟨p,hp,he,h⟩
    exact ⟨⟨p,hp⟩,he,fun q => h q.val q.property⟩

variable {dirichlet : Bool} {A : RegionL2 Ω →ₗ.[ℝ] RegionL2 Ω}
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {U : RegionL2 Ω ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
    {ξ : Y → ℝ} {γ φ : ℝ → ℝ} {T : ℝ} {P Q L D : ℝ → RegionL2 Ω}

theorem fields (ho : IsOpen Ω) (hA : VariationalLaplacian Ω dirichlet A)
    (hU : Represents A U ξ) (h : OperatorCoordinates U ξ γ φ T P Q L D) :
    ∃ (Z : ℝ → H Ω) (F V B W : ℝ × Space d → ℝ),
      (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t ∧
        (∫ x in Ω, gradSquare (fun z => F (t,z)) x) = ‖L t‖ ^ 2) ∧
      PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V B W ∧
      (Bornology.IsBounded Ω → SmoothBoundary Ω →
        ClassicalKirchhoff Ω (boundary dirichlet) (Ico 0 T) P Q Z D F V B W) := by
  have hu : Damping.Spectral.Represents (Weights.Domains.laplacian Ω (boundary dirichlet)) U ξ := by
    refine ⟨hU.1,hU.2.1,fun x f => ?_⟩
    exact ((variational ho dirichlet x f).trans (hA x f).symm).trans (hU.2.2 x f)
  obtain ⟨hs,_,_,hm,_,hp,_⟩ := h
  obtain ⟨_,_,hP,hQ,_⟩ := hp 0 le_rfl
  have hp' : Damping.Spectral.SmoothPowers U ξ (Ico 0 T) P := by
    refine ⟨hP.fst,fun q hq => ?_⟩
    obtain ⟨X,_,hx,_,hg⟩ := hp q hq
    exact ⟨X,hx.snd,fun t ht => (hg t ht).1⟩
  have hq' : Damping.Spectral.SmoothPowers U ξ (Ico 0 T) Q := by
    refine ⟨hQ.fst,fun q hq => ?_⟩
    obtain ⟨_,V,_,hv,hg⟩ := hp q hq
    exact ⟨V,hv.snd,fun t ht => (hg t ht).2.1⟩
  have he := (evolution_iff.mp hs).smooth_equations hu hp' hq'
  obtain ⟨X,Z,h0,hg,hc,hv,ha,heq⟩ :=
    he.physical_graph (D := D) (fun t ht => (hm t ht).2.1)
  obtain ⟨F,V,B,W,hf,hb⟩ := kirchhoff_open_or_closure ho (convex_Ico 0 T)
    (uniqueDiffOn_Ico 0 T) hg hc hv ha heq
  rw [h0] at hf hb
  refine ⟨Z,F,V,B,W,fun t ht => ⟨ha t ht,?_⟩,hf,hb⟩
  have hgraph : (P t,X 1 t) ∈ (Weights.Domains.laplacian Ω (boundary dirichlet)).graph := by
    rw [← h0]
    exact hg 0 t ht
  exact (gradient_integral ho hgraph (hf.2.2.2.2 t ht).1 (smooth_slice hf.1 ht)).2.trans
    (hu.root_norm_sq (hm t ht).1 hgraph).symm

end Kirchhoff.Registration.EuclideanBridge

end

noncomputable section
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
          (∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (φ r / r^2)) < ⊤) := by
  let b := EuclideanBridge.boundary dirichlet
  obtain ⟨ha,hn,hc⟩ := Weights.Domains.euclidean_operator_hypotheses hd ho hne b
  have hp : Nonnegative (Weights.Domains.laplacian Ω b) :=
    Damping.Spectral.nonnegative_iff.mpr hn
  have hs := spectralCover_iff.mpr hc
  exact ⟨_,EuclideanBridge.variational ho dirichlet,ha,hp,hs,
    fun _ _ hγ hφ _ hε => operator_threshold ha hp hs hγ hφ hε,
    fun _ hφ => undamped_operator_threshold ha hp hs hφ⟩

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
                (‖gradient ρ x‖⁻¹ • gradient ρ x) = 0) := by
  obtain ⟨Z,F,V,B,W,hZ,h,hclose⟩ := EuclideanBridge.fields ho hA hU hc
  refine ⟨Z,F,V,B,W,?_,?_,?_⟩
  · intro G hG
    simp only [mem_insert_iff,mem_singleton_iff] at hG
    rcases hG with rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
  · intro t ht
    obtain ⟨hF,hV,hB,hW,hi,he⟩ := h.2.2.2.2 t ht
    refine ⟨(hZ t ht).1,hF,hV,hB,hW,hi,(hZ t ht).2,fun x hx =>
      ⟨(he x hx).1,(he x hx).2.1,?_⟩⟩
    have hp := h.interior ho Subset.rfl ht hx
    rw [Weights.Domains.negLap,mul_neg,← sub_eq_add_neg] at hp
    exact hp
  intro hb hs G hG
  have hh := hclose hb (Weights.Domains.SmoothBoundary.iff_defining.mpr hs)
  have hg : ContDiffOn ℝ ∞ G (Ico 0 T ×ˢ closure Ω) ∧ ∀ t ∈ Ico 0 T,
      Weights.Domains.ClassicalBoundary Ω (EuclideanBridge.boundary dirichlet)
        (fun y => G (t,y)) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hG
    rcases hG with rfl | rfl | rfl | rfl
    · exact ⟨hh.1.1,fun t ht => (hh.2 t ht).1⟩
    · exact ⟨hh.1.2.1,fun t ht => (hh.2 t ht).2.1⟩
    · exact ⟨hh.1.2.2.1,fun t ht => (hh.2 t ht).2.2.1⟩
    · exact ⟨hh.1.2.2.2.1,fun t ht => (hh.2 t ht).2.2.2⟩
  refine ⟨hg.1,fun t ht x hx => ?_⟩
  cases dirichlet
  · intro S ρ hρ
    obtain ⟨hS,hxS,hr,hd,he⟩ := hρ
    have hn : gradient ρ x ≠ 0 := by
      intro hz
      apply hd
      rw [← toDual_gradient,hz,map_zero]
    exact hg.2 t ht x hx _ ⟨hx,S,ρ,hS,hxS,hr,hn,he,rfl⟩
  · exact hg.2 t ht x hx

end Kirchhoff.Registration

end

/-! ## Riemannian manifolds and powers of the operator -/

noncomputable section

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
universe uGeom
variable {d : ℕ} {M : Type uGeom} [TopologicalSpace M] [ChartedSpace (ChartModel d) M]
  [IsManifold 𝓘(ℝ, ChartModel d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ChartModel d) ∞ (ChartModel d)
    (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
open Kirchhoff.Weights.Domains Kirchhoff.Weights.Domains.Chart
open Kirchhoff.Weights.Domains.Chart.Riemannian

variable (d M) in
theorem metricCharts_volume :
    MetricCharts (canonicalVolume d M) (tangentMetric d M).G
      (cometric d M).frame (cometric d M).ρ := by
  let g := cometric d M
  intro i
  refine ⟨g.isVolume_riemannianVolume i,g.frame_column (canonicalVolume d M) i,?_,?_⟩
  · intro y hy
    exact ⟨density_formula i hy,fun u v =>
      ⟨tangentMetric_inner_mfderiv i hy u v,g.frame_pair i y hy u v⟩⟩
  intro F hF p hp
  exact (g.grad_at hF i p hp).symm.trans (g.grad_at hF p p (mem_chart_source _ _))

variable (d M) in
private theorem manifold_weak :
    WeakGradientGraph (canonicalVolume d M) (tangentMetric d M).G
      (cometric d M).frame (cometric d M).ρ =
    ((cometric d M).weakGraph (canonicalVolume d M) : Set (ManifoldPair d (canonicalVolume d M))) := by
  let g := cometric d M
  let ν := canonicalVolume d M
  ext p
  constructor
  · intro h i j φ
    obtain ⟨w,z,hw,hz,hp⟩ := h i j φ.f φ.smooth φ.compact φ.inside
    have he : w = g.testField ν i j φ :=
      Lp.ext (hw.trans (g.testField_ae ν i j φ).symm)
    have he' : z = testVal (coords d i) ν (g.divTest i j φ) :=
      Lp.ext (hz.trans (testVal_ae _ ν (g.divTest i j φ)).symm)
    rw [he,he'] at hp
    exact hp
  intro h i c j f hf hc hs
  dsimp only
  let φ : Test (coords d i).target := ⟨f,hf,hc,hs⟩
  exact ⟨g.testField ν i j φ,testVal (coords d i) ν (g.divTest i j φ),
    g.testField_ae ν i j φ,testVal_ae _ ν (g.divTest i j φ),h i j φ⟩

def formBoundary : Bool → Boundary
  | true => .dirichlet
  | false => .neumann

variable (d M) in
private theorem manifold_form (b : Bool) :
    ManifoldForm (canonicalVolume d M) (tangentMetric d M).G (cometric d M).frame
      (cometric d M).ρ b =
    ((cometric d M).form (canonicalVolume d M) (formBoundary b) :
      Set (ManifoldPair d (canonicalVolume d M))) := by
  unfold ManifoldForm
  rw [manifold_weak]
  cases b with
  | false =>
    rw [show formBoundary false = .neumann from rfl,Cometric.form_neumann]
    rfl
  | true => rfl

variable (d M) in
theorem manifold_operator_graph (b : Bool) :
    ManifoldLaplacian (ManifoldForm (canonicalVolume d M) (tangentMetric d M).G
      (cometric d M).frame (cometric d M).ρ b) (operator d M (formBoundary b)) := by
  rw [manifold_form]
  intro x f
  rw [operator,Cometric.laplacian_graph (cometric d M).isVolume_riemannianVolume]
  constructor
  · rintro ⟨u,rfl,h⟩
    exact ⟨u,u.property,rfl,fun v hv => h ⟨v,hv⟩⟩
  rintro ⟨u,hu,rfl,h⟩
  exact ⟨⟨u,hu⟩,rfl,fun v => h v v.property⟩

end Kirchhoff.Registration

end

noncomputable section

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
open MeasureTheory Set Bundle
open scoped ContDiff Manifold RealInnerProductSpace
universe uGeom
variable {d : ℕ} {M : Type uGeom} [TopologicalSpace M] [ChartedSpace (ChartModel d) M]
  [IsManifold 𝓘(ℝ, ChartModel d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ChartModel d) ∞ (ChartModel d)
    (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
open Kirchhoff.Weights.Domains Kirchhoff.Weights.Domains.Chart
open Kirchhoff.Weights.Domains.Chart.Riemannian

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {U : Lp ℝ 2 (canonicalVolume d M) ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
    {ξ : Y → ℝ} {γ φ : ℝ → ℝ} {T : ℝ} {P Q L D : ℝ → Lp ℝ 2 (canonicalVolume d M)}

theorem manifold_classical (b : Boundary) (hU : Represents (operator d M b) U ξ)
    (h : OperatorCoordinates U ξ γ φ T P Q L D) :
    ManifoldClassical (tangentMetric d M).G (cometric d M).ρ T P Q L D := by
  have hu : Damping.Spectral.Represents (operator d M b) U ξ := hU
  obtain ⟨hs,_,_,hm,_,hp,_⟩ := h
  obtain ⟨_,_,hP,hQ,_⟩ := hp 0 le_rfl
  have hp' : Damping.Spectral.SmoothPowers U ξ (Ico 0 T) P := by
    refine ⟨hP.fst,fun q hq => ?_⟩
    obtain ⟨X,_,hx,_,hg⟩ := hp q hq
    exact ⟨X,hx.snd,fun t ht => (hg t ht).1⟩
  have hq' : Damping.Spectral.SmoothPowers U ξ (Ico 0 T) Q := by
    refine ⟨hQ.fst,fun q hq => ?_⟩
    obtain ⟨_,V,_,hv,hg⟩ := hp q hq
    exact ⟨V,hv.snd,fun t ht => (hg t ht).2.1⟩
  have he := (evolution_iff.mp hs).smooth_equations hu hp' hq'
  obtain ⟨X,Z,rfl,hg,hc,hv,ha,heq⟩ :=
    he.physical_graph (D := D) (fun t ht => (hm t ht).2.1)
  have hν := (cometric d M).isVolume_riemannianVolume
  obtain ⟨F,V,B,W,hf⟩ := Cometric.pointwise_of_graph hν (uniqueDiffOn_Ico 0 T)
    (b := b) (X := X) (w := D) ⟨hg,hc⟩ hv ha heq
  refine ⟨Z,F,V,B,W,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,fun t ht => ?_⟩
  obtain ⟨h₀,h₁,h₂,hD,_,hd,_⟩ := hf.2.2.2.2 t ht
  have hF := Cometric.spatial_slice hf.1 ht
  have hL : ‖L t‖^2 =
      ∫ p, ‖riemannianGradient (d := d) (fun y => F (t,y)) p‖^2 ∂canonicalVolume d M := by
    rw [← funext (gradient_norm_sq hF)]
    exact (hu.root_norm_sq (hm t ht).1 (hg 0 t ht)).trans
      (Cometric.laplacian_strain hν (b := b) (hg 0 t ht) hF h₀).2
  obtain ⟨hi,he⟩ := pointwise hf ht
  refine ⟨hv t ht,ha t ht,h₂,h₀,h₁,hD,hd,⟨_,riemannianGradient_pair hF,hi,hL⟩,fun i p hpi => ?_⟩
  have eq := he p
  rw [← hL,Cometric.positiveLap_eq_flux _ hF i p hpi,neg_div,mul_neg,← sub_eq_add_neg] at eq
  exact sub_eq_zero.mp eq

end Kirchhoff.Registration

end

noncomputable section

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
        MemLp (fun y => Real.exp (r * ξ y ^ (1/s)) • U x y) 2 ν := by
  obtain ⟨hg,hw,hf⟩ := Weights.power_log_parameters hδ hσ hlt
  have hi := (Damping.Waits.finite_iff hg.1 hg.2.1 hw.1 hw.2).mp hf
  refine ⟨_,hw,(operator_threshold ha hn hc hg hw hε).mpr hi,?_⟩
  intro Y inst ν U ξ hU T P Q L D h s hs r hr x hx
  have hu : Damping.Spectral.Represents A U ξ := hU
  have hd : Damping.Powers.critical (Weights.effectiveExponent δ σ) < s := by
    by_cases hzero : δ = 0
    · simpa [Damping.Powers.critical,hzero] using hs
    · simpa [Damping.Powers.critical,Weights.effectiveExponent,hzero] using hs
  obtain ⟨_,_,_,_,hm,_⟩ := h
  have he := hm 1 one_pos 1 one_pos
  simp only [one_mul,Real.rpow_one,Measure.restrict_add,lintegral_add_measure,
    ENNReal.add_lt_top] at he
  rw [← Damping.Spectral.inDom_iff_memLp]
  refine hu.supercritical_domains ha hn (Weights.effectiveExponent_lt δ hlt).le ?_ s r hd hr
  rw [hu.intrinsicMeasure_eq ha hn]
  rcases hx with rfl | rfl
  · exact he.1
  · exact he.2

end Kirchhoff.Registration

end

noncomputable section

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
            ManifoldClassical m ρ T P Q L D := by
  have hv := (Weights.Domains.Chart.Riemannian.cometric d M).isVolume_riemannianVolume.regular
  refine ⟨_,_,_,_,metricCharts_volume d M,hv.1,hv.2,fun dirichlet => ?_⟩
  let b := formBoundary dirichlet
  have ha := Weights.Domains.Chart.Riemannian.selfAdjoint d M b
  have hn : Nonnegative (Weights.Domains.Chart.Riemannian.operator d M b) :=
    Damping.Spectral.nonnegative_iff.mpr (Weights.Domains.Chart.Riemannian.nonnegative d M b)
  have hs := spectralCover_iff.mpr (Weights.Domains.Chart.Riemannian.relativelyDense M hd b)
  exact ⟨_,manifold_operator_graph d M dirichlet,ha,hn,hs,
    fun _ _ hγ hφ _ hε => operator_threshold ha hn hs hγ hφ hε,
    fun _ hφ => undamped_operator_threshold ha hn hs hφ,
    fun _ _ _ _ _ hU _ _ _ _ _ _ _ h => manifold_classical b hU h⟩

end Kirchhoff.Registration

end
