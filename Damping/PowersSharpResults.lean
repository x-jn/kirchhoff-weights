module

public import Damping.PowersSharpThresholds
public import Damping.PowersSharpSingular
public import Damping.PowersSharpWeighted
public import Damping.PowersUniversal
public import Damping.PowersStrong
public import Damping.PowersStieltjes

@[expose] public section

/-!
# Power damping, critical Gevrey order and logarithmic corrections

These corollaries combine both sides of the integral test. The positive
statements concern every nonnegative self-adjoint operator. All singular
solutions in these corollaries concern the Dirichlet string with the
Kirchhoff law m(s) = 1 + s.
-/

noncomputable section

open Set Filter Real MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.Powers

open Damping.Spectral Damping.LogWeights

universe v

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {δ σ : ℝ}

theorem integral_reduced (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    {φ : ℝ → ℝ} (hφ : Weight φ) :
    Waits.criterion (power δ σ) φ = ⊤ ↔
      ¬ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1) := by
  rw [← not_lt_top_iff,integral_finite_iff hδ hσ hφ,and_iff_right hlt]

/-- The smooth string threshold and graph solvability on arbitrary
Hilbert spaces. The same two physical curves work in every model. -/
theorem power_threshold (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) :
    (EverySmoothDirichlet (power δ σ) ↔ 1/4 ≤ σ) ∧
    (1/4 ≤ σ → ∀ (m : ℝ → ℝ) (p q : H), KirchhoffLaw m →
      (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p) < ⊤ →
      (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q) < ⊤ →
      ∃ P Q : ℝ → H,
        (∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
          ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
            Represents A U ω ∧ UniqueEvolution U ω (power δ σ ∘ ω) m p q P Q) ∧
        ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
          (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
          (InPower V ξ (3/4) p ∧ InPower V ξ (1/4) q) ∧
          UniqueEvolution V ξ (power δ σ ∘ ξ) m p q P Q) ∧
    (σ < 1/4 → ∀ τ ε : ℝ, 0 < τ → 0 < ε →
      ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
        String.Classical (power δ σ) w T (w 0) (velocity w 0) ∧
        (∀ t ∈ Ico 0 T, ∀ b : ℝ, InDomain b (w t) ∧ InDomain b (velocity w t)) ∧
        IntegrableOn (String.spatialPower (power δ σ) w) (Ico 0 T) ∧
        4 * (∫ t in Ico 0 T, String.spatialPower (power δ σ) w t) < ε ∧
        NoStrongTrace w T ∧ ¬ DirichletSolution (power δ σ) (w 0) (velocity w 0) ∧
        ∀ b > (0 : ℝ), Tendsto (fun t => normSq (1/2+b) (w t) + normSq b (velocity w t))
          (𝓝[<] T) atTop) := by
  refine ⟨smooth_dirichlet_iff hδ hσ hle,
    fun hs _ _ _ hm hp hq => global_power_independent hA hnn hδ hs hle hm hp hq,?_⟩
  intro hlt τ ε hτ hε
  obtain ⟨T,w,ht,h,_,he,_,_,_,hn,hd,_⟩ := sharp_string hδ hσ hlt hτ hε
  exact ⟨T,w,ht,h.equation,h.domains,h.lifetime.1,he,hn,hd,h.blowup⟩

/-- The critical order belongs to the global side. A single real
initial pair attains every larger order at every positive radius.
No nonmembership assertion is made for either component in isolation. -/
theorem critical_gevrey_threshold (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) :
    (∀ φ, Weight φ → (Waits.criterion (power δ σ) φ = ⊤ ↔
      ¬ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1))) ∧
    (∀ s > (0 : ℝ), EveryGevreyDirichlet (power δ σ) s ↔ s ≤ critical σ) ∧
    (∀ (m : ℝ → ℝ) (p q : H), KirchhoffLaw m →
      GevreyDomain hA hnn (critical σ) p → GevreyDomain hA hnn (critical σ) q →
      ∃ P Q : ℝ → H,
        (∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
          ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
            Represents A U ω ∧ UniqueEvolution U ω (power δ σ ∘ ω) m p q P Q) ∧
        ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
          (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
          (∀ a : ℝ, 0 ≤ a → InPower V ξ a p ∧ InPower V ξ a q) ∧
          UniqueEvolution V ξ (power δ σ ∘ ξ) m p q P Q) ∧
    ∃ (f g : ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ → ℝ),
      0 < T ∧ f = w 0 ∧ g = velocity w 0 ∧ String.Classical (power δ σ) w T f g ∧
      (∀ t ∈ Ico 0 T, ∀ b : ℝ, InDomain b (w t) ∧ InDomain b (velocity w t)) ∧
      (∀ s > critical σ, ∀ r > (0 : ℝ),
        Summable (fun n => exp (2*r*freq n^(1/s)) * coeff f n ^ 2) ∧
        Summable (fun n => exp (2*r*freq n^(1/s)) * coeff g n ^ 2)) ∧
      (∀ s r : ℝ, 0 < s → 0 < r → (Moment f g s r ↔ critical σ < s)) ∧
      NoStrongTrace w T ∧ ¬ DirichletSolution (power δ σ) f g ∧
      ∀ b > (0 : ℝ),
        Tendsto (fun t => normSq (1/2+b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop :=
  ⟨fun _ hφ => integral_reduced hδ hσ hlt hφ,fun _ hs => gevrey_dirichlet_iff hδ hσ hlt hs,
    fun _ _ _ hm hp hq => global_power_gevrey_independent hA hnn hδ hσ hlt
      (zero_lt_one.trans_le (critical_range hσ hlt).1) le_rfl hm hp hq,
    gevrey_counterexample hδ hσ hlt⟩

/-- Equality is on the global side in each logarithmic test. A single
example has both of the exact ranges displayed in the last two lines. -/
theorem logarithmic_thresholds (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    (∀ p : ℝ, EverySmoothDirichlet (damping p) ↔ p ≤ 1/2) ∧
    (∀ p : ℝ, EveryWeightedDirichlet (power δ σ) (criticalWeight σ p (max 4 (2*p))) ↔ p ≤ 1) ∧
    (∀ p : ℝ, EveryWeightedDirichlet (power δ σ) (iteratedWeight σ p) ↔ p ≤ 1) ∧
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), 0 < T ∧
      String.Classical (power δ σ) w T (w 0) (velocity w 0) ∧
      NoStrongTrace w T ∧ ¬ DirichletSolution (power δ σ) (w 0) (velocity w 0) ∧
      (∀ b > (0 : ℝ),
        Tendsto (fun t => normSq (1/2+b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop) ∧
      (∀ s r : ℝ, 0 < s → 0 < r → (Moment (w 0) (velocity w 0) s r ↔ critical σ < s)) ∧
      (∀ p r : ℝ, 0 < r → (Weights.InitialEnergy (criticalWeight σ p (max 4 (2*p))) r
        (w 0) (velocity w 0) ↔ 1 < p)) ∧
      ∀ p : ℝ, Weights.AllData (criticalWeight σ p (max 4 (2*p)))
        (w 0) (velocity w 0) ↔ 1 < p := by
  obtain ⟨T,w,ht,h,_,_,hm,hi,ha,hn,hd,_⟩ := sharp_string hδ hσ hlt one_pos one_pos
  exact ⟨log_damping_dirichlet_iff,log_weight_dirichlet_iff hδ hσ hlt,
    iterated_weight_dirichlet_iff hδ hσ hlt,T,w,ht.1,h.equation,hn,hd,h.blowup,hm,hi,ha⟩

/-- At zero power the coefficient is constant even on the kernel.
One pair is in every Gevrey class above the analytic order. -/
theorem constant_friction_counterexample (hδ : 0 < δ) :
    ∃ (f g : ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ → ℝ),
      0 < T ∧ f = w 0 ∧ g = velocity w 0 ∧ String.Classical (fun _ => δ) w T f g ∧
      (∀ t ∈ Ico 0 T, ∀ b : ℝ, InDomain b (w t) ∧ InDomain b (velocity w t)) ∧
      (∀ s > (1 : ℝ), ∀ r > (0 : ℝ),
        Summable (fun n => exp (2*r*freq n^(1/s)) * coeff f n ^ 2) ∧
        Summable (fun n => exp (2*r*freq n^(1/s)) * coeff g n ^ 2)) ∧
      (∀ s r : ℝ, 0 < s → 0 < r → (Moment f g s r ↔ 1 < s)) ∧
      NoStrongTrace w T ∧ ¬ DirichletSolution (fun _ => δ) f g ∧
      ∀ b > (0 : ℝ),
        Tendsto (fun t => normSq (1/2+b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop := by
  simpa only [critical_zero,show power δ 0 = (fun _ => δ) from funext (power_zero δ)]
    using gevrey_counterexample (σ := 0) hδ le_rfl (by norm_num)

end Damping.Powers
