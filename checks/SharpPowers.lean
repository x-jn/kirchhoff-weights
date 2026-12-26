module

import Solution

noncomputable section

open Filter Set MeasureTheory Real Kirchhoff
open scoped Topology

namespace Damping.Powers.SharpChecks

variable {δ σ s p τ ε : ℝ} {γ φ : ℝ → ℝ}

example (hγ : RegularDamping γ) (hφ : Weight φ) :
    String.Counterexample γ φ ↔ Waits.criterion γ φ < ⊤ :=
  counterexample_iff hγ hφ

example (hγ : RegularDamping γ) (hφ : Weight φ) :
    EveryWeightedSpectral γ φ ↔ Waits.criterion γ φ = ⊤ :=
  weighted_spectral_iff hγ hφ

example (hγ : RegularDamping γ) :
    EverySmoothDirichlet γ ↔ ¬ IntegrableOn (fun x => γ x^2 / x^2) (Ioi 1) :=
  smooth_dirichlet_iff_square hγ

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) (hφ : Weight φ) :
    EveryWeightedSpectral (power δ σ) φ ↔ Waits.criterion (power δ σ) φ = ⊤ :=
  power_weighted_spectral_iff hδ hσ hle hφ

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hφ : Weight φ) :
    EveryWeightedGlobal (power δ σ) φ ↔
      ¬ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1) :=
  power_weighted_iff_reduced hδ hσ hlt hφ

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) :
    (∀ f g : ℝ → ℝ, (∀ q > (0 : ℝ), InDomain q f) → (∀ q > (0 : ℝ), InDomain q g) →
      DirichletSolution (power δ σ) f g) ↔ 1/4 ≤ σ :=
  smooth_dirichlet_iff hδ hσ hle

example (hδ : 0 < δ) : EverySmoothDirichlet (power δ (1/4)) :=
  (smooth_dirichlet_iff (σ := 1/4) hδ (by norm_num) (by norm_num)).mpr le_rfl

example (hδ : 0 < δ) : EverySmoothDirichlet (fun x => δ*x) := by
  simpa only [show power δ (1/2) = (fun x => δ*x) from funext (power_half δ)]
    using (smooth_dirichlet_iff (σ := 1/2) hδ (by norm_num) le_rfl).mpr (by norm_num)

example (hδ : 0 < δ) : ¬ EverySmoothDirichlet (power δ (1/8)) := by
  rw [smooth_dirichlet_iff hδ (by norm_num) (by norm_num)]
  norm_num

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) :
    EveryGevreyDirichlet (power δ σ) s ↔ s ≤ critical σ :=
  gevrey_dirichlet_iff hδ hσ hlt hs

example (hδ : 0 < δ) : EveryGevreyDirichlet (fun _ => δ) 1 :=
  (constant_friction_iff hδ one_pos).mpr le_rfl

example (hδ : 0 < δ) (hs : 1 < s) : ¬ EveryGevreyDirichlet (fun _ => δ) s :=
  mt (constant_friction_iff hδ (zero_lt_one.trans hs)).mp hs.not_ge

example (p : ℝ) : EverySmoothDirichlet (LogWeights.damping p) ↔ p ≤ 1/2 :=
  log_damping_dirichlet_iff p

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (p : ℝ) :
    EveryWeightedDirichlet (power δ σ) (LogWeights.criticalWeight σ p (max 4 (2*p))) ↔ p ≤ 1 :=
  log_weight_dirichlet_iff hδ hσ hlt p

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    EveryWeightedDirichlet (power δ σ) (LogWeights.criticalWeight σ 1 4) := by
  simpa only [max_eq_left (by norm_num : 2 * (1:ℝ) ≤ 4)]
    using (log_weight_dirichlet_iff hδ hσ hlt 1).mpr le_rfl

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (p : ℝ) :
    EveryWeightedDirichlet (power δ σ) (LogWeights.iteratedWeight σ p) ↔ p ≤ 1 :=
  iterated_weight_dirichlet_iff hδ hσ hlt p

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    ∃ (f g : ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ → ℝ), 0 < T ∧
      String.Classical (power δ σ) w T f g ∧
      (∀ s > critical σ, ∀ r > (0 : ℝ),
        Summable (fun n => exp (2*r*freq n^(1/s)) * coeff f n ^ 2) ∧
        Summable (fun n => exp (2*r*freq n^(1/s)) * coeff g n ^ 2)) ∧
      (∀ r > (0 : ℝ), ¬ LogWeights.Moment f g (critical σ) r) ∧
      NoStrongTrace w T ∧ ¬ DirichletSolution (power δ σ) f g ∧
      ∀ b > (0 : ℝ),
        Tendsto (fun t => normSq (1/2+b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop := by
  obtain ⟨f,g,T,w,ht,_,_,hc,_,hall,he,hn,hd,hb⟩ := gevrey_counterexample hδ hσ hlt
  have hs := zero_lt_one.trans_le (critical_range hσ hlt).1
  exact ⟨f,g,T,w,ht,hc,hall,fun r hr => mt (he _ r hs hr).mp (lt_irrefl _),hn,hd,hb⟩

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ) (U V W D : String.OperatorPath), T ∈ Ioo 0 τ ∧
      String.Classical (power δ σ) w T (w 0) (velocity w 0) ∧
      String.StrongWave (power δ σ) w T U V W D ∧
      doubledEnergy w 0 = 2002000 ∧
      IntegrableOn (String.spatialPower (power δ σ) w) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, String.spatialPower (power δ σ) w t) < ε ∧
      (∀ s r : ℝ, 0 < s → 0 < r →
        (LogWeights.Moment (w 0) (velocity w 0) s r ↔ critical σ < s)) ∧
      (∀ p r : ℝ, 0 < r →
        (Weights.InitialEnergy (LogWeights.criticalWeight σ p (max 4 (2*p))) r
          (w 0) (velocity w 0) ↔ 1 < p)) ∧
      NoStrongTrace w T ∧ ¬ Dirichlet.HasGraphTrace T U V ∧
      ∀ b > (0 : ℝ), Tendsto (fun t => ‖U t (1/2+b)‖ ^ 2 + ‖V t b‖ ^ 2) (𝓝[<] T) atTop := by
  obtain ⟨T,w,ht,h,h₀,he,hm,hi,_,hn,_,_,U,V,W,D,hs,hg,hb⟩ := sharp_string hδ hσ hlt hτ hε
  exact ⟨T,w,U,V,W,D,ht,h.equation,hs,h₀,h.lifetime.1,he,hm,hi,hn,hg,hb⟩

example (hp : 1/2 < p) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
      String.Classical (LogWeights.damping p) w T (w 0) (velocity w 0) ∧
      NoStrongTrace w T ∧ ¬ DirichletSolution (LogWeights.damping p) (w 0) (velocity w 0) ∧
      ∀ b > (0 : ℝ),
        Tendsto (fun t => normSq (1/2+b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop := by
  obtain ⟨T,w,ht,h,_,_,_,hn,hd,hb⟩ := log_damping_counterexample hp hτ hε
  exact ⟨T,w,ht,h,hn,hd,hb⟩

example (hδ : 0 < δ) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), 0 < T ∧
      String.Classical (fun _ => δ) w T (w 0) (velocity w 0) ∧
      (∀ s r : ℝ, 0 < s → 0 < r → (LogWeights.Moment (w 0) (velocity w 0) s r ↔ 1 < s)) ∧
      NoStrongTrace w T := by
  obtain ⟨f,g,T,w,ht,hf,hg,h,_,_,hm,hn,_⟩ := constant_friction_counterexample hδ
  subst f
  subst g
  exact ⟨T,w,ht,h,hm,hn⟩

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), 0 < T ∧ NoStrongTrace w T ∧
      ∀ p : ℝ, Weights.AllData (LogWeights.criticalWeight σ p (max 4 (2*p)))
        (w 0) (velocity w 0) ↔ 1 < p := by
  obtain ⟨_,_,_,T,w,ht,_,hn,_,_,_,_,ha⟩ := logarithmic_thresholds hδ hσ hlt
  exact ⟨T,w,ht,hn,ha⟩

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) :
    (∀ f g : ℝ → ℝ, (∀ q ≥ (0 : ℝ), InDomain q f) → (∀ q ≥ (0 : ℝ), InDomain q g) →
      DirichletSolution (power δ σ) f g) ↔ 1/4 ≤ σ := by
  refine ⟨fun h => ?_,fun hs f g hf hg =>
    smooth_dirichlet hδ hs hle f g (fun q hq => hf q hq.le) (fun q hq => hg q hq.le)⟩
  by_contra! hlt
  obtain ⟨f,g,T,w,hT,hf,hg,_,hd,_,_,_,hno,_⟩ := gevrey_counterexample hδ hσ hlt
  subst f
  subst g
  have hb := hd 0 (left_mem_Ico.mpr hT)
  exact hno (h _ _ (fun q _ => (hb q).1) (fun q _ => (hb q).2))

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hp : 1 < p)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
      Weights.AllData (LogWeights.iteratedWeight σ p) (w 0) (velocity w 0) ∧
      (∀ r > (0 : ℝ), Weights.InitialEnergy (LogWeights.iteratedWeight σ p) r
        (w 0) (velocity w 0)) ∧
      IntegrableOn (String.spatialPower (power δ σ) w) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, String.spatialPower (power δ σ) w t) < ε ∧
      NoStrongTrace w T ∧ ¬ DirichletSolution (power δ σ) (w 0) (velocity w 0) ∧
      ∀ b > (0 : ℝ),
        Tendsto (fun t => normSq (1/2+b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop := by
  have hγ := (regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
  have hφ := LogWeights.iterated_weight hlt p
  obtain ⟨T,w,ht,h,_,he,hn,_⟩ := short_counterexample hγ hφ
    ((LogWeights.integral_iterated_iff hδ hσ hlt p).mpr hp) hτ hε
  exact ⟨T,w,ht,h.data,fun _ hr => h.initial_energy hφ hr,h.lifetime.1,
    he,h.noTrace,hn,h.blowup⟩

open Damping.Spectral

universe v

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p₀ q₀ : H} {m : ℝ → ℝ}

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) (hm : KirchhoffLaw m)
    (hp : (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p₀) < ⊤)
    (hq : (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q₀) < ⊤)
    (h : EverySmoothDirichlet (power δ σ)) :
    ∃ P Q : ℝ → H, ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
      (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
      UniqueEvolution V ξ (power δ σ ∘ ξ) m p₀ q₀ P Q := by
  obtain ⟨hiff,hpos,_⟩ := power_threshold hδ hσ hle hA hnn
  obtain ⟨P,Q,_,hPQ⟩ := hpos (hiff.mp h) m p₀ q₀ hm hp hq
  exact ⟨P,Q,fun Y _ ν V ξ hV => (hPQ Y ν V ξ hV).2⟩

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) (hm : KirchhoffLaw m)
    (hp : GevreyDomain hA hnn (critical σ) p₀) (hq : GevreyDomain hA hnn (critical σ) q₀) :
    ∃ P Q : ℝ → H, ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
      (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
      UniqueEvolution V ξ (power δ σ ∘ ξ) m p₀ q₀ P Q := by
  obtain ⟨_,_,hpos,_⟩ := critical_gevrey_threshold hδ hσ hlt hA hnn
  obtain ⟨P,Q,_,hPQ⟩ := hpos m p₀ q₀ hm hp hq
  exact ⟨P,Q,fun Y _ ν V ξ hV => (hPQ Y ν V ξ hV).2⟩

end Damping.Powers.SharpChecks

#print axioms Damping.LogWeights.Moment.components
#print axioms Damping.Terminal.Approximation.Trajectory.data_initial
#print axioms Damping.Terminal.Approximation.Trajectory.weighted_initial
#print axioms Damping.Terminal.Approximation.Trajectory.no_continuation
#print axioms Damping.Terminal.Approximation.Trajectory.no_dirichlet_solution
#print axioms Damping.Terminal.Approximation.Trajectory.supercritical_of_iterated
#print axioms Damping.Terminal.Approximation.Trajectory.exact_exponents
#print axioms Damping.Powers.counterexample_iff
#print axioms Damping.Powers.every_weighted_global_iff
#print axioms Damping.Powers.smooth_dirichlet_iff_integral
#print axioms Damping.Powers.smooth_dirichlet_iff_square
#print axioms Damping.Powers.power_weighted_iff
#print axioms Damping.Powers.power_weighted_iff_reduced
#print axioms Damping.Powers.smooth_global_iff
#print axioms Damping.Powers.smooth_wave_iff
#print axioms Damping.Powers.smooth_dirichlet_iff
#print axioms Damping.Powers.every_gevrey_global_iff
#print axioms Damping.Powers.gevrey_wave_iff
#print axioms Damping.Powers.gevrey_dirichlet_iff
#print axioms Damping.Powers.log_smooth_global_iff
#print axioms Damping.Powers.log_damping_wave_iff
#print axioms Damping.Powers.log_damping_dirichlet_iff
#print axioms Damping.Powers.log_weight_iff
#print axioms Damping.Powers.iterated_weight_iff
#print axioms Damping.Powers.constant_friction_iff
#print axioms Damping.String.PhysicalSingularity.initial_energy
#print axioms Damping.Powers.graph_of_initial_energy
#print axioms Damping.Powers.not_weighted_spectral
#print axioms Damping.Powers.weighted_spectral_iff
#print axioms Damping.Powers.power_weighted_spectral_iff
#print axioms Damping.Powers.supercritical_of_initial_energy
#print axioms Damping.Powers.weighted_dirichlet_iff_of_domination
#print axioms Damping.Powers.log_weight_dirichlet_iff
#print axioms Damping.Powers.iterated_weight_dirichlet_iff
#print axioms Damping.Powers.short_counterexample
#print axioms Damping.Powers.log_damping_counterexample
#print axioms Damping.Powers.sharp_trajectory
#print axioms Damping.Powers.sharp_string
#print axioms Damping.Powers.gevrey_counterexample
#print axioms Damping.Powers.integral_reduced
#print axioms Damping.Powers.power_threshold
#print axioms Damping.Powers.critical_gevrey_threshold
#print axioms Damping.Powers.logarithmic_thresholds
#print axioms Damping.Powers.constant_friction_counterexample
