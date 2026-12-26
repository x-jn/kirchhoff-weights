module

import Solution

noncomputable section

open Set MeasureTheory Real

namespace Damping.Powers.Checks

variable {δ σ s θ : ℝ} {γ φ m : ℝ → ℝ}

example (φ : ℝ → ℝ) :
    Converges (fun _ => 0) φ ↔ IntegrableOn (fun x => φ x / x^2) (Ioi 1) :=
  undamped_iff φ

example (hγ : RegularDamping γ) :
    Converges γ (fun _ => 0) ↔ IntegrableOn (fun x => γ x^2 / x^2) (Ioi 1) :=
  zeroWeight_iff (hγ.1.mono (Ici_subset_Ici.mpr zero_le_one))
    (fun x hx => hγ.2.1 x (zero_le_one.trans hx))

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hφ : Weight φ) :
    Waits.criterion (power δ σ) φ < ⊤ ↔
      σ < 1/4 ∧ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1) :=
  integral_finite_iff hδ hσ hφ

example (hδ : 0 < δ) :
    power δ 0 0 = δ ∧ Converges (fun _ => δ) (fun _ => 0) ∧ critical 0 = 1 :=
  ⟨power_zero δ 0, smooth_at_zero hδ, critical_zero⟩

example (hδ : 0 < δ) :
    Waits.criterion (power δ (1/4)) (fun _ => 0) = ⊤ :=
  (integral_smooth hδ (by norm_num : (0 : ℝ) ≤ 1/4)).mpr le_rfl

example (hδ : 0 < δ) :
    ¬ RegularDamping (power δ (1/2)) ∧
    GlobalProfiles (power δ (1/2)) (fun x => δ*√x) (fun _ => 0) :=
  ⟨fun h => lt_irrefl _ ((regular_iff hδ (by norm_num)).mp h),
    global_profiles hδ (by norm_num) le_rfl⟩

example (hδ : 0 < δ) (hθ : θ < 1) :
    ¬ MonotoneOn (fun x : ℝ => x^θ / (1 + δ*x)) (Ici 1) := by
  simpa only [power_half] using no_sublinear_at_half hδ hθ

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    Waits.criterion (power δ σ) (fun x => x^(1 / critical σ)) = ⊤ :=
  (integral_gevrey hδ hσ hlt (zero_lt_one.trans_le (critical_range hσ hlt).1)).mpr le_rfl

example {L : ℝ} (hδ : 0 < δ) (hL : 1 ≤ L) :
    ∃ (hm : MonotoneOn (fun x => δ * √x) (Ici 1))
      (hc : ContinuousOn (fun x => δ * √x) (Ici 1)),
      δ^2 / 2 * log L ≤ ∫ x in Ioc 1 L, 1 / Osgood.running (fun t => δ * √t) x
        ∂(Osgood.highWeight hm hc).measure := by
  obtain ⟨hm,hc,_⟩ := minorant_stieltjes hδ
  exact ⟨hm,hc,minorant_log_bound hδ.le hL hm hc⟩

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure Y}
  {ω : Y → ℝ} {a b : Y → E}

example (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hle : σ ≤ 1/2)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω a b) :
    GloballySolvable ν ω (fun y => δ * ω y^(2*σ)) m a b :=
  graph_global hδ hσ hle hm hω hn hd

example (hδ : 0 < δ) (hm : KirchhoffLaw m) (hω : Measurable ω)
    (hn : ∀ y, 0 ≤ ω y) (hd : Local.InDomain ν ω a b) :
    GloballySolvable ν ω (fun y => δ * ω y) m a b :=
  linear_global hδ hm hω hn hd

example {r₀ r₁ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (ha : MemLp (fun y => exp (r₀ * ω y ^ (1 / critical σ)) • a y) 2 ν)
    (hb : MemLp (fun y => exp (r₁ * ω y ^ (1 / critical σ)) • b y) 2 ν) :
    GloballySolvable ν ω (fun y => δ * ω y^(2*σ)) m a b :=
  critical_global hδ hσ hlt hm hω hn ⟨r₀,hr₀,ha⟩ ⟨r₁,hr₁,hb⟩

example (hδ : 0 < δ) (a b : ℕ → ℝ) (ha : a 0 = 0) (hb : b 0 = 0)
    (hua : String.SmoothData a) (hub : String.SmoothData b) :
    ∃ u v, String.GlobalWave (power δ (1/4)) a b u v :=
  smooth_wave hδ le_rfl (by norm_num) a b ha hb hua hub

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hneg : σ < 1/4 → NegativeCase (power δ σ) (LogWeights.weight σ)) :
    EverySmoothWave (power δ σ) ↔ 1/4 ≤ σ :=
  smooth_wave_iff_of_negative hδ hσ hle hneg

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s)
    (hneg : critical σ < s → NegativeCase (power δ σ) (LogWeights.weight σ)) :
    EveryGevreyWave (power δ σ) s ↔ s ≤ critical σ :=
  gevrey_wave_iff_of_negative hδ hσ hlt hs hneg

example (hδ : 0 < δ) : EveryGevreyDirichlet (fun _ => δ) 1 := by
  simpa only [critical_zero,show power δ 0 = (fun _ => δ) from
    funext (power_zero δ)] using critical_dirichlet (σ := 0) hδ le_rfl (by norm_num)

example (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hle : σ ≤ 1/2) (f g : ℝ → ℝ)
    (hf : ∀ q : ℝ, 0 < q → Kirchhoff.InDomain q f)
    (hg : ∀ q : ℝ, 0 < q → Kirchhoff.InDomain q g) :
    ∃ u v, String.GlobalWave (power δ σ) (Kirchhoff.Threshold.Zero.data f)
      (Kirchhoff.Threshold.Zero.data g) u v ∧
        String.wave u 0 =ᵐ[Kirchhoff.stringMeasure] f ∧
        Kirchhoff.velocity (String.wave u) 0 =ᵐ[Kirchhoff.stringMeasure] g :=
  smooth_dirichlet hδ hσ hle f g hf hg

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s)
    (hneg : critical σ < s → NegativeCase (power δ σ) (LogWeights.weight σ)) :
    EveryGevreyDirichlet (power δ σ) s ↔ s ≤ critical σ :=
  gevrey_dirichlet_iff_of_negative hδ hσ hlt hs hneg

#print axioms String.smoothData_iff
#print axioms String.SmoothData.realize
#print axioms String.GlobalWave.initial_ae
#print axioms smooth_dirichlet
#print axioms critical_dirichlet
#print axioms smooth_dirichlet_iff_of_negative
#print axioms gevrey_dirichlet_iff_of_negative
#print axioms Damping.Terminal.Approximation.Trajectory.power_of_moments
#print axioms Damping.Terminal.Approximation.power_of_sparse
#print axioms zeroWeight_iff
#print axioms regular_iff
#print axioms integral_finite_iff
#print axioms integral_smooth
#print axioms integral_gevrey
#print axioms global_profiles
#print axioms minorant_stieltjes
#print axioms minorant_integral
#print axioms minorant_log_bound
#print axioms gevrey_iff
#print axioms gevrey_data
#print axioms String.Solves.global_wave
#print axioms String.Solves.converges_of_positive
#print axioms graph_global
#print axioms linear_global
#print axioms critical_global
#print axioms finite_of_counterexample
#print axioms power_weighted_iff_of_negative
#print axioms smooth_wave
#print axioms critical_wave
#print axioms smooth_wave_iff_of_negative
#print axioms gevrey_wave_iff_of_negative

end Damping.Powers.Checks

namespace Damping.Spectral.Checks

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {m : ℝ → ℝ} {δ σ : ℝ}

example (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hδ : 0 < δ) (hm : KirchhoffLaw m)
    (hp : (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p) < ⊤)
    (hq : (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q) < ⊤) :
    ∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
        Represents A U ω ∧ Solvable U ω (fun y => δ * ω y) m p q := by
  obtain ⟨I,μ,hfin,U,ω,hU,_,hsol⟩ :=
    global_power hA hnn hδ (by norm_num : (1:ℝ)/4 ≤ 1/2) le_rfl hm hp hq
  refine ⟨I,μ,hfin,U,ω,hU,?_⟩
  simpa only [Function.comp_def,Powers.power_half] using hsol

example (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hm : KirchhoffLaw m)
    (hp : GevreyDomain hA hnn (Powers.critical σ) p)
    (hq : GevreyDomain hA hnn (Powers.critical σ) q) :
    ∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
        Represents A U ω ∧ (∀ a : ℝ, 0 ≤ a → InPower U ω a p ∧ InPower U ω a q) ∧
          Solvable U ω (Powers.power δ σ ∘ ω) m p q :=
  global_power_critical hA hnn hδ hσ hlt hm hp hq

#print axioms Represents.gevreyDomain_iff
#print axioms GevreyDomain.inPower
#print axioms Represents.supercritical_domains
#print axioms global_power
#print axioms global_power_gevrey
#print axioms global_power_critical

end Damping.Spectral.Checks

namespace Damping.Terminal.Approximation.Checks

open Filter

variable {γ φ : ℝ → ℝ} {β E δ σ s r : ℝ}

example (P : Approximation β E γ) (hγ : RegularDamping γ) (hφ : Weight φ) (hr : 0 < r)
    (hi : Waits.criterion γ φ = ⊤) (C : ℝ) :
    ∃ m : ℕ, ∀ᶠ N in atTop, C <
      ∑ n ∈ Finset.range m, exp (r * φ (Kirchhoff.freq n)) *
        (P.X N 0 n ^ 2 + P.V N 0 n ^ 2) :=
  P.projectedMoment_diverges hγ hφ hr hi C

example (P : Approximation β E (Powers.power δ σ)) (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hle : σ ≤ 1/2) (hr : 0 < r) :
    Tendsto (P.initialMoment (fun x => exp (2*r*x^(1/Powers.critical σ)))) atTop atTop := by
  have hlt := P.strict_power hδ hle
  exact P.gevrey_tendsto_top hδ hσ hle
    (zero_lt_one.trans_le (Powers.critical_range hσ hlt).1) le_rfl hr

example (P : Approximation β E (Powers.power δ σ)) (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hle : σ ≤ 1/2) (hr : 0 < r)
    (hb : Summable (fun n => exp (r * LogWeights.weight σ (Kirchhoff.freq n)) * P.B n ^ 2)) :
    ∃ T w, String.PhysicalSingularity (Powers.power δ σ) (fun _ => 0) T ((E/2)/β) w ∧
      ∀ s r : ℝ, 0 < s → 0 < r →
        (LogWeights.Moment (w 0) (Kirchhoff.velocity w 0) s r ↔ Powers.critical σ < s) := by
  obtain ⟨_,_,S,_,_,_,h,he⟩ := P.power_of_one_prefix_moment hδ hσ hle hr
    (P.projectionBound_of_envelope (fun _ _ => (exp_pos _).le) hb)
  exact ⟨S.time,S.field,h,he⟩

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hp : σ < 1/4 → ∃ β E, Nonempty (Approximation β E (Powers.power δ σ))) :
    Powers.EverySmoothDirichlet (Powers.power δ σ) ↔ 1/4 ≤ σ :=
  Powers.smooth_dirichlet_iff_of_prefixes hδ hσ hle hp

#print axioms String.Solves.zero_weight_of_blowup
#print axioms String.Solves.finite_of_one_moment
#print axioms Trajectory.smooth_singularity
#print axioms strict_power
#print axioms strict_log_damping
#print axioms trim
#print axioms projectionBound_of_envelope
#print axioms extract_initial_moment
#print axioms projectedMoment_diverges
#print axioms initialMoment_tendsto_top
#print axioms gevrey_tendsto_top
#print axioms log_tendsto_top
#print axioms power_of_one_prefix_moment
#print axioms Powers.smooth_dirichlet_iff_of_prefixes
#print axioms Powers.log_dirichlet_iff_of_prefixes
#print axioms Powers.gevrey_dirichlet_iff_of_prefixes

end Damping.Terminal.Approximation.Checks

namespace Damping.Spectral.Checks

universe v

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {m : ℝ → ℝ} {δ σ : ℝ}

example (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hm : KirchhoffLaw m)
    (hp : GevreyDomain hA hnn (Powers.critical σ) p)
    (hq : GevreyDomain hA hnn (Powers.critical σ) q) :
    ∃ P Q : ℝ → H,
      (∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
          Represents A U ω ∧ UniqueEvolution U ω (Powers.power δ σ ∘ ω) m p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        (∀ a : ℝ, 0 ≤ a → InPower V ξ a p ∧ InPower V ξ a q) ∧
        UniqueEvolution V ξ (Powers.power δ σ ∘ ξ) m p q P Q :=
  global_power_gevrey_independent hA hnn hδ hσ hlt
    (zero_lt_one.trans_le (Powers.critical_range hσ hlt).1) le_rfl hm hp hq

#print axioms global_power_independent
#print axioms global_power_gevrey_independent

end Damping.Spectral.Checks

namespace Damping.Powers.Checks

open Kirchhoff

example {δ : ℝ} {f g : ℝ → ℝ} (hδ : 0 < δ)
    (hd : ∀ q : ℝ, 0 < q → InDomain q f ∧ InDomain q g) :
    ∃ (u v : ℝ → ℕ → ℝ) (U V W D : String.OperatorPath),
      String.wave u 0 =ᵐ[stringMeasure] f ∧ velocity (String.wave u) 0 =ᵐ[stringMeasure] g ∧
      ∀ T > (0 : ℝ), String.MixedExpansion T u ∧ String.MixedExpansion T v ∧
        String.StrongWave (power δ (1/2)) (String.wave u) T U V W D := by
  obtain ⟨u,v,U,V,W,D,_,hf,hg,hs,_⟩ := strong_dirichlet (σ := 1/2) (f := f) (g := g)
    hδ (by norm_num) le_rfl (Or.inl ⟨by norm_num,hd⟩)
  exact ⟨u,v,U,V,W,D,hf,hg,hs⟩

#print axioms String.GlobalWave.smooth_traces
#print axioms String.GlobalWave.strong_on_ray
#print axioms strong_dirichlet

end Damping.Powers.Checks
