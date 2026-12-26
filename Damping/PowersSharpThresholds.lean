module

public import Unified.JoinString
public import Damping.PowersPrefixCriterion
public import Damping.LogWeightsExact

@[expose] public section

/-!
# Sharp thresholds for power damping and the two logarithmic families

All negative implications are supplied by the finite string construction.
At half a power the positive direction uses the square-root minorant,
and the damping in the equation itself remains linear in the frequency.
-/

noncomputable section

open Set Real MeasureTheory

namespace Damping.Powers

variable {γ φ : ℝ → ℝ} {δ σ s p : ℝ}

theorem counterexample_iff (hγ : RegularDamping γ) (hφ : Weight φ) :
    String.Counterexample γ φ ↔ Waits.criterion γ φ < ⊤ :=
  counterexample_iff_of_negative hγ hφ (negative_case γ φ)

theorem every_weighted_global_iff (hγ : RegularDamping γ) (hφ : Weight φ) :
    EveryWeightedGlobal γ φ ↔ Waits.criterion γ φ = ⊤ :=
  every_weighted_global_iff_of_negative hγ hφ (negative_case γ φ)

theorem smooth_dirichlet_iff_integral (hγ : RegularDamping γ) :
    EverySmoothDirichlet γ ↔ Waits.criterion γ (fun _ => 0) = ⊤ := by
  have hz : Weight (fun _ => 0) := ⟨monotoneOn_const,fun _ _ => le_rfl⟩
  rw [smooth_dirichlet_iff_wave,regular_wave_iff_global hγ]
  refine ⟨fun h => ?_,fun hi => weighted_implies_smooth (every_weighted_global hγ hz hi)⟩
  by_contra hi
  have hc := (Waits.finite_iff hγ.1 hγ.2.1 hz.1 hz.2).mpr (lt_top_iff_ne_top.mpr hi)
  obtain ⟨P,_⟩ := sparse_prefixes hγ hz hc
  exact P.not_smooth_global (fun n => hγ.2.1 n (Nat.cast_nonneg n)) h

theorem smooth_dirichlet_iff_square (hγ : RegularDamping γ) :
    EverySmoothDirichlet γ ↔ ¬ IntegrableOn (fun x => γ x^2 / x^2) (Ioi 1) := by
  have hz : Weight (fun _ => 0) := ⟨monotoneOn_const,fun _ _ => le_rfl⟩
  rw [smooth_dirichlet_iff_integral hγ,← Waits.infinite_iff hγ.1 hγ.2.1 hz.1 hz.2,
    zeroWeight_iff (hγ.1.mono (Ici_subset_Ici.mpr zero_le_one))
      (fun x hx => hγ.2.1 x (zero_le_one.trans hx))]

theorem power_weighted_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) (hφ : Weight φ) :
    EveryWeightedGlobal (power δ σ) φ ↔ Waits.criterion (power δ σ) φ = ⊤ :=
  power_weighted_iff_of_negative hδ hσ hle hφ (fun _ => negative_case _ _)

theorem power_weighted_iff_reduced (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hφ : Weight φ) :
    EveryWeightedGlobal (power δ σ) φ ↔
      ¬ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1) := by
  rw [power_weighted_iff hδ hσ (by linarith) hφ,← not_lt_top_iff,
    integral_finite_iff hδ hσ hφ, and_iff_right hlt]

theorem smooth_global_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) :
    EverySmoothGlobal (power δ σ) ↔ 1/4 ≤ σ :=
  smooth_global_iff_of_negative hδ hσ hle (fun _ => negative_case _ _)

theorem smooth_wave_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) :
    EverySmoothWave (power δ σ) ↔ 1/4 ≤ σ :=
  smooth_wave_iff_of_negative hδ hσ hle (fun _ => negative_case _ _)

/-- Both initial traces here are the prescribed L² functions on the
Dirichlet interval. -/
theorem smooth_dirichlet_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) :
    EverySmoothDirichlet (power δ σ) ↔ 1/4 ≤ σ :=
  smooth_dirichlet_iff_of_negative hδ hσ hle (fun _ => negative_case _ _)

theorem every_gevrey_global_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) :
    EveryGevreyGlobal (power δ σ) s ↔ s ≤ critical σ :=
  every_gevrey_global_iff_of_negative hδ hσ hlt hs (fun _ => negative_case _ _)

theorem gevrey_wave_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) :
    EveryGevreyWave (power δ σ) s ↔ s ≤ critical σ :=
  gevrey_wave_iff_of_negative hδ hσ hlt hs (fun _ => negative_case _ _)

theorem gevrey_dirichlet_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) :
    EveryGevreyDirichlet (power δ σ) s ↔ s ≤ critical σ :=
  gevrey_dirichlet_iff_of_negative hδ hσ hlt hs (fun _ => negative_case _ _)

theorem log_smooth_global_iff (p : ℝ) :
    EverySmoothGlobal (LogWeights.damping p) ↔ p ≤ 1/2 :=
  log_smooth_global_iff_of_negative (fun _ => negative_case _ _)

theorem log_damping_wave_iff (p : ℝ) :
    EverySmoothWave (LogWeights.damping p) ↔ p ≤ 1/2 :=
  log_damping_wave_iff_of_negative (fun _ => negative_case _ _)

theorem log_damping_dirichlet_iff (p : ℝ) :
    EverySmoothDirichlet (LogWeights.damping p) ↔ p ≤ 1/2 :=
  smooth_dirichlet_iff_wave.trans (log_damping_wave_iff p)

theorem log_weight_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (p : ℝ) :
    EveryWeightedGlobal (power δ σ) (LogWeights.criticalWeight σ p (max 4 (2*p))) ↔ p ≤ 1 :=
  log_weight_iff_of_negative hδ hσ hlt (fun _ => negative_case _ _)

theorem iterated_weight_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (p : ℝ) :
    EveryWeightedGlobal (power δ σ) (LogWeights.iteratedWeight σ p) ↔ p ≤ 1 := by
  rw [power_weighted_iff hδ hσ (by linarith) (LogWeights.iterated_weight hlt p),
    ← not_lt_top_iff,LogWeights.integral_iterated_iff hδ hσ hlt p,not_lt]

theorem constant_friction_iff (hδ : 0 < δ) (hs : 0 < s) :
    EveryGevreyDirichlet (fun _ => δ) s ↔ s ≤ 1 := by
  simpa only [critical_zero,show power δ 0 = (fun _ => δ) from funext (power_zero δ)]
    using gevrey_dirichlet_iff (σ := 0) hδ le_rfl (by norm_num) hs

end Damping.Powers
