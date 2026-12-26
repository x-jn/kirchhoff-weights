module

public import Damping.PowersCorollaries
public import Damping.PowersIntegral
public import Damping.PowersEquivalences

@[expose] public section

/-!
# Power damping and the two logarithmic thresholds

The global implications do not use a blow-up construction. Where a
negative implication is needed, its damping law and data weight are
fixed in the statement.
-/

noncomputable section

open Set Real MeasureTheory

namespace Damping.Powers

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure Y} {ω : Y → ℝ}
  {m γ φ : ℝ → ℝ} {u₀ v₀ : Y → E} {δ σ s p : ℝ}

/-- This includes the endpoint where the quotient hypothesis fails.
Above the smooth-data threshold the exponential moment can be dropped. -/
theorem global_of_power_integral (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hφ : Weight φ) (hi : Waits.criterion (power δ σ) φ = ⊤)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hw : σ < 1/4 → ∃ r > (0 : ℝ), HasData ν ω (fun x => r * φ x) u₀ v₀) :
    GloballySolvable ν ω (power δ σ ∘ ω) m u₀ v₀ := by
  rcases lt_or_ge σ (1/4) with hlt | hbig
  · have hγ := (regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
    exact dichotomy_positive hγ hφ ((Waits.infinite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hi)
      hm hω hn hd (hw hlt)
  · exact graph_global hδ hbig hle hm hω hn hd

theorem power_weighted_iff_of_negative (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hφ : Weight φ) (hneg : σ < 1/4 → NegativeCase (power δ σ) φ) :
    EveryWeightedGlobal (power δ σ) φ ↔ Waits.criterion (power δ σ) φ = ⊤ := by
  constructor
  · intro h
    rcases lt_or_ge σ (1/4) with hlt | hbig
    · exact weighted_necessary ((regular_iff hδ hσ).mpr (by linarith)) hφ (hneg hlt) h
    · by_contra hc
      exact hbig.not_gt ((integral_finite_iff hδ hσ hφ).mp (lt_top_iff_ne_top.mpr hc)).1
  · intro hi a b ha hb hd hw
    obtain ⟨u,v,hs,_⟩ := global_of_power_integral hδ hσ hle hφ hi string_law
      (measurable_of_countable _) Nat.cast_nonneg hd (fun _ => hw)
    exact ⟨u,v,ha,hb,hs⟩

theorem smooth_wave (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hle : σ ≤ 1/2) :
    EverySmoothWave (power δ σ) :=
  (power_wave_iff_global hδ (by linarith) hle).mpr (smooth_global hδ hσ hle)

theorem smooth_wave_iff_of_negative (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hneg : σ < 1/4 → NegativeCase (power δ σ) (LogWeights.weight σ)) :
    EverySmoothWave (power δ σ) ↔ 1/4 ≤ σ :=
  (power_wave_iff_global hδ hσ hle).trans (smooth_global_iff_of_negative hδ hσ hle hneg)

theorem critical_wave (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    EveryGevreyWave (power δ σ) (critical σ) := by
  have hs := zero_lt_one.trans_le (critical_range hσ hlt).1
  exact (power_gevrey_wave_iff_global hδ hσ (by linarith) hs).mpr
    (every_gevrey_global hδ hσ hlt hs le_rfl)

theorem gevrey_wave_iff_of_negative (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hs : 0 < s)
    (hneg : critical σ < s → NegativeCase (power δ σ) (LogWeights.weight σ)) :
    EveryGevreyWave (power δ σ) s ↔ s ≤ critical σ :=
  (power_gevrey_wave_iff_global hδ hσ (by linarith) hs).trans
    (every_gevrey_global_iff_of_negative hδ hσ hlt hs hneg)

theorem log_damping_wave (hp : p ≤ 1/2) :
    EverySmoothWave (LogWeights.damping p) :=
  (regular_wave_iff_global (LogWeights.regular_damping p)).mpr (log_smooth_global hp)

theorem log_damping_wave_iff_of_negative
    (hneg : 1/2 < p → NegativeCase (LogWeights.damping p) (fun _ => 0)) :
    EverySmoothWave (LogWeights.damping p) ↔ p ≤ 1/2 :=
  (regular_wave_iff_global (LogWeights.regular_damping p)).trans
    (log_smooth_global_iff_of_negative hneg)

theorem log_weight_global (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hp : p ≤ 1)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hw : ∃ r > (0 : ℝ), HasData ν ω
      (fun x => r * LogWeights.criticalWeight σ p (max 4 (2*p)) x) u₀ v₀) :
    GloballySolvable ν ω (power δ σ ∘ ω) m u₀ v₀ :=
  global_of_power_integral hδ hσ (by linarith) (shifted_weight hlt.le p)
    ((integral_log_weight hδ hσ hlt p).mpr hp) hm hω hn hd (fun _ => hw)

theorem log_weight_iff_of_negative (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hneg : 1 < p → NegativeCase (power δ σ) (LogWeights.criticalWeight σ p (max 4 (2*p)))) :
    EveryWeightedGlobal (power δ σ) (LogWeights.criticalWeight σ p (max 4 (2*p))) ↔ p ≤ 1 := by
  have hγ := (regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
  have hφ := shifted_weight hlt.le p
  have hi := integral_log_weight hδ hσ hlt p
  refine ⟨fun h => ?_, fun hp => every_weighted_global hγ hφ (hi.mpr hp)⟩
  by_contra! hp
  exact hp.not_ge (hi.mp (weighted_necessary hγ hφ (hneg hp) h))

end Damping.Powers

namespace Damping.LogWeights

open Kirchhoff

variable {δ σ s r T : ℝ} {a b : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

theorem SupercriticalString.moment_iff
    (hex : SupercriticalString δ σ a b T u v)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) (hr : 0 < r) :
    Moment (String.wave u 0) (velocity (String.wave u) 0) s r ↔ Powers.critical σ < s :=
  hex.moment_iff_of_global hδ hs hr (Powers.every_gevrey_global hδ hσ hlt)

/-- One physical solution and the exact boundary at every positive
radius. This also excludes membership at the endpoint. -/
theorem exact_orders_of_negative (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hneg : NegativeCase (Powers.power δ σ) (weight σ)) :
    ∃ a b T u v, SupercriticalString δ σ a b T u v ∧
      ∀ s r : ℝ, 0 < s → 0 < r →
        (Moment (String.wave u 0) (velocity (String.wave u) 0) s r ↔ Powers.critical σ < s) := by
  obtain ⟨a,b,T,u,v,h⟩ := physical_supercritical hδ hσ hlt hneg
  exact ⟨a,b,T,u,v,h, fun _ _ hs hr => h.moment_iff hδ hσ hlt hs hr⟩

end Damping.LogWeights

