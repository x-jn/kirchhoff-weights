module

public import Damping.DichotomyGlobal
public import Damping.PowersSharp

@[expose] public section

/-!
# Global solutions at the critical powers

The positive statements and the exclusion of counterexamples in the
divergent regime depend only on the global theory. Equivalences in the
opposite direction are supplied separately with the precise negative
implications they use.
-/

noncomputable section

open Set MeasureTheory Real

namespace Damping.Powers

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure Y} {ω : Y → ℝ}
  {m γ φ : ℝ → ℝ} {u₀ v₀ : Y → E} {δ σ s p : ℝ}

/-- The whole closed interval of large damping exponents, at arbitrary size
in the graph domain, with no lower bound on the spectral frequency. -/
theorem graph_global (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀) :
    GloballySolvable ν ω (power δ σ ∘ ω) m u₀ v₀ :=
  graph_of_global hδ hσ hlt hm hω hn hd global_of_profiles

/-- An explicit endpoint application. The running maximum in this proof
comes from the square-root minorant. -/
theorem linear_global (hδ : 0 < δ)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀) :
    GloballySolvable ν ω (fun y => δ * ω y) m u₀ v₀ := by
  simpa only [Function.comp_def, power_half] using
    graph_global (σ := 1/2) hδ (by norm_num) le_rfl hm hω hn hd

theorem gevrey_global (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hs : 0 < s) (hsc : s ≤ critical σ) (hm : KirchhoffLaw m)
    (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hu : Gevrey ν ω s u₀) (hv : Gevrey ν ω s v₀) :
    GloballySolvable ν ω (power δ σ ∘ ω) m u₀ v₀ :=
  gevrey_of_positive hδ hσ hlt hs hsc hm hω hn hu hv dichotomy_positive

/-- Only one radius in each component is needed. Their values may differ. -/
theorem critical_global (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hu : Gevrey ν ω (critical σ) u₀) (hv : Gevrey ν ω (critical σ) v₀) :
    GloballySolvable ν ω (power δ σ ∘ ω) m u₀ v₀ :=
  gevrey_global hδ hσ hlt (zero_lt_one.trans_le (critical_range hσ hlt).1)
    le_rfl hm hω hn hu hv

theorem smooth_global (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2) :
    EverySmoothGlobal (power δ σ) :=
  smooth_of_graph_global fun _ _ hd => graph_global hδ hσ hlt string_law
    (measurable_of_countable _) Nat.cast_nonneg hd

theorem smooth_global_of_square (hγ : RegularDamping γ)
    (h : ¬ IntegrableOn (fun x => γ x ^ 2 / x ^ 2) (Ioi 1)) :
    EverySmoothGlobal γ := by
  have hdiv : ¬ Converges γ (fun _ => 0) :=
    fun hc => h ((zeroWeight_iff (hγ.1.mono (Ici_subset_Ici.mpr zero_le_one))
      (fun x hx => hγ.2.1 x (zero_le_one.trans hx))).mp hc)
  exact smooth_of_graph_global fun _ _ hd => graph_of_positive hγ hdiv string_law
    (measurable_of_countable _) Nat.cast_nonneg hd dichotomy_positive

/-- Smooth solvability for the modified square-root law includes equality. -/
theorem log_smooth_global (hp : p ≤ 1/2) :
    EverySmoothGlobal (LogWeights.damping p) :=
  smooth_of_graph_global fun _ _ hd => graph_of_positive (LogWeights.regular_damping p)
    ((LogWeights.damping_diverges_iff p).mpr hp) string_law
    (measurable_of_countable _) Nat.cast_nonneg hd dichotomy_positive

/-- Extended nonnegative integral version of the strict exclusion. -/
theorem finite_of_counterexample (hγ : RegularDamping γ) (hφ : Weight φ)
    (hex : String.Counterexample γ φ) :
    Waits.criterion γ φ < ⊤ := by
  obtain ⟨u₀,v₀,T,u,v,hw,hs,_,hb⟩ := hex
  exact (Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mp
    (hs.converges_of_positive hb hγ hφ hw dichotomy_positive)

theorem counterexample_iff_of_negative (hγ : RegularDamping γ) (hφ : Weight φ)
    (hneg : NegativeCase γ φ) :
    String.Counterexample γ φ ↔ Waits.criterion γ φ < ⊤ :=
  ⟨finite_of_counterexample hγ hφ, fun h =>
    hneg hγ hφ ((Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr h)⟩

/-- A negative example is used only strictly below one quarter. -/
theorem smooth_global_iff_of_negative (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hneg : σ < 1/4 → NegativeCase (power δ σ) (LogWeights.weight σ)) :
    EverySmoothGlobal (power δ σ) ↔ 1/4 ≤ σ :=
  ⟨smooth_necessary hδ hσ hneg, fun h => smooth_global hδ h hle⟩

/-- The inequality runs in the opposite direction for the logarithmic
exponent in the denominator of the damping. -/
theorem log_smooth_global_iff_of_negative
    (hneg : 1/2 < p → NegativeCase (LogWeights.damping p) (fun _ => 0)) :
    EverySmoothGlobal (LogWeights.damping p) ↔ p ≤ 1/2 :=
  ⟨log_smooth_necessary hneg, log_smooth_global⟩

theorem every_gevrey_global (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hs : 0 < s) (hsc : s ≤ critical σ) :
    EveryGevreyGlobal (power δ σ) s := by
  intro a b ha0 hb0 ha hb
  obtain ⟨u,v,hsol,_⟩ := gevrey_global hδ hσ hlt hs hsc string_law
    (measurable_of_countable _) Nat.cast_nonneg (string_gevrey ha) (string_gevrey hb)
  exact ⟨u,v,ha0,hb0,hsol⟩

theorem every_gevrey_global_iff_of_negative (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hs : 0 < s) (hneg : critical σ < s → NegativeCase (power δ σ) (LogWeights.weight σ)) :
    EveryGevreyGlobal (power δ σ) s ↔ s ≤ critical σ :=
  ⟨gevrey_necessary hδ hσ hlt hneg, every_gevrey_global hδ hσ hlt hs⟩

theorem every_weighted_global (hγ : RegularDamping γ) (hφ : Weight φ)
    (hi : Waits.criterion γ φ = ⊤) : EveryWeightedGlobal γ φ := by
  intro a b ha0 hb0 hd hw
  obtain ⟨u,v,hs,_⟩ := dichotomy_positive hγ hφ
    ((Waits.infinite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hi) string_law
    (measurable_of_countable _) Nat.cast_nonneg hd hw
  exact ⟨u,v,ha0,hb0,hs⟩

theorem every_weighted_global_iff_of_negative (hγ : RegularDamping γ) (hφ : Weight φ)
    (hneg : NegativeCase γ φ) :
    EveryWeightedGlobal γ φ ↔ Waits.criterion γ φ = ⊤ :=
  ⟨weighted_necessary hγ hφ hneg, every_weighted_global hγ hφ⟩

end Damping.Powers
