module

public import Weights.DomainBounded
public import Weights.DomainWindow
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Support of the frequency resolution

The resolvent definition of the frequency spectrum agrees with the support
of the projection-valued measure. No single vector of maximal type and no
separability of the underlying Hilbert space are required.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : E →ₗ.[ℝ] E} {w : ℝ}

theorem frequencyMeasure_probability (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {x : E} (hx : ‖x‖ = 1) : IsProbabilityMeasure (frequencyMeasure hA hn x) where
  measure_univ := by
    have he := frequencyMeasure_univ hA hn x
    rw [hx, one_pow, Measure.real_def] at he
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), he, ENNReal.ofReal_one]

theorem frequencyProjection_eq_zero_iff (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {s : Set ℝ} (hs : MeasurableSet s) (x : E) :
    frequencyProjection hA hn hs x = 0 ↔ frequencyMeasure hA hn x s = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, frequencyProjection_norm, measureReal_eq_zero_iff]

theorem mem_frequencySpectrum_iff_projection (hA : IsSelfAdjoint A)
    (hn : OperatorNonnegative A) :
    w ∈ frequencySpectrum A ↔ ∀ δ : ℝ, 0 < δ →
      frequencyProjection hA hn (measurableSet_Icc (a := w - δ) (b := w + δ)) ≠ 0 := by
  refine ⟨fun hw _ hδ => frequencyProjection_nonzero_of_mem hA hn hw hδ, fun hp => ?_⟩
  have hw : 0 ≤ w := by
    by_contra! h
    obtain ⟨x, hx, hx'⟩ := frequencyProjection_unit hA hn (hp (-w / 2) (by linarith))
    have := frequencyMeasure_probability hA hn hx
    have hs := (frequencyProjection_fixed_iff hA hn _ x).mp hx'
    obtain ⟨v, hv, hv'⟩ := (hs.and (frequencyMeasure_nonneg hA hn x)).exists
    linarith [hv.2]
  refine ⟨hw, (mem_operatorSpectrum_iff hA).mpr ?_⟩
  intro ε hε
  have hc : ContinuousAt (fun r : ℝ => r ^ 2) w := (continuous_id.pow 2).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  obtain ⟨x, hx, hx'⟩ := frequencyProjection_unit hA hn (hp (δ / 2) (half_pos hδ))
  have hs := (frequencyProjection_fixed_iff hA hn _ x).mp hx'
  have hb : ∀ᵐ v ∂frequencyMeasure hA hn x, |v ^ 2 - w ^ 2| ≤ ε / 2 := by
    filter_upwards [hs] with v hv
    have hv' : dist v w < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2]
    simpa only [Real.dist_eq] using (hd hv').le
  obtain ⟨z, hgraph, he⟩ := graph_residual_of_window hA hn x hb
  refine ⟨x, z, hgraph, he.trans_lt ?_⟩
  rw [hx, mul_one, mul_one]
  exact half_lt_self hε

theorem frequencyMeasure_support_subset (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) : (frequencyMeasure hA hn x).support ⊆ frequencySpectrum A := by
  intro c hc
  rw [mem_frequencySpectrum_iff_projection hA hn]
  intro δ hδ hz
  have hp := (Measure.mem_support_iff_forall c).mp hc (Set.Icc (c - δ) (c + δ))
    (Icc_mem_nhds (sub_lt_self c hδ) (lt_add_of_pos_right c hδ))
  exact hp.ne' ((frequencyProjection_eq_zero_iff hA hn measurableSet_Icc x).mp
    (by rw [hz]; rfl))

theorem frequencyMeasure_ae_spectrum (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) : ∀ᵐ w ∂frequencyMeasure hA hn x, w ∈ frequencySpectrum A :=
  Filter.mem_of_superset (frequencyMeasure hA hn x).support_mem_ae
    (frequencyMeasure_support_subset hA hn x)

theorem frequencySpectrum_closed (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    IsClosed (frequencySpectrum A) := by
  apply isClosed_of_closure_subset
  intro w hw
  rw [mem_frequencySpectrum_iff_projection hA hn]
  intro δ hδ hz
  obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.mp hw (δ / 2) (half_pos hδ)
  obtain ⟨x, hx, he⟩ := frequency_window_unit hA hn hv (half_pos hδ)
  have hh : frequencyProjection hA hn (measurableSet_Icc (a := w - δ) (b := w + δ)) x = x := by
    apply (frequencyProjection_fixed_iff hA hn _ x).mpr
    rw [Real.dist_eq, abs_lt] at hd
    filter_upwards [he] with ξ hξ
    constructor <;> linarith [hd.1, hd.2, hξ.1, hξ.2]
  rw [hz] at hh
  have hx' : x = 0 := hh.symm
  rw [hx', norm_zero] at hx
  exact zero_ne_one hx

theorem frequencySpectrum_eq_closure_supports (hA : IsSelfAdjoint A)
    (hn : OperatorNonnegative A) :
    frequencySpectrum A = closure (⋃ x : E, (frequencyMeasure hA hn x).support) := by
  apply le_antisymm
  · intro c hc
    refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
    obtain ⟨x, hx, he⟩ := frequency_window_unit hA hn hc (half_pos hδ)
    have := frequencyMeasure_probability hA hn hx
    have hs : ∀ᵐ t ∂frequencyMeasure hA hn x, t ∈ (frequencyMeasure hA hn x).support :=
      (frequencyMeasure hA hn x).support_mem_ae
    obtain ⟨v, hv, hv'⟩ := (he.and hs).exists
    refine ⟨v, Set.mem_iUnion.mpr ⟨x, hv'⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, hv.2]
  · exact closure_minimal (Set.iUnion_subset (frequencyMeasure_support_subset hA hn))
      (frequencySpectrum_closed hA hn)

end Kirchhoff.Weights
