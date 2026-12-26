module

public import Damping.LocalPointwise
public import Damping.LocalModes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Integrating the linear estimates over an arbitrary spectral measure

All dominating functions are controlled by the initial graph density. The
time parameter is fixed before taking the spectral integral. This avoids
any assumption of σ-finiteness on the ambient measure.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal Topology

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {u₀ v₀ : Y → E}
  {a b μ K t s B : ℝ} {k : ℝ≥0} {c d : ℝ → ℝ} {u v w z : ℝ → Y → E}

/-- Representatives of the actual prescribed-coefficient solutions. -/
structure LinearFamily (ν : Measure Y) (ω g : Y → ℝ)
    (a b : ℝ) (c : ℝ → ℝ) (u₀ v₀ : Y → E) (u v : ℝ → Y → E) : Prop where
  meas : ∀ t ∈ Icc a b, AEStronglyMeasurable (u t) ν ∧ AEStronglyMeasurable (v t) ν
  modes : ∀ y, IsModal (Icc a b) a (ω y) (g y) c (u₀ y) (v₀ y)
    (fun t => u t y) (fun t => v t y)

namespace LinearFamily

theorem exists_family [CompleteSpace E] (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (hω : Measurable ω) (hg : Measurable g)
    (h₀ : InDomain ν ω u₀ v₀) :
    ∃ u v, LinearFamily ν ω g a b c u₀ v₀ u v := by
  obtain ⟨u, v, hm, hl⟩ := spectral_linear_flow hab hc hω hg h₀.measU h₀.measV
  exact ⟨u, v, hm, hl⟩

private theorem density_meas (hω : Measurable ω)
    (hu : AEStronglyMeasurable u₀ ν) (hv : AEStronglyMeasurable v₀ ν) :
    AEStronglyMeasurable (fun y => density (ω y) (u₀ y) (v₀ y)) ν :=
  (measurable_const.add hω : Measurable (fun y => 1 + ω y)).aestronglyMeasurable.mul
    (((hω.aestronglyMeasurable.smul hu).norm.pow 2).add (hv.norm.pow 2))

theorem domain (h : LinearFamily ν ω g a b c u₀ v₀ u v)
    (hc : Controlled a b μ K k c) (h₀ : InDomain ν ω u₀ v₀)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (ht : t ∈ Icc a b) : InDomain ν ω (u t) (v t) := by
  obtain ⟨hu, hv⟩ := h.meas t ht
  refine ⟨hu, hv, ?_, ?_⟩
  · have hi := (h₀.disp.const_mul 2).add (h₀.weighted.const_mul (2 * K ^ 3))
    refine hi.mono' (hu.norm.pow 2) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (h.modes y).displacement_bound hc (hg y) (hω y) ht
  · refine (h₀.weighted.const_mul (K ^ 3)).mono' (density_meas hmω hu hv)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ density (ω y) (u t y) (v t y) by
      unfold density; have := hω y; positivity)]
    exact (h.modes y).weighted_bound hc (hg y) (hω y) ht

omit [InnerProductSpace ℝ E] in
private theorem sub_sq (x y : E) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]

/-- Continuity in the full graph norm follows by dominated convergence.
The dominating function also handles the displacement on the kernel. -/
theorem graph_continuous (h : LinearFamily ν ω g a b c u₀ v₀ u v)
    (hc : Controlled a b μ K k c) (h₀ : InDomain ν ω u₀ v₀)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (ht : t ∈ Icc a b) :
    Tendsto (fun s => ∫ y, (‖u s y - u t y‖ ^ 2 +
      density (ω y) (u s y - u t y) (v s y - v t y)) ∂ν) (𝓝[Icc a b] t) (𝓝 0) := by
  let F := fun s y => ‖u s y - u t y‖ ^ 2 + density (ω y) (u s y - u t y) (v s y - v t y)
  let R := fun y => 8 * ‖u₀ y‖ ^ 2 + 12 * K ^ 3 * density (ω y) (u₀ y) (v₀ y)
  have hR : Integrable R ν :=
    (h₀.disp.const_mul 8).add (h₀.weighted.const_mul (12 * K ^ 3))
  have hm : ∀ᶠ s in 𝓝[Icc a b] t, AEStronglyMeasurable (F s) ν := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hu := (h.meas s hs).1.sub (h.meas t ht).1
    have hv := (h.meas s hs).2.sub (h.meas t ht).2
    exact (hu.norm.pow 2).add (density_meas hmω hu hv)
  have hb : ∀ᶠ s in 𝓝[Icc a b] t, ∀ᵐ y ∂ν, ‖F s y‖ ≤ R y := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine Eventually.of_forall fun y => ?_
    have hpos : 0 ≤ F s y := by
      unfold F density
      have := hω y
      positivity
    rw [Real.norm_of_nonneg hpos]
    unfold F R
    have hu {r : ℝ} (hr : r ∈ Icc a b) :=
      (h.modes y).displacement_bound hc (hg y) (hω y) hr
    have hd {r : ℝ} (hr : r ∈ Icc a b) :=
      (h.modes y).weighted_bound hc (hg y) (hω y) hr
    linarith only [hu hs, hu ht, hd hs, hd ht, sub_sq (u s y) (u t y),
      density_sub_le (hω y) (u s y) (v s y) (u t y) (v t y)]
  have hl : ∀ᵐ y ∂ν, Tendsto (fun s => F s y) (𝓝[Icc a b] t) (𝓝 ((fun _ => (0 : ℝ)) y)) := by
    refine Eventually.of_forall fun y => ?_
    have hu := ((h.modes y).du t ht).continuousWithinAt
    have hv := ((h.modes y).dv t ht).continuousWithinAt
    have hf : ContinuousWithinAt (fun s => F s y) (Icc a b) t := by
      unfold F density
      fun_prop
    simpa [F, density] using hf.tendsto
  simpa only [F, integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ)) R hm hb hR hl)

omit [MeasurableSpace Y] in
private theorem strain_bound_point (hω : ∀ y, 0 ≤ ω y) (u v : Y → E) (y : Y) :
    ‖ω y • u y‖ ^ 2 ≤ density (ω y) (u y) (v y) :=
  (le_add_of_nonneg_right (sq_nonneg ‖v y‖)).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (hω y)))

theorem strain_int (h₀ : InDomain ν ω u₀ v₀)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) :
    Integrable (fun y => ‖ω y • u₀ y‖ ^ 2) ν := by
  refine h₀.weighted.mono' ((hmω.aestronglyMeasurable.smul h₀.measU).norm.pow 2)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact strain_bound_point hω u₀ v₀ y

theorem strain_range (h₀ : InDomain ν ω u₀ v₀)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hB : (∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν) ≤ B) : strain ν ω u₀ ∈ Icc 0 B :=
  ⟨integral_nonneg (fun _ => sq_nonneg _),
    (integral_mono (strain_int h₀ hmω hω) h₀.weighted (strain_bound_point hω u₀ v₀)).trans hB⟩

theorem strain_control (h : LinearFamily ν ω g a b c u₀ v₀ u v)
    (hc : Controlled a b μ K k c) (h₀ : InDomain ν ω u₀ v₀)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hB : (∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν) ≤ B)
    (ht : t ∈ Icc a b) : strain ν ω (u t) ∈ Icc 0 (K ^ 3 * B) := by
  have hk := zero_le_one.trans hc.one
  have hdom := h.domain hc h₀ hmω hω hg ht
  apply strain_range hdom hmω hω
  calc
    _ ≤ ∫ y, K ^ 3 * density (ω y) (u₀ y) (v₀ y) ∂ν :=
      integral_mono hdom.weighted (h₀.weighted.const_mul _)
        (fun y => (h.modes y).weighted_bound hc (hg y) (hω y) ht)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hB (by positivity)

private theorem strain_increment {x y : Y → E} {C : ℝ}
    (h₀ : InDomain ν ω u₀ v₀) (hB : (∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν) ≤ B)
    (hx : Integrable (fun i => ‖ω i • x i‖ ^ 2) ν)
    (hy : Integrable (fun i => ‖ω i • y i‖ ^ 2) ν)
    (hC : 0 ≤ C)
    (hp : ∀ i, |‖ω i • x i‖ ^ 2 - ‖ω i • y i‖ ^ 2| ≤ C * density (ω i) (u₀ i) (v₀ i)) :
    |strain ν ω x - strain ν ω y| ≤ C * B := by
  unfold strain
  rw [← integral_sub hx hy, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ i, C * density (ω i) (u₀ i) (v₀ i) ∂ν := by
      apply norm_integral_le_of_norm_le (h₀.weighted.const_mul C)
      exact Eventually.of_forall fun i => by rw [Real.norm_eq_abs]; exact hp i
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hB hC

theorem strain_lip (h : LinearFamily ν ω g a b c u₀ v₀ u v)
    (hc : Controlled a b μ K k c) (h₀ : InDomain ν ω u₀ v₀)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hB : (∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν) ≤ B)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |strain ν ω (u s) - strain ν ω (u t)| ≤ 2 * K ^ 3 * |s - t| * B := by
  have hk := zero_le_one.trans hc.one
  exact strain_increment h₀ hB (strain_int (h.domain hc h₀ hmω hω hg hs) hmω hω)
    (strain_int (h.domain hc h₀ hmω hω hg ht) hmω hω) (by positivity)
    (fun y => (h.modes y).strain_time hc (hg y) (hω y) hs ht)

theorem strain_stability (h : LinearFamily ν ω g a b c u₀ v₀ u v)
    (h' : LinearFamily ν ω g a b d u₀ v₀ w z)
    (hc : Controlled a b μ K k c) (hd : Controlled a b μ K k d)
    (h₀ : InDomain ν ω u₀ v₀)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hB : (∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν) ≤ B)
    {D r : ℝ} (hr : 0 ≤ r) (hb : b - a ≤ r ^ 2) (hD0 : 0 ≤ D)
    (hD : ∀ s ∈ Icc a b, |c s - d s| ≤ D)
    (ht : t ∈ Icc a b) :
    |strain ν ω (u t) - strain ν ω (w t)| ≤ 2 * K ^ 4 * r * D * B := by
  exact strain_increment h₀ hB (strain_int (h.domain hc h₀ hmω hω hg ht) hmω hω)
    (strain_int (h'.domain hd h₀ hmω hω hg ht) hmω hω) (by positivity)
    (fun y => (h.modes y).strain_comparison (h'.modes y) hc hd
      (hg y) (hω y) ht hr hb hD)

end LinearFamily

end Damping.Local
