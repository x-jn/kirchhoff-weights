module

public import Damping.LocalMotion

@[expose] public section

/-!
# Evolution in the graph norm and in the dual quarter-power norm

This formulation refers to equivalence classes at each time. In
particular the null set in a representative may depend on time, and
the formulation contains no spectral ordinary differential equations.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v w z : ℝ → Y → E}

/-- An evolution in the graph class satisfying the two Hilbert-space
derivative identities, including the displacement on the zero subspace. -/
structure IsGraphSolution (ν : Measure Y) (ω g : Y → ℝ) (m : ℝ → ℝ)
    (J : Set ℝ) (a : ℝ) (u₀ v₀ : Y → E) (u v : ℝ → Y → E) : Prop where
  start : a ∈ J
  initialU : u a =ᵐ[ν] u₀
  initialV : v a =ᵐ[ν] v₀
  domain : ∀ t ∈ J, InDomain ν ω (u t) (v t)
  cont : ∀ t ∈ J, Tendsto
    (fun s => ∫ y, (‖u s y - u t y‖ ^ 2 +
      density (ω y) (u s y - u t y) (v s y - v t y)) ∂ν) (𝓝[J] t) (𝓝 0)
  motion : Motion ν ω g (fun t => m (strain ν ω (u t))) J u v

theorem IsSolution.graph (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) {G : ℝ} (hgrowth : ∀ y, g y ≤ G * (1 + ω y))
    (hm : ContinuousOn m (Ici 0)) :
    IsGraphSolution ν ω g m J a u₀ v₀ u v :=
  ⟨h.start, h.modes.mono fun _ hy => hy.initialU, h.modes.mono fun _ hy => hy.initialV,
    h.domain, h.cont, h.motion hJ hω hmω hg hmg hgrowth hm⟩

namespace IsGraphSolution

theorem strain_congr {p q : Y → E} (he : p =ᵐ[ν] q) :
    strain ν ω p = strain ν ω q := by
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

/-- Changing representatives independently at each time preserves the
graph-space equation. -/
theorem congr (h : IsGraphSolution ν ω g m J a u₀ v₀ u v)
    (he : ∀ t ∈ J, u t =ᵐ[ν] w t ∧ v t =ᵐ[ν] z t) :
    IsGraphSolution ν ω g m J a u₀ v₀ w z := by
  refine ⟨h.start, (he a h.start).1.symm.trans h.initialU,
    (he a h.start).2.symm.trans h.initialV, ?_, ?_, ?_⟩
  · intro t ht
    have hd := h.domain t ht
    obtain ⟨hu, hv⟩ := he t ht
    refine ⟨hd.measU.congr hu, hd.measV.congr hv, hd.disp.congr ?_, hd.weighted.congr ?_⟩
    · filter_upwards [hu] with y hy
      rw [hy]
    · filter_upwards [hu, hv] with y hy hz
      rw [hy, hz]
  · intro t ht
    apply (h.cont t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply integral_congr_ae
    filter_upwards [(he s hs).1, (he t ht).1, (he s hs).2, (he t ht).2] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  · obtain ⟨U, D, V, A, H⟩ := h.motion
    refine ⟨U, D, V, A, fun t ht => ?_⟩
    obtain ⟨hu, hv, hU, hD, hV, hA⟩ := H t ht
    obtain ⟨h1, h2⟩ := he t ht
    refine ⟨hu, hv, hU.trans h1, hD.trans h2, hV.trans ?_, hA.trans ?_⟩
    · filter_upwards [h2] with y hy
      rw [hy]
    · filter_upwards [h1, h2] with y hy hz
      rw [hy, hz, strain_congr (ω := ω) h1]

/-- Continuity of the strain follows directly from graph continuity,
without requiring continuous modal representatives. -/
theorem continuousOn_strain (h : IsGraphSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) :
    ContinuousOn (fun t => strain ν ω (u t)) J := by
  classical
  let x := fun t y => ω y • u t y
  have hm (t : ℝ) (ht : t ∈ J) : MemLp (x t) 2 ν :=
    (memLp_two_iff_integrable_sq_norm
      (hmω.aestronglyMeasurable.smul (h.domain t ht).measU)).mpr
        (Regularity.integrable_xsq (h.domain t ht) hω hmω)
  let X := fun t => if ht : t ∈ J then (hm t ht).toLp (x t) else 0
  have hX (t : ℝ) (ht : t ∈ J) : ⇑(X t) =ᵐ[ν] x t := by
    rw [show X t = (hm t ht).toLp (x t) from dite_eq_left ht]
    exact MemLp.coeFn_toLp _
  have hc : ContinuousOn X J := by
    intro t ht
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hb := (h.cont t ht).sqrt
    rw [Real.sqrt_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
    filter_upwards [self_mem_nhdsWithin] with r hr
    apply Real.le_sqrt_of_sq_le
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _)
      (Regularity.integrable_graph_diff (h.domain r hr) (h.domain t ht) hω hmω)
    filter_upwards [hX r hr, hX t ht, Lp.coeFn_sub (X r) (X t)] with y h1 h2 h3
    simp only [real_inner_self_eq_norm_sq, h3, Pi.sub_apply, h1, h2, x, ← smul_sub]
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (hω y)))
  apply (hc.norm.pow 2).congr
  intro t ht
  change strain ν ω (u t) = ‖X t‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hX t ht] with y hy
  rw [real_inner_self_eq_norm_sq, hy]

end IsGraphSolution
end Damping.Local
