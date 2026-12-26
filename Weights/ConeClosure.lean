module

public import Weights.ConeGeometry
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Abel

/-!
# Differentiation at the boundary of a domain with short local paths

A local derivative bound gives a Lipschitz estimate even if the straight
segment between the two points leaves the domain. We apply the estimate
to a first-order remainder and extend the resulting two-point inequality
by continuity at each endpoint.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.LocalPaths

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S T : Set E} {z : E} {f : E → ℝ} {D : E → E →L[ℝ] ℝ}

theorem lipschitz (h : LocalPaths S z) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : E → ℝ) (D : E → E →L[ℝ] ℝ) (C : ℝ), 0 ≤ C →
      (∀ x ∈ S, HasFDerivWithinAt f (D x) S x) →
      (∀ᶠ x in 𝓝[S] z, ‖D x‖ ≤ C) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S ∩ ball z δ, ∀ y ∈ S ∩ ball z δ,
        dist (f x) (f y) ≤ K * C * dist x y := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  intro f D C hC hd hb
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhdsWithin_iff.mp hb
  obtain ⟨δ,hδ,hpath⟩ := h r hr
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  obtain ⟨w,hxw,hyw,hlen⟩ := hpath x hx y hy
  have hone : ∀ p, segment ℝ p w ⊆ S ∩ ball z r →
      dist (f p) (f w) ≤ C * dist p w := by
    intro p hp
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_segment p w).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := D) (fun q hq => (hd q (hp hq).1).mono (hp.trans inter_subset_left))
      (fun q hq => hb' ⟨(hp hq).2,(hp hq).1⟩)
      (right_mem_segment ℝ p w) (left_mem_segment ℝ p w)
  calc
    _ ≤ dist (f x) (f w) + dist (f y) (f w) := dist_triangle_right _ _ _
    _ ≤ C * dist x w + C * dist y w := add_le_add (hone x hxw) (hone y hyw)
    _ ≤ K * C * dist x y := by
      rw [← mul_add,mul_comm K C,mul_assoc]
      exact mul_le_mul_of_nonneg_left hlen hC

theorem limit (h : LocalPaths S z) (hz : z ∈ closure S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ x in 𝓝[S] z, ‖D x‖ ≤ C) :
    ∃ a, Tendsto f (𝓝[S] z) (𝓝 a) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  obtain ⟨K,_,hl⟩ := h.lipschitz
  obtain ⟨δ,hδ,hh⟩ := hl f D C hC hd hb
  have hmem : ∀ᶠ p in 𝓝[S] z, p ∈ S ∩ ball z δ :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ))
  rw [← cauchy_map_iff_exists_tendsto,cauchy_map_iff',tendsto_uniformity_iff_dist_tendsto_zero]
  have ha : Tendsto Prod.fst ((𝓝[S] z) ×ˢ (𝓝[S] z)) (𝓝 z) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hb' : Tendsto Prod.snd ((𝓝[S] z) ×ˢ (𝓝[S] z)) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun p : E × E => K * C * dist p.1 p.2)
      ((𝓝[S] z) ×ˢ (𝓝[S] z)) (𝓝 0) := by
    simpa only [dist_self,mul_zero] using (ha.dist hb').const_mul (K*C)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [tendsto_fst.eventually hmem,tendsto_snd.eventually hmem] with p hp hq
  exact hh p.1 hp p.2 hq

omit [NormedSpace ℝ E] in
private theorem move (hst : S ⊆ T) (ht : T ⊆ closure S) (hf : ContinuousOn f T)
    {δ C : ℝ} {p q : E} (hp : p ∈ T ∩ ball z δ)
    (h : ∀ x ∈ S ∩ ball z δ, dist (f x) (f q) ≤ C * dist x q) :
    dist (f p) (f q) ≤ C * dist p q := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (ht hp.1)
  have hf' : Tendsto f (𝓝[S] p) (𝓝 (f p)) := (hf p hp.1).mono hst
  have hi : Tendsto id (𝓝[S] p) (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto (hf'.dist tendsto_const_nhds)
    ((hi.dist tendsto_const_nhds).const_mul C)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds hp.2)] with x hx hx'
  exact h x ⟨hx,hx'⟩

/-- The derivative extends to the closure whenever the interior values and
the differential have continuous extensions there. -/
theorem hasFDerivWithinAt (h : LocalPaths S z) (hst : S ⊆ T) (ht : T ⊆ closure S)
    (hz : z ∈ T) (hf : ContinuousOn f T) (hD : ContinuousOn D T)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x) :
    HasFDerivWithinAt f (D z) T z := by
  obtain ⟨K,hK,hl⟩ := h.lipschitz
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let g := fun x => f x - D z x
  have hg : ContinuousOn g T := hf.sub (D z).continuous.continuousOn
  have hgd : ∀ x ∈ S, HasFDerivWithinAt g (D x - D z) S x :=
    fun x hx => (hd x hx).sub (D z).hasFDerivAt.hasFDerivWithinAt
  have hεK := div_pos hε hK
  have he : ∀ᶠ x in 𝓝[S] z, ‖D x - D z‖ ≤ ε / K := by
    have hD' : Tendsto D (𝓝[S] z) (𝓝 (D z)) := (hD z hz).mono hst
    filter_upwards [hD'.eventually (ball_mem_nhds _ hεK)] with x hx
    rw [← dist_eq_norm]
    exact (mem_ball.mp hx).le
  obtain ⟨δ,hδ,H⟩ := hl g (fun x => D x - D z) _ hεK.le hgd he
  rw [mul_div_cancel₀ _ hK.ne'] at H
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds z hδ)] with p hp hp'
  change ‖f p - f z - D z (p - z)‖ ≤ ε * ‖p - z‖
  have hrem : f p - f z - D z (p-z) = g p - g z := by
    unfold g
    rw [map_sub]
    abel
  rw [hrem,← dist_eq_norm,← dist_eq_norm]
  apply move hst ht hg ⟨hp,hp'⟩
  intro q hq
  rw [dist_comm,dist_comm q]
  apply move hst ht hg (show z ∈ T ∩ ball z δ from ⟨hz,mem_ball_self hδ⟩)
  exact fun x hx => H x hx q hq

end Kirchhoff.Weights.Domains.LocalPaths
