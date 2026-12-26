module

public import Weights.ConeExtension
public import Weights.ConeUnique
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous extensions of all mixed derivatives

The full iterated Fréchet derivative on the spatial closure agrees
with the interior derivative. Its boundary value is the joint limit
as time varies within J and spatial points approach the boundary from Ω.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains

open Set Filter
open scoped ContDiff Topology

variable {d : ℕ} {Ω T : Set (Space d)} {J : Set ℝ} {F G : ℝ × Space d → ℝ}

namespace Cone.Family

theorem unique_target (h : Family Ω T J F) : UniqueDiffOn ℝ (J ×ˢ T) := by
  apply h.unique.prod
  intro x hx
  by_cases hi : x ∈ Ω
  · exact (h.isOpen.uniqueDiffWithinAt hi).mono h.inner
  · obtain ⟨U,_,hu,hc,_⟩ := h.patch x ⟨hx,hi⟩
    exact (hc.unique hu (h.outer hx)).mono_closure (closure_mono h.inner)

theorem unique_lift (h : Family Ω T J F) (hg : ContinuousOn G (J ×ˢ T))
    (he : EqOn G F (J ×ˢ Ω)) : EqOn G (lifted Ω J F) (J ×ˢ T) := by
  apply (he.trans h.agree.symm).of_subset_closure hg h.continuous
  · exact fun _ hp => ⟨hp.1,h.inner hp.2⟩
  · rw [closure_prod_eq]
    exact fun _ hp => ⟨subset_closure hp.1,h.outer hp.2⟩

theorem derivatives (h : Family Ω T J F) (hg : ContDiffOn ℝ ∞ G (J ×ˢ T))
    (he : EqOn G F (J ×ˢ Ω)) (n : ℕ) :
    ContinuousOn (iteratedFDerivWithin ℝ n G (J ×ˢ T)) (J ×ˢ T) ∧
    EqOn (iteratedFDerivWithin ℝ n G (J ×ˢ T))
      (iteratedFDerivWithin ℝ n F (J ×ˢ Ω)) (J ×ˢ Ω) ∧
    ∀ p ∈ J ×ˢ T, Tendsto (iteratedFDerivWithin ℝ n F (J ×ˢ Ω))
      (𝓝[J ×ˢ Ω] p) (𝓝 (iteratedFDerivWithin ℝ n G (J ×ˢ T) p)) := by
  have hsub : J ×ˢ Ω ⊆ J ×ˢ T := fun _ hp => ⟨hp.1,h.inner hp.2⟩
  have hcont := hg.continuousOn_iteratedFDerivWithin (m := n) (by simp) h.unique_target
  have hag : EqOn (iteratedFDerivWithin ℝ n G (J ×ˢ T))
      (iteratedFDerivWithin ℝ n F (J ×ˢ Ω)) (J ×ˢ Ω) := by
    intro p hp
    rw [← iteratedFDerivWithin_subset hsub (h.unique.prod h.isOpen.uniqueDiffOn)
      h.unique_target (contDiffOn_infty.mp hg n) hp]
    exact iteratedFDerivWithin_congr he hp n
  exact ⟨hcont,hag,fun p hp => ((hcont p hp).mono hsub).tendsto.congr'
    hag.eventuallyEq_nhdsWithin⟩

/-- On compact spatial sets the mixed derivatives vary uniformly in
space as the time parameter approaches any given time in J. -/
theorem uniform_derivatives (h : Family Ω T J F) (hg : ContDiffOn ℝ ∞ G (J ×ˢ T))
    {K : Set (Space d)} (hk : IsCompact K) (hst : K ⊆ T) (n : ℕ) {t : ℝ} (ht : t ∈ J) :
    TendstoUniformlyOn (fun s x => iteratedFDerivWithin ℝ n G (J ×ˢ T) (s,x))
      (fun x => iteratedFDerivWithin ℝ n G (J ×ˢ T) (t,x)) (𝓝[J] t) K := by
  have hc := hg.continuousOn_iteratedFDerivWithin (m := n) (by simp) h.unique_target
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨V,hV,hclose⟩ := hk.mem_uniformity_of_prod
    (f := fun s x => iteratedFDerivWithin ℝ n G (J ×ˢ T) (s,x))
    (hc.mono (prod_mono (Subset.refl _) hst)) ht (Metric.dist_mem_uniformity hε)
  filter_upwards [hV] with s hs
  intro x hx
  rw [dist_comm]
  exact hclose s hs x hx

end Cone.Family

/-- A single representative, with all orders of spacetime derivatives
extending jointly and their traces given by limits along the domain. -/
theorem extend_with_all_derivatives (hΩ : IsOpen Ω) (hJ : Convex ℝ J)
    (hJ' : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω))
    (hcone : ∀ x₀ ∈ frontier Ω, ∃ U, IsOpen U ∧ U ⊆ Ω ∧ LocalCone x₀ Ω U ∧
      ∀ w, L2Plot U J (fun t => partialWord w (fun x => F (t,x)))) :
    ∃ G : ℝ × Space d → ℝ, ContDiffOn ℝ ∞ G (J ×ˢ closure Ω) ∧ EqOn G F (J ×ˢ Ω) ∧
      ∀ n : ℕ, ContinuousOn (iteratedFDerivWithin ℝ n G (J ×ˢ closure Ω)) (J ×ˢ closure Ω) ∧
      EqOn (iteratedFDerivWithin ℝ n G (J ×ˢ closure Ω))
        (iteratedFDerivWithin ℝ n F (J ×ˢ Ω)) (J ×ˢ Ω) ∧
      ∀ p ∈ J ×ˢ closure Ω, Tendsto (iteratedFDerivWithin ℝ n F (J ×ˢ Ω))
        (𝓝[J ×ˢ Ω] p) (𝓝 (iteratedFDerivWithin ℝ n G (J ×ˢ closure Ω) p)) := by
  have h := Cone.Family.full hΩ hJ hJ' hf hcone
  exact ⟨_,h.lift_smooth,h.agree,h.derivatives h.lift_smooth h.agree⟩

/-- At a single boundary point, every order of the iterated Fréchet
derivative has a joint limit. No other boundary points enter the hypotheses. -/
theorem derivatives_at_cone (hΩ : IsOpen Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω)) {x₀ : Space d} (hx : x₀ ∈ closure Ω)
    {U : Set (Space d)} (ho : IsOpen U) (hu : U ⊆ Ω) (hc : LocalCone x₀ Ω U)
    (hl : ∀ w, L2Plot U J (fun t => partialWord w (fun x => F (t,x)))) :
    ∃ G : ℝ × Space d → ℝ, ContDiffOn ℝ ∞ G (J ×ˢ insert x₀ Ω) ∧ EqOn G F (J ×ˢ Ω) ∧
      ∀ n : ℕ, ContinuousOn (iteratedFDerivWithin ℝ n G (J ×ˢ insert x₀ Ω))
        (J ×ˢ insert x₀ Ω) ∧
      EqOn (iteratedFDerivWithin ℝ n G (J ×ˢ insert x₀ Ω))
        (iteratedFDerivWithin ℝ n F (J ×ˢ Ω)) (J ×ˢ Ω) ∧
      ∀ t ∈ J, Tendsto (iteratedFDerivWithin ℝ n F (J ×ˢ Ω)) (𝓝[J ×ˢ Ω] (t,x₀))
        (𝓝 (iteratedFDerivWithin ℝ n G (J ×ˢ insert x₀ Ω) (t,x₀))) := by
  have h := Cone.Family.point hΩ hJ hJ' hf hx ho hu hc hl
  refine ⟨_,h.lift_smooth,h.agree,?_⟩
  intro n
  obtain ⟨hs,he,hl⟩ := h.derivatives h.lift_smooth h.agree n
  exact ⟨hs,he,fun t ht => hl _ ⟨ht,mem_insert _ _⟩⟩

end Kirchhoff.Weights.Domains
