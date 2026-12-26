module

public import Weights.ConeSobolev

/-!
# Uniform bounds near a boundary patch

The bound depends continuously on the external parameter. Taking a
smaller ball of directions accommodates all the nearby interior points
with the same strictly positive volume.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.LocalCone

open Set MeasureTheory Filter Metric Cone
open scoped ContDiff Topology

variable {d : ℕ} {x₀ : Space d} {Ω U : Set (Space d)}
  {J : Set ℝ} {F : ℝ × Space d → ℝ}

private theorem spatial (h : ContDiffOn ℝ ∞ F (J ×ˢ Ω))
    {t : ℝ} (ht : t ∈ J) : ContDiffOn ℝ ∞ (fun x => F (t,x)) Ω :=
  h.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht,hx⟩)

/-- A locally uniform estimate, including a continuous majorant in time. -/
theorem local_bound (hc : LocalCone x₀ Ω U) (ho : IsOpen Ω) (hu : U ⊆ Ω)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω))
    (hl : ∀ w, L2Plot U J (fun t => partialWord w (fun x => F (t,x)))) :
    ∃ M : ℝ → ℝ, ContinuousOn M J ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ J, ∀ x ∈ Ω ∩ ball x₀ δ,
      ‖F (t,x)‖ ^ 2 ≤ M t := by
  obtain ⟨v,ε,hε,hcone⟩ := hc
  unfold L2Plot at hl
  choose a ha he using hl
  let D := closedBall v (ε/2)
  let K : ℝ := (‖v‖ + ε/2)^2
  have hD : IsCompact D := isCompact_closedBall _ _
  have hvol : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_closedBall_pos volume v (half_pos hε)).ne'
      hD.measure_lt_top.ne
  have hK : ∀ y ∈ D, ‖y‖ ^ 2 ≤ K := fun _ hy =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_mem_closedBall hy) 2
  let A : List (Fin d) → ℝ → ℝ := fun w t => ‖a w t‖ ^ 2
  have hA : ∀ w, ContinuousOn (A w) J := fun w => (ha w).continuousOn.norm.pow 2
  refine ⟨fun t => total K (fun w => A w t) / volume.real D,
    (continuousOn_total hA K).div_const _,ε,hε,?_⟩
  intro t ht x hx
  have hr : Rays x D Ω U :=
    ⟨hD,hu,hx.1,fun y hy => hcone x hx y (closedBall_subset_ball (half_lt_self hε) hy)⟩
  rw [Real.norm_eq_abs,sq_abs,le_div_iff₀ hvol,mul_comm]
  exact hr.sobolev ho (spatial hf ht) (sq_nonneg _) hK
    (a := fun w => a w t) (fun w _ => he w t ht)

theorem bounded (hc : LocalCone x₀ Ω U) (ho : IsOpen Ω) (hu : U ⊆ Ω)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω))
    (hl : ∀ w, L2Plot U J (fun t => partialWord w (fun x => F (t,x))))
    {t₀ : ℝ} (ht : t₀ ∈ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝[J ×ˢ Ω] (t₀,x₀), ‖F p‖ ≤ C := by
  obtain ⟨M,hM,δ,hδ,h⟩ := hc.local_bound ho hu hf hl
  refine ⟨|M t₀|+2,by positivity,?_⟩
  have hm : ∀ᶠ t in 𝓝[J] t₀, t ∈ J ∧ M t < M t₀ + 1 :=
    (eventually_mem_nhdsWithin).and
      ((hM t₀ ht).eventually (gt_mem_nhds (lt_add_one (M t₀))))
  have hx : ∀ᶠ x in 𝓝[Ω] x₀, x ∈ Ω ∩ ball x₀ δ :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ hδ))
  rw [nhdsWithin_prod_eq]
  filter_upwards [tendsto_fst.eventually hm,tendsto_snd.eventually hx] with p hp hq
  have he := h p.1 hp.1 p.2 hq
  change ‖F p‖ ^ 2 ≤ M p.1 at he
  nlinarith [hp.2,le_abs_self (M t₀),abs_nonneg (M t₀),sq_nonneg (‖F p‖ - 1)]

end Kirchhoff.Weights.Domains.LocalCone
