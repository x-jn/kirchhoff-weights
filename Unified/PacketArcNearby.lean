module

public import Unified.PacketArcIdeal
public import Weights.ClusterRadius

@[expose] public section

/-!
# Nearby section parameters and ideal comparison flights

A change in beta is represented by the position offset X. The
velocity offset V also pays for the potential of X. Both signs
of the marked velocity are allowed.
-/

noncomputable section
namespace Kirchhoff.Unified.Arc

open Damping.Arcs
open Weights.Cluster (alignLimit alignLimit_bounds)

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {β E H T θ δ τ u σ m ψ : ℝ}
    {i l : A} {η : ι → ℝ} {y v : ι → ℝ → ℝ} {x b : Modal.Mark.Chart ↥A}
    {β' E' : ℝ}

private theorem parameter_allowance (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hψ : ψ ≤ 1) (hX : |β'-β| ≤ ψ) (hY : |E'-E| ≤ ψ) :
    |E-E'-potential β (β'-β)| ≤ 3*ψ := by
  have hp := (abs_nonneg _).trans hX
  have hu := (mul_le_mul hβ₁ hX (abs_nonneg _) zero_le_one).trans_eq (one_mul ψ)
  have hq := (mul_le_mul hX (hX.trans hψ) (abs_nonneg _) hp).trans_eq (mul_one ψ)
  have hv : |potential β (β'-β)| ≤ 2*ψ := by
    unfold potential
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg hβ,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_pow,sq]
    linarith only [hu,hq,hp]
  rw [abs_sub_comm] at hY
  exact (abs_sub _ _).trans ((add_le_add hY hv).trans_eq (by ring))


theorem ideal_margin
    (r : Reference A β H T E θ δ τ u σ m η y v i l b)
    (hc : A.card ≤ 3) (hE : 0 ≤ E) (hr : Radius β E δ H T u m ψ)
    (hg : ∀ j, j ≠ i → ‖x j - b j‖ ≤ 2*ψ) :
    δ^2 ≤ Modal.Mark.margin β E 0 0 i x := by
  have hp := hr.pos
  have h := hr.small 0 ⟨le_rfl,by positivity⟩
  exact margin_positive (by simpa using hc) r.ideal.beta.le hE (by positivity)
    h.scale.le r.margin h.chart.le hg

theorem ideal_nearby
    (r : Reference A β H T E θ δ τ u σ m η y v i l b)
    (hc : A.card ≤ 3) (hθ : |θ| = 1) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hβ₁ : β ≤ 1) (hr : Radius β E δ H T u m ψ)
    (hg : ∀ j, j ≠ i → ‖x j - b j‖ ≤ 2*ψ)
    (hX : |β'-β| ≤ ψ) (hY : |E'-E| ≤ ψ) (hk : 1 ≤ H*β') (hb : β' ≤ H) :
    Nonempty (IdealStop A H T τ u σ m β' E' θ i l η x) := by
  have hβ := r.ideal.beta.le
  have hp := hr.pos
  have h := hr.small (3*ψ) ⟨by positivity,le_rfl⟩
  have hX' : |β'-β| ≤ 3*ψ := hX.trans (by linarith only [hp])
  have hY' := parameter_allowance hβ hβ₁ (by linarith only [h.one,hp]) hX hY
  have hx := ideal_margin r hc hE hr hg
  have hbp : 0 < β' := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans r.ideal.one) hn))
      (zero_lt_one.trans_le hk)
  have hu : E' ≤ H := by linarith only [h.gap,(abs_le.mp hY).2]
  have hw : δ^2 ≤ Modal.Mark.margin β E 0 0 i b := by linarith only [r.margin,sq_nonneg δ]
  have ha := section_entry (by simpa using hc : Fintype.card ↥A ≤ 3) hθ hβ hE hδ
    (show 0 ≤ 2*ψ by positivity) h.one.le h.root.le hx hw hg hX'
    (E' := E) (V := E-E'-potential β (β'-β)) (by simpa using hY')
  have hmargin : 0 ≤ Modal.Mark.margin β' E' 0 0 i x := by
    have he : Modal.Mark.margin β' E' 0 0 i x =
        Modal.Mark.margin β E (-(β'-β)) (-(E-E'-potential β (β'-β))) i x := by
      unfold Modal.Mark.margin potential
      dsimp only
      ring
    rw [he]
    have hm := Gevrey.EventDiff.passive_small hβ hE ((sq_nonneg _).trans hx) hX' hY' h.one.le
    linarith only [(abs_le.mp hm).1,hx,h.root,sq_nonneg δ]
  obtain ⟨hp',hbound,hs,hv⟩ := alignLimit_bounds hr hβ hE hδ r.ideal.time
  refine IdealStop.of_reference r hc hθ hbp hb hk hu hmargin (hX.trans hp') ?_ hs hv
  have hfit := ha.fit
  rw [sectionLift_parameter,show β+(β'-β) = β' by ring,
    show E-(E-E'-potential β (β'-β))-potential β (β'-β) = E' by ring] at hfit
  refine (norm_sub_le_norm_sub_add_norm_sub _ (start i θ β E x) _).trans
    ((add_le_add hfit ha.gap').trans ?_)
  rw [← mul_add]
  exact (le_add_of_nonneg_left hp.le).trans hbound

end Kirchhoff.Unified.Arc
