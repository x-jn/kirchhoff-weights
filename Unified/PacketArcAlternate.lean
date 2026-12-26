module

public import Unified.PacketArcNominal
public import Unified.PacketArcNearby

@[expose] public section

/-!
# Stopping a fresh trajectory after changing an old active chart

The construction solves the full packet equations for a prescribed
initial section. The exterior data enter through the initial load
and the bounds on the initial packet radii.
-/

noncomputable section
namespace Kirchhoff.Unified.Arc

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (Active Aligned ceiling Reference Radius sample start boost)
open Stage.Restore (support)
open Stage.Restore.Clock.PacketSystem (offsetLimit)
open scoped Classical

variable {M : ℕ} {A : Finset Label} {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {H T τ u σ m β θ E δ ψ ρ : ℝ} {i l : A}
  {Z : ℝ → Packets D r} {η : Label → ℝ}
  {x : Modal.Mark.Chart ↥A} {y v : Label → ℝ → ℝ}
  {z : support M → Pair} {f : Packets D r} {L ε : support M → ℝ}

local notation "P₀" => Weights.Cluster.phase D r ρ

theorem active_envelope
    (b : Weights.Cluster.Profile ν β H T (excess L) P₀)
    (h : OnArc ν β P₀ Z (Icc 0 T))
    (hH : 2 ≤ H) (hL : ∀ j, 1 ≤ L j)
    (h0 : Z 0 = assemble z f)
    (hu : energy ν β z f ≤ H) (hf : f ∈ Candidate.Tube D r)
    (hs : boost H T * (ceiling H * (4 * initialBudget L (fun j => tolerance (r j)) z)) ≤ 1)
    (hA : A ⊆ support M) (hc : A.card ≤ 3) (hρ : |ρ| ≤ 1)
    (hp : ∀ j ∈ A, |byLabel (rate P₀) j| ≤ H)
    (hd : ∀ j ∈ A, byLabel (drag P₀) j ∈ Icc 0 H)
    (hz : ∀ j ∉ retained M A, ‖z j‖ ≤ ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j) :
    Active A (ceiling H) T (byLabel (rate P₀)) (byLabel (drag P₀))
      (rigidity ν β Z) (byLabel (position Z)) (byLabel (Weights.Cluster.velocity Z)) ∧
    ∀ t ∈ Icc 0 T, |rigidity ν β Z t - Damping.Arcs.mass A (byLabel (position Z)) t - β| ≤
      offsetLimit H T r ε := by
  have h₁ (j : support M) (hj : j ∈ retained M A) : |rate P₀ j| ≤ H := by
    simpa only [byLabel_apply] using hp j.val ((mem_retained j).mp hj)
  have h₂ (j : support M) (hj : j ∈ retained M A) : drag P₀ j ∈ Icc 0 H := by
    simpa only [byLabel_apply] using hd j.val ((mem_retained j).mp hj)
  constructor
  · exact active_labels hA (h.active b hH hL h0 hu hf hs ((retained_card hA).trans_le hc) h₁ h₂)
  intro t ht
  have hb := b.control h (by rwa [h0,energy_assemble])
    (by rw [h0]; exact b.initial_load hu hf hL hs)
  have hs' (j : support M) (hj : j ∈ retained M A) : 0 ≤ (central P₀ j).2 := by
    have hd' : 0 ≤ (central P₀ j).2 / 2 := (h₂ j hj).1
    linarith only [hd']
  have hv := h.offset hb b.damp (width := fun j => Weights.Cluster.radius (r j) * |ρ|) hs'
    (fun j _ => Filter.Eventually.of_forall (phase_oscillation D r ρ j)) ht
  rw [h0] at hv
  rw [mass_labels hA]
  refine hv.trans ((offsetCost_le hb.pos.le b.time hb.pos.le hρ hf
    (fun j _ => b.initial_marked hH hL hu hf hs j) hz he).trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => sq_nonneg (ε j))) (by positivity))

theorem stop_alternate
    (b : Weights.Cluster.Profile ν β H T (excess L) P₀)
    (h : OnArc ν β P₀ Z (Icc 0 T))
    (hH : 2 ≤ H) (hL : ∀ j, 1 ≤ L j)
    (h0 : Z 0 = assemble z f)
    (hu : energy ν β z f ≤ H) (hf : f ∈ Candidate.Tube D r)
    (hs : boost H T * (ceiling H * (4 * initialBudget L (fun j => tolerance (r j)) z)) ≤ 1)
    (hA : A ⊆ support M) (hc : A.card ≤ 3) (hρ : |ρ| ≤ 1)
    (hp : ∀ j ∈ A, |byLabel (rate P₀) j| ≤ H)
    (hd : ∀ j ∈ A, byLabel (drag P₀) j ∈ Icc 0 H)
    (hz : ∀ j ∉ retained M A, ‖z j‖ ≤ ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j)
    (href : Reference A β H T E θ δ τ u σ m η y v i l x)
    (hr : Radius β E δ H T u m ψ) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hfq : ∀ j ∈ A, |byLabel (rate P₀) j - η j| ≤ ψ)
    (hdrag : ∀ j ∈ A, byLabel (drag P₀) j ≤ ψ)
    (hpos : ∀ j ∈ A, 0 < byLabel (rate P₀) j)
    (hoff : offsetLimit H T r ε ≤ ψ)
    (hinit : ‖projected (labelIndex hA) (central (Z 0)) - start i θ β E x‖ ≤
      alignLimit β E δ H T ψ) :
    ∃ t, PacketFace A (ceiling H) T τ u σ m l ν β P₀ Z t := by
  obtain ⟨ha,hx⟩ := active_envelope b h hH hL h0 hu hf hs hA hc hρ hp hd hz he
  obtain ⟨hw,_,hpair,hvel⟩ := alignLimit_bounds hr href.ideal.beta.le hE hδ b.time
  have hsample : sample A (byLabel (position Z)) (byLabel (Weights.Cluster.velocity Z)) 0 =
      projected (labelIndex hA) (central (Z 0)) := by
    apply Prod.ext <;> funext j
    · exact congrFun (byLabel_apply (position Z) (labelIndex hA j)) 0
    exact congrFun (byLabel_apply (Weights.Cluster.velocity Z) (labelIndex hA j)) 0
  rw [← hsample,← href.initial] at hinit
  have halt : Aligned A T (alignLimit β E δ H T ψ) (byLabel (rate P₀))
      (byLabel (drag P₀)) η 0 (rigidity ν β Z) (Damping.Arcs.stiffness A β y)
      (byLabel (position Z)) (byLabel (Weights.Cluster.velocity Z)) y v := by
    refine ⟨hr.pos.le.trans hw,fun j hj => (hfq _ hj).trans hw,?_,
      Damping.Arcs.sample_deviation hinit,?_⟩
    · intro j hj
      rw [Pi.zero_apply,sub_zero,abs_of_nonneg (hd j hj).1]
      exact (hdrag _ hj).trans hw
    intro t ht
    rw [Damping.Arcs.stiffness,add_sub_cancel_right]
    exact (hx t ht).trans (hoff.trans hw)
  obtain ⟨t,ht,_⟩ := halt.hit ha (href.ideal.ideal_active hc) l.property href.gate
    href.zero href.speed href.width hpair hvel
  exact ⟨t,hA,h,ha,ht,hpos⟩

end Kirchhoff.Unified.Arc
