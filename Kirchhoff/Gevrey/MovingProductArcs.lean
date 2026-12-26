module

public import Kirchhoff.Gevrey.MovingProductVariation
public import Kirchhoff.Gevrey.MovingSpectrumControl

@[expose] public section

/-!
# From outward indexed factors to chronological arcs

Every subproduct of factors signed by the true expanding roots has the
same norm as the product divided by their positive moduli. This includes
a reversed half followed by its one central flight.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingProduct.Half

open Cascade Cascade.Products Cascade.HalfStay Cascade.Directions
open Cascade.BandTransport MovingSpectrum Finset Filter
open scoped Topology Classical

variable (H : Half) (d : Data)

theorem continuous_g {X : Type*} [TopologicalSpace X] {L : X → Half} {n : ℕ}
    (hc : ∀ x, (L x).count = n) (j : ℕ)
    (ha : Continuous (fun x => (L x).A j)) : Continuous (fun x => (L x).g d j) := by
  simp only [g,b,W,hc]
  by_cases hj : j < n
  · simp only [ite_eq_left hj]
    exact continuous_abs_root.comp ((ha.mul continuous_const).mul continuous_const)
  · simp only [ite_eq_right hj]
    exact continuous_const

theorem divisor_eq (r n : ℕ) : divisor (H.g d) r n = |divisor (H.b d) r n| := by
  induction n with
  | zero => simp
  | succ n ih => rw [divisor_succ, divisor_succ (H.b d), ih, abs_mul]; rfl

theorem norm_factors (r n : ℕ) :
    ‖segment (H.factors d) r n‖ =
      ‖segment (scaled H.A (H.g d)) r n‖ := by
  rw [factors, segment_scaled, segment_scaled, H.divisor_eq, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_abs]

theorem weight_eq : (H.arcs d).weight = |divisor (H.b d) 0 H.count| := by
  have he : (H.returns d).weight = |divisor (H.b d) 0 H.count| := H.divisor_eq d 0 H.count
  unfold arcs
  split <;> simp [he]

theorem signed_transfer :
    H.signed d = (divisor (H.b d) 0 H.count)⁻¹ • (H.arcs d).transfer := by
  unfold signed arcs
  split
  · rw [Arcs.transfer_append, Arcs.transfer_single, Arcs.transfer_reverse, factors,
      backwards_scaled]
    exact ContinuousLinearMap.ext (fun y => map_smul H.flight _ (backwards H.A 0 H.count y))
  · rw [factors, segment_scaled]
    rfl

theorem signed_eq :
    ∃ σ : ℝ, |σ| = 1 ∧ H.signed d = σ • ((H.arcs d).weight⁻¹ • (H.arcs d).transfer) := by
  have hp : 0 < |divisor (H.b d) 0 H.count| := by
    rw [← H.divisor_eq]
    exact divisor_pos (H.g_one d) _ _
  let b₀ := divisor (H.b d) 0 H.count
  refine ⟨|b₀| / b₀, ?_, ?_⟩
  · rw [abs_div, abs_abs, div_self hp.ne']
  · rw [H.signed_transfer, H.weight_eq, smul_smul]
    have he : |b₀| / b₀ * |b₀|⁻¹ = b₀⁻¹ := by
      rw [div_eq_mul_inv, mul_comm _ b₀⁻¹, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    rw [he]

theorem arcs_valid (ha : ∀ j, (H.A j).det = 1) (hf : d.out → H.flight.det = 1) :
    (H.arcs d).Valid := by
  have h : (H.returns d).Valid := ⟨ha, H.g_one d⟩
  unfold arcs
  split
  · exact h.reverse.append (Arcs.valid_single (hf ‹_›))
  · exact h

theorem arcs_bounded {C D : ℝ} (hc : 1 ≤ C) (hd : 1 ≤ D)
    (h : ∀ r k, r+k ≤ H.count → ‖segment (H.factors d) r k‖ ≤ C)
    (hf : d.out → ‖H.flight‖ ≤ D) : (H.arcs d).Bounded (D*C) := by
  have hb : (H.returns d).Bounded C := by
    intro r k hr
    change ‖segment (scaled H.A (H.g d)) r k‖ ≤ C
    rw [← H.norm_factors]
    exact h _ _ hr
  unfold arcs
  split
  · exact hb.reverse.append (Arcs.bounded_single hd (hf ‹_›)) hc hd
  · exact hb.mono (le_mul_of_one_le_left (zero_le_one.trans hc) hd)

end Kirchhoff.Gevrey.MovingProduct.Half
