module

public import Weights.ClusterSpread
public import Damping.ArcsActive

@[expose] public section

/-!
# The stiffness outside the marked active oscillators

The offset is bounded by a sum over passive packets and one error for
each active mark. This comparison uses positivity of the damping only
on the probability laws and at those marks.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (Control factor factor_nonneg phase_sq_sub)
open scoped Classical

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T t b : ℝ} {p : Packets σ r} {Z : ℝ → Packets σ r}

def markError (H T b a κ : ℝ) :=
  2 * peak H T a κ * spreadCost H T b a κ

theorem OnArc.position_error (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) {j : ι}
    (hp : ∀ᵐ q ∂ν j, 0 ≤ (p j q).2) (hσ : 0 ≤ (central p j).2)
    (hb : ∀ᵐ q ∂ν j, ‖p j q - central p j‖ ≤ b) (ht : t ∈ Icc 0 T) :
    |position2 ν (Z t) j - (central (Z t) j).1^2| ≤
      markError H T b ‖central (Z 0) j‖ ‖oscillation (Z 0) j‖ := by
  let a := (central (Z t) j).1^2
  have ha : average (ν j) (ContinuousMap.const _ a) = a := by
    rw [average_apply]
    simp
  change |position2 ν (Z t) j - a| ≤ _
  rw [position2,← ha,← map_sub]
  apply average_ae_bound
  filter_upwards [hp,hb] with q hq hq'
  have hs := add_le_add (h.peak hc hq ht) (h.peak hc (q := centre σ r j) hσ ht)
  rw [← two_mul] at hs
  have hv := phase_sq_sub (X := (Z t j q).1) (V := (Z t j q).2)
    (Y := (central (Z t) j).1) (W := (central (Z t) j).2) hs (h.spread hc hq hσ hq' ht)
  change |(Z t j q).1 * (Z t j q).1 - a| ≤ _
  rw [← sq]
  exact hv.1

theorem OnArc.passive_position (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) {j : ι}
    (hp : ∀ᵐ q ∂ν j, 0 ≤ (p j q).2) (ht : t ∈ Icc 0 T) :
    |position2 ν (Z t) j| ≤ (factor H T * ‖Z 0 j‖)^2 := by
  apply average_ae_bound
  filter_upwards [hp] with q hq
  have hv := ((Damping.Arcs.le_amp_fst (Z t j q).1 (Z t j q).2).trans
    (h.amplitude hc hq ht)).trans (mul_le_mul_of_nonneg_left
      ((Z 0 j).norm_coe_le_norm q) (factor_nonneg hc.pos.le T))
  change |(Z t j q).1 * (Z t j q).1| ≤ _
  rw [abs_mul,sq]
  exact mul_self_le_mul_self (abs_nonneg _) hv

def offsetCost (A : Finset ι) (H T : ℝ) (b : ι → ℝ) (z : Packets σ r) :=
  (∑ j ∈ A, markError H T (b j) ‖central z j‖ ‖oscillation z j‖) +
    ∑ j ∈ Aᶜ, (factor H T * ‖z j‖)^2

theorem OnArc.offset (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hp : dissipative ν p)
    {A : Finset ι} {width : ι → ℝ}
    (hσ : ∀ j ∈ A, 0 ≤ (central p j).2)
    (hb : ∀ j ∈ A, ∀ᵐ q ∂ν j, ‖p j q - central p j‖ ≤ width j)
    (ht : t ∈ Icc 0 T) :
    |rigidity ν β Z t - (∑ j ∈ A, (central (Z t) j).1^2) - β| ≤
      offsetCost A H T width (Z 0) := by
  have he : rigidity ν β Z t - (∑ j ∈ A, (central (Z t) j).1^2) - β =
      (∑ j ∈ A, (position2 ν (Z t) j - (central (Z t) j).1^2)) +
        ∑ j ∈ Aᶜ, position2 ν (Z t) j := by
    rw [rigidity,coefficient,← sum_position2,sum_sub_distrib,
      ← sum_add_sum_compl A (position2 ν (Z t))]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj =>
      h.position_error hc (hp j) (hσ j hj) (hb j hj) ht)
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun j _ => h.passive_position hc (hp j) ht)

end Kirchhoff.Weights.Cluster
