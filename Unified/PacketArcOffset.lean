module

public import Unified.PacketArcDifference

@[expose] public section

/-!
# Summing the mixed error over a finite family of spectral packets

The bound depends on the sum of the active spectral widths and on
a weighted quadratic sum for the passive packets.  It is independent
of the number of passive labels.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (Control factor factor_nonneg packetSquare packetSquare_nonneg)
open scoped Classical

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T t D K : ℝ} {p : Packets σ r} {Z Y : ℝ → Packets σ r}
  {A : Finset ι} {a R : ι → ℝ}

def packetOffset (ν : ∀ j, Measure (Band (σ j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) (A : Finset ι) (Z : ℝ → Packets σ r) (t : ℝ) :=
  rigidity ν β Z t - (∑ j ∈ A, (central (Z t) j).1^2)

theorem packetOffset_eq (A : Finset ι) (Z : ℝ → Packets σ r) :
    packetOffset ν β A Z t =
      β + ((∑ j ∈ A, (position2 ν (Z t) j - (central (Z t) j).1^2)) +
        ∑ j ∈ Aᶜ, position2 ν (Z t) j) := by
  rw [packetOffset,rigidity,coefficient,← sum_position2,sum_sub_distrib,
    ← sum_add_sum_compl A (position2 ν (Z t))]
  ring

theorem OnArc.offset_mixed (h : OnArc ν β p Z (Icc 0 T))
    (g : OnArc ν β p Y (Icc 0 T)) (hc : Control H T (rigidity ν β Z))
    (hd : Control H T (rigidity ν β Y))
    (hp : dissipative ν p)
    (hr : ∀ j ∈ A, ∀ᵐ q ∂ν j, |(p j q).1| ≤ H)
    (hR : ∀ j ∉ A, ∀ᵐ q ∂ν j, |(p j q).1| ≤ R j)
    (ha : ∀ j ∈ A, ∀ᵐ q ∂ν j, ‖p j q - central p j‖ ≤ a j)
    (hz : ∀ j ∈ A, ∀ᵐ q ∂ν j, Marked H T (a j) Z j q)
    (hy : ∀ j ∈ A, ∀ᵐ q ∂ν j, Marked H T (a j) Y j q)
    (hY : ∀ j ∈ A, ∀ u ∈ Icc 0 T, ‖central (Y u) j‖ ≤ H)
    (hb : ∀ u ∈ Icc 0 T, |rigidity ν β Z u - rigidity ν β Y u| ≤ D)
    (hx : ∀ j ∈ A, ∀ u ∈ Icc 0 T, ‖central (Z u) j - central (Y u) j‖ ≤ D)
    (h0 : ∀ j ∈ A, ∀ q, Z 0 j q - Y 0 j q = central (Z 0) j - central (Y 0) j)
    (hP : ∀ j ∉ A, Z 0 j = Y 0 j) (ht : t ∈ Icc 0 T) :
    |packetOffset ν β A Z t - packetOffset ν β A Y t| ≤
      (packetSquare H T * (∑ j ∈ A, a j) +
        passivePacket H T * (∑ j ∈ Aᶜ, R j * ‖Y 0 j‖^2)) * D := by
  rw [packetOffset_eq,packetOffset_eq,add_sub_add_left_eq_sub,add_sub_add_comm,
    ← sum_sub_distrib,← sum_sub_distrib,add_mul,mul_sum,mul_sum,sum_mul,sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj =>
      h.position_mixed g hc (hp j) (hr j hj) (ha j hj) (hz j hj) (hy j hj)
        (hY j hj) hb (hx j hj) (h0 j hj) ht)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj =>
    h.passive_mixed g hc hd (hp j) (hR j (mem_compl.mp hj)) hb (hP j (mem_compl.mp hj)) ht)


def packetCeiling (H T : ℝ) := H + peak H T H 2

def packetWidth (H T : ℝ) := 2 + spreadCost H T 2 H 2

theorem packetCeiling_ge (hH : 0 ≤ H) (T : ℝ) : H ≤ packetCeiling H T := by
  have := factor_nonneg hH T
  exact le_add_of_nonneg_right (by unfold peak; positivity)

theorem packetWidth_ge (hH : 0 ≤ H) (hT : 0 ≤ T) : 2 ≤ packetWidth H T := by
  have := factor_nonneg hH T
  exact le_add_of_nonneg_right (by unfold spreadCost; positivity)

theorem OnArc.marked_packet (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z))
    {j : ι} {q : Band (σ j) (r j)}
    (hp : 0 ≤ (p j q).2) (hσ : 0 ≤ (central p j).2)
    (h0 : ‖central (Z 0) j‖ ≤ H)
    (hg : ‖oscillation (Z 0) j‖ ≤ 2*tolerance (r j))
    (hb : ‖p j q - central p j‖ ≤ 2*tolerance (r j)) :
    Marked (packetCeiling H T) T (packetWidth H T * tolerance (r j)) Z j q := by
  have hH := hc.pos.le
  have hT := hc.time
  have hf := factor_nonneg hH T
  have hτ := (tolerance_pos (r j)).le
  intro u hu
  constructor
  · refine (h.peak hc hp hu).trans (le_trans ?_ (le_add_of_nonneg_left hH))
    exact mul_le_mul_of_nonneg_left (add_le_add h0 (hg.trans
      (mul_le_of_le_one_right zero_le_two (tolerance_le_one _)))) hf
  refine (h.spread hc hp hσ hb hu).trans ?_
  have hv := mul_le_mul_of_nonneg_left (add_le_add hg
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h0 hf)
        (show 0 ≤ 2*tolerance (r j)*H+2*tolerance (r j) by positivity)) hT)) hf
  refine hv.trans ?_
  rw [packetWidth,add_mul (2:ℝ) (spreadCost H T 2 H 2)]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg zero_le_two hτ))
  unfold spreadCost
  exact le_of_eq (by ring)

end Kirchhoff.Weights.Cluster
