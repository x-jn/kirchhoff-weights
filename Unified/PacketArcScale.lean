module

public import Unified.PacketArcNominal
public import Weights.ClusterRadius

@[expose] public section

/-!
# One scale for all supports of a fixed waiting family

The mixed derivative of the passive displacement is paid by a single
frequency moment of the squared cutoff. The marked roots use the
unweighted quadratic tail.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Filter Cascade Weights.Cluster Restore
open Damping.Waits (cutoff freq_pos)
open Damping.Arcs (ceiling ceiling_ge packetSquare packetSquare_nonneg)
open Kirchhoff.Terminal.GaussianMajorant (summable_labels tsum_labels)
open scoped Classical

variable {a R α A H T ψ K : ℝ} {S : ℕ → ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

structure ArcScale (a R α A H T ψ : ℝ) (S : ℕ → ℝ) : Prop where
  root : ∀ M : ℕ, (2*(4:ℝ)+2) *
      (∑ j : support M, tolerance (Damping.Waits.freq R a j.val.1)) +
      (∑ j : support M, cutoff α S j.val.1 ^ 2) ≤ ψ
  offset : ∀ M : ℕ, ∀ I : Finset Label,
    Arc.PacketFace.passiveRate H T I
      (fun j : support M => Damping.Waits.freq R a j.val.1)
      (fun j => A * Damping.Waits.freq R a j.val.1)
      (fun j => cutoff α S j.val.1) ≤ ψ

private theorem frequency_sum (h : Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (hψ : 0 < ψ) (hK : 0 ≤ K) :
    ∀ᶠ R : ℝ in atTop, ∀ I : Finset Label,
      K * (∑ j : I, Damping.Waits.freq R a j.val.1 * cutoff α (𝒮 R) j.val.1 ^ 2) ≤ ψ := by
  obtain ⟨hs,ht⟩ := h.moments hα 1 (show (0:ℝ) < 2 by norm_num)
  have hh := (ht.const_mul 2).const_mul K
  simp only [mul_zero] at hh
  filter_upwards [h.schedules,hs,hh.eventually_le_const hψ] with R hR hsum hsmall I
  have hp := hR.moment_nonneg α 1 2
  rw [← tsum_labels hsum hp] at hsmall
  rw [Finset.sum_coe_sort I (fun j => Damping.Waits.freq R a j.1 * cutoff α (𝒮 R) j.1 ^ 2)]
  have hi := (summable_labels hsum hp).sum_le_tsum I (fun i _ => hp i.1)
  simpa only [Stage.moment,pow_one,Real.rpow_two] using
    (mul_le_mul_of_nonneg_left hi hK).trans hsmall

private theorem passive_price {M : ℕ} {r ε : support M → ℝ}
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hr : ∀ j, 0 ≤ r j) (I : Finset Label)
    (hx : packetSquare (packetCeiling (ceiling H) T) T * packetWidth (ceiling H) T *
      (∑ j, tolerance (r j)) ≤ ψ/2)
    (hy : (passivePacket (packetCeiling (ceiling H) T) T * (4*A)) *
      (∑ j, r j * ε j ^ 2) ≤ ψ/2) :
    Arc.PacketFace.passiveRate H T I r (fun j => A * r j) ε ≤ ψ := by
  have hp := passivePacket_nonneg ((hH.trans (ceiling_ge hH)).trans
    (packetCeiling_ge (hH.trans (ceiling_ge hH)) T)) hT
  rw [Arc.PacketFace.passiveRate,offsetRate,← mul_assoc]
  refine (add_le_add hx ?_).trans_eq (add_halves ψ)
  rw [mul_assoc _ (4*A),mul_assoc (4 : ℝ),Finset.mul_sum] at hy
  refine le_trans ?_ hy
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hp
  simp only [mul_assoc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => mul_nonneg hA (mul_nonneg (hr j) (sq_nonneg _)))

theorem Family.arc_scale (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hψ : 0 < ψ) :
    ∀ᶠ R in atTop, ArcScale a R α A H T ψ (𝒮 R) := by
  have hk := hH.trans (ceiling_ge hH)
  have hl := hk.trans (packetCeiling_ge hk T)
  have hW := zero_le_two.trans (packetWidth_ge hk hT)
  have hX := mul_nonneg (packetSquare_nonneg hl hT) hW
  have hY := mul_nonneg (passivePacket_nonneg hl hT) (show 0 ≤ 4*A by positivity)
  filter_upwards [h.schedules,eventual_band_sum h.growth (half_pos hψ)
    (show 0 ≤ 2*(4:ℝ)+2 by norm_num),eventual_cut_sum h hα (half_pos hψ) zero_le_one,
    eventual_band_sum h.growth (half_pos hψ) hX,
    frequency_sum h hα (half_pos hψ) hY] with R hb hc hd hx hy
  constructor
  · intro M
    have ht := hd (support M)
    rw [one_mul] at ht
    exact (add_le_add (hc _) ht).trans_eq (add_halves _)
  exact fun M I => passive_price hH hT hA
    (fun j => (Damping.Waits.freq_pos hb.rpos hb.apos _).le) I (hx _) (hy _)

end Kirchhoff.Unified.Stage
