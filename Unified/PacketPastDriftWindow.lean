module

public import Unified.PacketSampleSource
public import Damping.SparseBox
public import Damping.SpectralOldMoment
public import Weights.ClusterClock
public import Unified.StageSmall

@[expose] public section

/-!
# Inputs for both coordinates of the source drift

The same loss moment used for the trial bounds pays for the passive
frequency sum. The active drag uses the launch edge, including when
the trajectory stops at the next middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Finset Cascade Damping.Waits
open Weights.Cluster (timeUnit spectralParam)

variable {a R α H A B β C : ℝ} {U S W : ℕ → ℝ}
    {γ : ℝ → ℝ} {ω : Label → ℝ}

theorem Loss.Moments.packet_one (hm : Loss.Moments a R α C S) (hC : 1 ≤ C)
    (hw : Schedule a R U S W) (I : Finset Label) :
    ∑ j : I, Damping.Waits.freq R a j.val.1 * cutoff α S j.val.1 ≤ 1 := by
  let p := fun n => Damping.Waits.freq R a n * cutoff α S n
  have hp (l : ℕ) : 0 ≤ p l := mul_nonneg (Damping.Waits.freq_pos hw.rpos hw.apos l).le (cutoff_pos ..).le
  have hs := Loss.sum_labels p hp (fun i (hi : i ∈ I) => mem_image_of_mem Prod.fst hi)
  rw [← sum_coe_sort] at hs
  have ha : 0 ≤ ∑ l ∈ I.image Prod.fst, p l := sum_nonneg fun _ _ => hp _
  exact hs.trans ((mul_le_mul_of_nonneg_right (by linarith only [hC] : 2 ≤ 4*C) ha).trans
    (hm.scale _))

namespace Restore.Clock

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}

omit [NeZero p] in
theorem packetActive_card (e : Fin M) : (packetActive e).card ≤ 3 := by
  have hs : (packetActive e).image Subtype.val ⊆ activeAt e.val := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact mem_packetActive.mp hk
  have hc := card_le_card hs
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  exact hc.trans (by rw [Cascade.active_card]; split <;> decide)

theorem active_drag_at (hf : Damping.Sparse.FrequencyBox a R β A B H ω γ U c.short c.long)
    (e : Fin M) {i i' : c.Time e} (hi : i'.val = i.val+1)
    (j : support M) (hj : j ∈ packetActive e) :
    |(spectralParam β γ (ω j.val)).2 * timeUnit a R c.short c.long c.out (c.stamp e i)| ≤
      2*radius a R U c.short c.long c.out (c.stamp e i) := by
  have h := hf.boxes M e.val
  have hs := h.sign _ j.property
  have hd := scaled_damping_le h.upper hs (h.drag _ j.property _
    (h.near _ (mem_packetActive.mp hj)))
  have hk := nodeGen_of_edge c.short c.long c.out (c.stamp_mem e i).1 (c.stamp_lt hi)
  have hv := (inv_pos.mpr (Damping.Waits.freq_pos h.schedule.rpos h.schedule.apos (e.val/4))).le
  simp only [timeUnit,radius,err,hk,div_eq_mul_inv,spectralParam]
  rw [← mul_assoc 2 (U _)]
  rw [abs_of_nonneg (by positivity),mul_assoc 2 (Real.sqrt β)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd zero_le_two) hv

end Restore.Clock
end Kirchhoff.Unified.Stage
