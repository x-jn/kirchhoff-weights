module

public import Kirchhoff.Gevrey.MovingSpectrumSamples
public import Kirchhoff.Gevrey.MovingProductData

@[expose] public section

/-!
# Paired comparisons for moving half-stays

Matched returns may have different indices. The next estimates separate
the error in the physical return from the change in nominal tail.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Directions Filter MovingProduct
open scoped Topology

variable {d : HalfStay.Data} {δ C : ℝ} {H G : Half} {j k : ℕ}

theorem half_sample (d : HalfStay.Data) (hj : j < H.count) :
    H.W d j = sample d j (H.A j) := ite_eq_left hj

theorem Samples.half_angle (h : Samples d δ C) (hj : j < H.count) (hk : k < G.count)
    (ha : ‖H.A j - d.A j‖ ≤ δ) (hb : ‖G.A k - d.A k‖ ≤ δ) :
    |Elliptic.angle (H.W d j) - Elliptic.angle (G.W d k)| ≤
      C * (‖H.A j-G.A k‖ + ‖d.A j-d.A k‖) := by
  rw [half_sample d hj, half_sample d hk]
  exact h.angle ha hb

theorem Samples.half_angle_same (h : Samples d δ C) (hj : j < H.count) (hk : j < G.count)
    (ha : ‖H.A j - d.A j‖ ≤ δ) (hb : ‖G.A j - d.A j‖ ≤ δ) :
    |Elliptic.angle (H.W d j) - Elliptic.angle (G.W d j)| ≤ C * ‖H.A j-G.A j‖ := by
  rw [half_sample d hj, half_sample d hk]
  exact h.angle_same ha hb

theorem Samples.half_angle_close (h : Samples d δ C) (hj : j < H.count)
    (ha : ‖H.A j - d.A j‖ ≤ δ) :
    |Elliptic.angle (H.W d j) - Elliptic.angle d.U| ≤ C * ‖H.A j - d.A j‖ := by
  rw [half_sample d hj]
  exact h.angle_close ha

theorem Samples.half_divisor (h : Samples d δ C) (hj : j < H.count) (hk : j < G.count)
    (ha : ‖H.A j - d.A j‖ ≤ δ) (hb : ‖G.A j - d.A j‖ ≤ δ) :
    ‖H.g d j - G.g d j‖ ≤ C * ‖H.A j-G.A j‖ := by
  simp only [Half.g, Half.b, half_sample d hj, half_sample d hk]
  exact h.divisor ha hb

theorem Samples.half_divisor_close (h : Samples d δ C) (hj : j < H.count)
    (ha : ‖H.A j - d.A j‖ ≤ δ) :
    ‖H.g d j - |d.limit.b|‖ ≤ C * ‖H.A j - d.A j‖ := by
  simp only [Half.g, Half.b, half_sample d hj]
  exact h.divisor_close ha

theorem continuous_half_phase {X : Type*} [TopologicalSpace X] {L : X → Half} {n : ℕ}
    (d : HalfStay.Data) (hc : ∀ x, (L x).count = n)
    (ha : ∀ j < n, Continuous (fun x => (L x).A j)) :
    Continuous (fun x => (L x).phase d) := by
  simp only [Half.phase,hc]
  refine continuous_finsetSum _ (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  simp only [Half.W,hc,ite_eq_left hj']
  exact continuous_angle.comp ((continuous_sample d j).comp (ha j hj'))

end Kirchhoff.Gevrey.MovingSpectrum
