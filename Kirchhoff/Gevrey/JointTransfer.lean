module

public import Kirchhoff.Gevrey.JointTransferData
public import Kirchhoff.Gevrey.AlignedOrbit

@[expose] public section

/-!
# Uniform comparison of the transfers on an aligned prefix

The coefficient and duration estimates have a common constant before the
choice of the prefix or its end mark. The oscillator estimate controls every
common frequency and every band label retained by both actual tables,
even beyond the shortened cutoff.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Cascade Trial Filter

variable {B : Box} {K : ℕ} {p : Pattern B K} {C δ D : ℝ} {n : ℕ}

/-- Both estimates concern the actual next step, before any extra returns. -/
theorem spectral_matched (z : Joint p) (hC : 0 ≤ C)
    (ha : OrbitTaylor.Control p C δ n z.J) (hw : ∀ j, 3 * n ≤ z.w j)
    (hD : z.Bound D) :
    MovingSpectrum.Matched z.x z.y z.P z.Q (2 * C * D) := by
  refine ⟨z.hR, mul_nonneg (by positivity) hD.nonneg, ?_⟩
  intro s t hst u hu
  have h := z.local_control ha hw hD hst
  rw [mul_assoc, two_mul]
  exact add_le_add (h.coefficient u hu) h.duration

/-- The same estimate feeds the causal argument and the passive comparison. -/
theorem eventually_spectral_matched (p : Pattern B K)
    (ht : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧
      ∀ᶠ J : ℕ in atTop, OrbitTaylor.Control p C δ n J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in large p, ∀ D : ℝ, z.Bound D →
      MovingSpectrum.Matched z.x z.y z.P z.Q (C * D) := by
  obtain ⟨C, hC, hc⟩ := ht
  obtain ⟨n, _, ha⟩ := hc 1 zero_lt_one
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [(tendsto_J p).eventually ha, eventually_wait p n] with z hz hw D hD
  exact z.spectral_matched hC.le hz hw hD

def transferCost (B : Box) (K : ℕ) (C : ℝ) : ℝ :=
  max 1 (max (Duhamel.stepCost B * C) (MovingSpectrum.bandFactor B K * C))

theorem transferCost_one (B : Box) (K : ℕ) (C : ℝ) : 1 ≤ transferCost B K C :=
  le_max_left ..

theorem transfer_of_matched (z : Joint p) (hD : 0 ≤ D)
    (hh : MovingSpectrum.Matched z.x z.y z.P z.Q (C * D)) :
    z.Transfer (transferCost B K C) D := by
  constructor
  · intro s t hst i hi hl hr
    apply (Aligned.matched_orbits hh s t hst i hi hl hr).trans
    rw [← mul_assoc]
    have hu : MovingSpectrum.bandFactor B K * C ≤ transferCost B K C :=
      (le_max_right ..).trans (le_max_right ..)
    exact mul_le_mul_of_nonneg_right hu hD
  · intro s t hst i
    apply (hh.transfer hst i).trans
    rw [← mul_assoc, mul_right_comm (Duhamel.stepCost B)]
    have ha := B.ha₀
    have hu : Duhamel.stepCost B * C ≤ transferCost B K C :=
      (le_max_left ..).trans (le_max_right ..)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) hD

theorem eventually_transfer (p : Pattern B K)
    (ht : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧
      ∀ᶠ J : ℕ in atTop, OrbitTaylor.Control p C δ n J) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z in large p, ∀ D : ℝ, z.Bound D → z.Transfer C D := by
  obtain ⟨C, _, h⟩ := eventually_spectral_matched p ht
  refine ⟨transferCost B K C, transferCost_one .., ?_⟩
  filter_upwards [h] with z hz D hD
  exact z.transfer_of_matched hD.nonneg (hz D hD)

#print axioms eventually_spectral_matched
#print axioms eventually_transfer

end Kirchhoff.Gevrey.Joint
