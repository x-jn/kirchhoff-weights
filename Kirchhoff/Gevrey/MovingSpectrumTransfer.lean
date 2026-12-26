module

public import Kirchhoff.Gevrey.AlignedOld
public import Kirchhoff.Gevrey.DuhamelOrbitTransfer

@[expose] public section

/-!
# Transfer errors for two active orbits

Both trajectories use the same physical frequencies. The input to the
estimate is the discrepancy of coefficients and stopping times on the
steps matched by two embeddings. No uniqueness or continuous dependence
of the finite-dimensional fixed points is assumed.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Trial Set

variable {B : Box} {K m W L : ℕ} {p : Pattern B K} {w : ℕ → ℕ}
  {o o' : Orbit p} {ε : ℝ}
  {P : Aligned.Plan m W L o.N w o.w} {Q : Aligned.Plan m W L o'.N w o'.w}
  {s t : Node L w} {i : Mode L}

/-- Return and flight comparisons use the rate of the original mode
at the common edge. -/
structure Matched (o o' : Orbit p) (P : Aligned.Plan m W L o.N w o.w)
    (Q : Aligned.Plan m W L o'.N w o'.w) (ε : ℝ) : Prop where
  scale : o.R = o'.R
  nonneg : 0 ≤ ε
  diff : ∀ s t : Node L w, Step s t → ∀ u ∈ Icc 0 B.D,
    |Modal.coeff B.β (o.arc (P.embed s) u) - Modal.coeff B.β (o'.arc (Q.embed s) u)| +
      |o.time (P.embed s) - o'.time (Q.embed s)| ≤ ε

theorem Matched.transfer (h : Matched o o' P Q ε) (hst : Step s t) (i : Mode L) :
    ‖(o.transfer (stamp (P.embed s)) (P.embedMode i)).toContinuousLinearMap -
      (o'.transfer (stamp (Q.embed s)) (Q.embedMode i)).toContinuousLinearMap‖ ≤
      Duhamel.stepCost B * (B.a^i.val.1 / B.a^(gen s)) * ε :=
  (Duhamel.orbit_transfer_diff (o := o) (o' := o') (i := P.embedMode i) (j := Q.embedMode i)
    (P.matched hst) (Q.matched hst) h.scale rfl rfl (h.diff s t hst)).1

def bandFactor (B : Box) (K : ℕ) : ℝ := Duhamel.stepCost B * B.a^K

theorem bandFactor_nonneg (B : Box) (K : ℕ) : 0 ≤ bandFactor B K :=
  mul_nonneg (Duhamel.stepCost_nonneg B) (pow_nonneg B.ha₀.le _)

theorem Matched.band_transfer (h : Matched o o' P Q ε) (hst : Step s t)
    (hi : edge s ∈ bands K i.val) :
    ‖(o.transfer (stamp (P.embed s)) (P.embedMode i)).toContinuousLinearMap -
      (o'.transfer (stamp (Q.embed s)) (Q.embedMode i)).toContinuousLinearMap‖ ≤
      bandFactor B K * ε := by
  have hr : B.a^i.val.1 / B.a^(gen s) ≤ B.a^K := by
    rw [div_le_iff₀ (pow_pos B.ha₀ _), ← pow_add, add_comm K]
    exact pow_le_pow_right₀ B.ha.le (((mem_bands_iff ..).mp hi).1.1)
  exact (h.transfer hst i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (Duhamel.stepCost_nonneg B)) h.nonneg)

end Kirchhoff.Gevrey.MovingSpectrum
