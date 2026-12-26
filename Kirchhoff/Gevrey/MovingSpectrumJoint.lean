module

public import Kirchhoff.Gevrey.MovingSpectrumCompare
public import Kirchhoff.Gevrey.JointTransferData
public import Kirchhoff.Gevrey.ComparePassiveOrbit
public import Kirchhoff.Gevrey.OrbitBandRegular

@[expose] public section

/-!
# The comparison input for passive propagation

For an old label the trial clocks agree throughout its two complete
bands. The local Lipschitz constant for the spectral divisor converts
the bound on the physical transfers into a bound on the two arrays of
divisors. The frequency ratio in the far-step estimate is unchanged.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Cascade Trial Filter MovingSpectrum

variable {B : Box} {K : ℕ} {p : Pattern B K} {z : Joint p} {C D M X : ℝ}

theorem Transfer.paired (h : z.Transfer C D) (hD : z.Bound D) (hC : 1 ≤ C)
    (c : Aligned.Spectrum p.route K) (hx : Ready z.x c.δ M) (hy : Ready z.y c.δ M)
    {s : Node z.L z.w} {i : Mode z.L} (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s))
    (he : i.val ∉ supportAt (chart s)) (hi : Aligned.Old z.m K i.val) :
    Paired z.x z.y z.P z.Q s i M ((2*C)*D) ((c.C*(2*C))*D) := by
  rw [mul_assoc c.C, mul_assoc 2]
  exact paired_of_matched c hx hy (mul_nonneg (zero_le_one.trans hC) hD.nonneg) h.matched
    hs ha he hi

theorem Transfer.comparePassive (h : z.Transfer C D) (hD : z.Bound D) (hC : 1 ≤ C)
    (c : Aligned.Spectrum p.route K) (hx : Ready z.x c.δ M) (hy : Ready z.y c.δ M)
    (hX : max C (c.C * (2*C)) ≤ X) :
    ComparePassive.Compare B K X D z.P z.Q (ComparePassive.row z.x) (ComparePassive.row z.y) := by
  constructor
  · intro s t hst i _ _
    have ha := B.ha₀
    exact (h.slow s t hst i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hX) (by positivity)) hD.nonneg)
  · intro s _ i _ ha _
    exact hD.active s (z.P.embedMode i) (z.Q.embedMode i) rfl ha
  · intro s _ i _ _ _
    exact (ActiveInverse.selected_embed z.P p.route s i).trans
      (ActiveInverse.selected_embed z.Q p.route s i).symm
  · intro s hs i hi ha he k hk
    exact ((h.paired hD hC c hx hy hs ha he hi).weight k hk).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hX) hD.nonneg)

/-- The threshold on the common comparison constant depends on the
pattern and on the cost of one matched step. It precedes both cutoffs
and the choice of the two finite solutions. -/
theorem eventually_comparePassive (p : Pattern B K) (hC : 1 ≤ C) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ᶠ z in large p, ∀ {X D : ℝ}, Y ≤ X → z.Bound D → z.Transfer C D →
      ComparePassive.Compare B K X D z.P z.Q (ComparePassive.row z.x) (ComparePassive.row z.y) := by
  obtain ⟨c⟩ := Aligned.spectrum p.prepared.returns p.prepared.finite
  obtain ⟨M,_,hr⟩ := eventually_ready (PhysicalBand.regular_pattern p) c.radius
  refine ⟨max C (c.C * (2*C)),hC.trans (le_max_left ..),?_⟩
  filter_upwards [(tendsto_x p).eventually hr,(tendsto_y p).eventually hr] with z hx hy X D hX hD h
  exact h.comparePassive hD hC c hx hy hX

end Kirchhoff.Gevrey.Joint
