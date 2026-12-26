module

public import Kirchhoff.Gevrey.ActiveInverseOrbit
public import Kirchhoff.Gevrey.PhysicalBandOrbit
public import Kirchhoff.Gevrey.Joint

@[expose] public section

/-!
# Uniform active comparison on an aligned pair

The tolerance d in the two local estimates is chosen before any of
the constants multiplying the clock tolerance. Both exterior
projections are evaluated on the original finite solutions.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Cascade Cascade.Trial Cascade.EdgeTypes Filter ActiveInverse
open Cascade.Trial.Active (core)
open scoped Classical

variable {B : Box} {K n : ℕ} {p : Pattern B K} {η C b : ℝ}

theorem inverse_wait (z : Joint p) (hz : 2*n ≤ z.J) (j : ℕ) : n ≤ z.w j := by
  have hh : z.J^2 ≤ B.base z.J j := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact Scale.H_sq_le B.ha B.hshift B.hratio z.J (j/4)
  have h := hz.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hh)
  exact (show n ≤ B.base z.J j / 2 by omega).trans (z.hw j)

/-- The active part has a contraction factor of one quarter against
the combined discrepancy D. Works for arbitrary standard trajectories
with unrelated terminal counts and possibly distinct cutoffs. -/
theorem eventually_active_inverse
    (h : PhysicalEstimate p η n C) (hC : 0 < C) (hη : 0 < η)
    (hb : 0 < b) (hb' : b ≤ 1) (hreg : PhysicalBand.Regular p) :
    ∃ d : ℝ, 0 < d ∧ ∀ S E : ℝ, 0 < S → 0 ≤ E →
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in large p, ∀ D : ℝ, 0 ≤ D →
        z.x.Standard b → z.y.Standard b →
        Aligned.Matched K z.P z.Q z.x.transfer z.y.transfer (E*D) →
        StepDefect I (kind_card p.p p.tag) p.jac (z.left-z.right)
          (S * B.tol z.J (z.m/4) + d*D) →
        (∀ s : Node z.L z.w, Aligned.Final s →
          ‖z.left s (core s) - z.right s (core s)‖ ≤ S * B.tol z.J (z.m/4) + d*D) →
        ∀ s, ∀ i : Mode z.L, i.val ∈ activeAt (edge s) →
          ‖z.left s i - z.right s i‖ ≤ M * B.tol z.J (z.m/4) + D/4 := by
  obtain ⟨d,hd,hs⟩ := h.eventually_aligned hC
  obtain ⟨c⟩ := Aligned.spectrum p.prepared.returns p.prepared.finite
  obtain ⟨V,hV,hv⟩ := MovingSpectrum.eventually_ready hreg c.radius
  have hdef := hreg.defects (show 0 < η/16*b by positivity)
  refine ⟨d,hd,?_⟩
  intro S E hS hE
  let M := max S (rowCost B K b V c.C E)
  have hM : 0 < M := hS.trans_le (le_max_left ..)
  refine ⟨C*M,mul_pos hC hM,?_⟩
  filter_upwards [(tendsto_J p).eventually (hs M hM),
    (tendsto_J p).eventually (Scale.eventually_waits B.ha B.hshift B.hratio K),
    (tendsto_J p).eventually (eventually_ge_atTop 1),
    (tendsto_J p).eventually (eventually_ge_atTop (2*n)),
    (tendsto_x p).eventually hv,(tendsto_y p).eventually hv,
    (tendsto_x p).eventually hdef] with z hz hw hJ hn hx hy hc D hD ha hb₀ hm hr hT

  have hx' : z.x.x ∈ (p.data z.J z.x.R z.x.N z.x.w).box := by
    rw [← z.hx]
    exact z.x.mem
  have hy' : z.y.x ∈ (p.data z.J z.y.R z.y.N z.y.w).box := by
    rw [← z.hy]
    exact z.y.mem
  have hv' := hw z.x.w (show Causal.Window K (B.base z.J) z.x.w by rw [← z.hx]; exact z.x.hw)
  have hlines := oldLines_of_ready z.P z.Q hJ hv' hb (zero_le_one.trans hV) hE hD c hx hy hm
  have hle : S * B.tol z.J (z.m/4) + d*D ≤ M * B.tol z.J (z.m/4) + d*D :=
    add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Scale.tol_pos B.ha₀ _ _).le) _
  exact hz z.P z.Q (z.inverse_wait hn) z.hm hx' hy' ha.starts hb₀.starts
    ha.selected hb₀.selected (line_close_of_defect (o := z.x) hη hb hb' hc)
    (z.x.line_le b) hD (hr.mono hle) (hlines.mono hD (le_max_right ..))
    (fun s h => (hT s h).trans hle)

#print axioms eventually_active_inverse

end Kirchhoff.Gevrey.Joint
