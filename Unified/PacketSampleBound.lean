module

public import Unified.BootstrapScope

@[expose] public section

/-!
# Trial parameters attached to the two readings of a packet switch

The displacement from the proposed model is measured in the same scale
as the active box. This estimate only uses the input parameters, so
both times at a switch and the terminal reading are included.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Restore Weights.Inverse Damping.Waits Metric

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E η C J H L V κ : ℝ} {U : ℕ → ℝ}
    {P : Reference c.m EdgeTypes.S (ℝ × ℝ)} {q qhat : Parameters c.m (ℝ × ℝ)}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}
    {t : (c.trial a R α μ H J E U K Y Z E₀).box}

theorem TrialScale.packet_bound
    (h : TrialScale a R α μ β η C J H L V κ K W U c.short c.long)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      EdgeTypes.I a R α C U Y P qhat)
    (hin : ∀ e i, qhat e i ∈ closedBall (β,E) (η/2))
    (hr : Regular P EdgeTypes.I α L (closedBall (β,E) η))
    (hshift : ∀ e (i : c.Time e), dist (qhat e i) (q e i) ≤
      weight a R α U c.short c.long c.out K M (c.stamp e i) * (energyCap a H μ+1)) :
    (∀ e i, q e i ∈ closedBall (β,E) η) ∧
    NodeBound c.m EdgeTypes.I α (pureWeight c.m a R U c.short c.long c.out)
      (t.val.1 - evaluate P q) (coarse a μ H C J L) := by
  obtain ⟨hC,hJ,hH,hL,_⟩ := h.const
  have hμ := h.ready.alpha.trans h.calm.1.gap
  have hcap := add_nonneg (cap_nonneg h.ready.apos hμ hH) zero_le_one
  have hin' : ∀ e i, qhat e i ∈ closedBall (β,E) η :=
    fun e i => closedBall_subset_closedBall (half_le_self h.room.1.le) (hin e i)
  have hq : ∀ e i, q e i ∈ closedBall (β,E) η := by
    intro e i
    have hw := (h.ready.weight_le (c.stamp_le e i)).trans
      (mul_le_mul_of_nonneg_left (h.ready.err_le _) (by norm_num))
    have hs := (hshift e i).trans ((mul_le_mul_of_nonneg_right hw hcap).trans h.fit)
    exact mem_closedBall.mpr ((dist_triangle _ (qhat e i) _).trans
      ((add_le_add ((dist_comm ..).trans_le hs) (mem_closedBall.mp (hin e i))).trans_eq
        (add_halves η)))
  exact ⟨hq,trial (b := c.trial a R α μ H J E U K Y Z E₀) h.ready c.fits rfl t hJ hL hcap
    hr hq hin' hshift (hm.model h.ready.toSchedule hC)⟩

end Kirchhoff.Unified.Stage.Bootstrap
