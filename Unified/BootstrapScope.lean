module

public import Unified.BootstrapCalm
public import Unified.BootstrapTrial

@[expose] public section

/-!
# Uniform control of every admissible point of the trial box

All estimates precede the active and passive matching equations.
The only sign and margin conditions refer to the signed section lift.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Restore Damping.Waits Weights.Inverse Metric Filter

variable {σ : Type} {p M W K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E η κ C L V D J H : ℝ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {U S₀ H₀ : ℕ → ℝ}

structure TrialScale (a R α μ β η C J H L V κ : ℝ) (K W : ℕ)
    (U S₀ H₀ : ℕ → ℝ) : Prop where
  ready : Ready a R α U S₀ H₀ K
  shift : ShiftReady a R α β U S₀ H₀
  quarter : ∀ l, 2*cutoff α S₀ l ^ ((1:ℝ)/4) ≤ 1
  calm : TameScale a R α μ β L (coarse a μ H C J L) V (energyCap a H μ+1) κ W U S₀ H₀
  fit : 2 * total a R U H₀ * (energyCap a H μ+1) ≤ η/2
  room : 0 < η ∧ η ≤ 1
  const : 0 ≤ C ∧ 0 ≤ J ∧ 0 ≤ H ∧ 0 ≤ L ∧ 0 ≤ V

theorem trial_scales (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hμ : α < μ)
    (hβ : 0 ≤ β) (hη : 0 < η) (hη' : η ≤ 1) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hV : 0 ≤ V) (hκ : 0 < κ) (K W : ℕ) :
    ∀ᶠ R : ℝ in atTop,
      TrialScale a R α μ β η C J H L V κ K W (𝒰 R) (𝒮 R) (ℋ R) := by
  have ht := (h.total_tendsto.const_mul 2).mul_const (energyCap a H μ + 1)
  rw [mul_zero,zero_mul] at ht
  filter_upwards [h.ready hα K,shift_ready h hα hβ,h.recent_small hα,
    tame_scales h hα hμ hβ hL (coarse a μ H C J L) V (energyCap a H μ+1) hκ W,
    ht.eventually_le_const (half_pos hη)] with R hr hs hq hc hf
  exact ⟨hr,hs,hq,hc,hf,⟨hη,hη'⟩,hC,hJ,hH,hL,hV⟩

variable {X : Parameters c.m (Forecast.State Label)} {P : Reference c.m EdgeTypes.S (ℝ × ℝ)}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N} {ε : ℕ → ℝ}
    {t : (c.trial a R α μ H J E U K Y Z E₀).box}

/-- Estimates on a trial, including the last reading and both
readings of every interior node. -/
theorem TrialScale.all
    (h : TrialScale a R α μ β η C J H L V κ K W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hx : Clock.Models (c := c) (c.trial a R α μ H J E U K Y Z E₀) X α K)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      EdgeTypes.I a R α C U Y P (Clock.forecast (c := c) β X))
    (hin : ∀ e i, Clock.forecast (c := c) β X e i ∈ closedBall (β,E) (η/2))
    (hd : EdgeDrift (Clock.forecast (c := c) β X)
      (pureWeight c.m a R U c.short c.long c.out) V)
    (hr : Regular P EdgeTypes.I α L (closedBall (β,E) η))
    (he : ExternalSize P EdgeTypes.I μ L (closedBall (β,E) η))
    (hε : ∀ s ≤ c.N, |ε s| = 1) (hv : ∀ s ≤ c.N, 0 ≤ c.margin β t.val s) :
    (∀ e i, c.parameters β ε t.val e i ∈ closedBall (β,E) η) ∧
    bound c a R α β U ε t.val P (coarse a μ H C J L) ∧
    2 * tameSum (pureWeight c.m a R U c.short c.long c.out)
      (c.parameters β ε t.val) t.val.1 (target c β ε t.val P) ≤ κ := by
  obtain ⟨hC,hJ,hH,hL,hV⟩ := h.const
  have hμ := h.ready.alpha.trans h.calm.1.gap
  have hcap := add_nonneg (cap_nonneg h.ready.apos hμ hH) zero_le_one
  have hmatch := c.matches_box c.trial_anchored t
  have hshift := fun e i => hx.shift (t := t) h.ready h.quarter h.shift hmatch
    (fun _ _ => rfl) (fun _ _ => rfl) (C := energyCap a H μ) (fun _ => le_rfl)
    e i (hε _ (c.stamp_le e i)) (hv _ (c.stamp_le e i))
  have hin' : ∀ e i, Clock.forecast (c := c) β X e i ∈ closedBall (β,E) η :=
    fun e i => closedBall_subset_closedBall (half_le_self h.room.1.le) (hin e i)
  have hq : ∀ e i, c.parameters β ε t.val e i ∈ closedBall (β,E) η := by
    intro e i
    have hw := (h.ready.weight_le (c.stamp_le e i)).trans
      (mul_le_mul_of_nonneg_left (h.ready.err_le _) (by norm_num))
    have hs := (hshift e i).trans ((mul_le_mul_of_nonneg_right hw hcap).trans h.fit)
    exact mem_closedBall.mpr ((dist_triangle _ (Clock.forecast (c := c) β X e i) _).trans
      ((add_le_add ((dist_comm ..).trans_le hs) (mem_closedBall.mp (hin e i))).trans_eq
        (add_halves η)))
  have hu : bound c a R α β U ε t.val P (coarse a μ H C J L) :=
    trial (b := c.trial a R α μ H J E U K Y Z E₀) h.ready c.fits rfl t hJ hL hcap
      hr hq hin' hshift (hm.model h.ready.toSchedule hC)
  exact ⟨hq,hu,h.calm.small h.ready hp h.shift.2.2.1 h.room.2 hL
    (hC.trans (coarse_ge h.ready.apos hμ hH hJ hL C)) hV hcap hmatch he hd hshift hq hu⟩

end Kirchhoff.Unified.Stage.Bootstrap
