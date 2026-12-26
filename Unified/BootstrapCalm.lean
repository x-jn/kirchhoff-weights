module

public import Unified.BootstrapPhysical
public import Unified.BootstrapDrift

@[expose] public section

/-!
# Tame paths before solving the fixed point equations

Motion of the trial parameters along a single edge is charged to
the motion of the model and the allowed trial displacement. At an
actual switch the trial still has a single state, so the estimate by
the changing external pairs applies without any equation of motion.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Restore Weights.Inverse Damping.Waits Metric Filter

variable {σ : Type} {p M W K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E η κ C L V Z D J : ℝ} {U S₀ H₀ : ℕ → ℝ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

def TameScale (a R α μ β L D V Z κ : ℝ) (W : ℕ) (U S₀ H₀ : ℕ → ℝ) : Prop :=
  let j := jumpFactor (β+1) (L+1)
  Scale a R α μ L j D U S₀ H₀ ∧
    2 * (tameFactor W D (V+4*Z) j (allowance L j) * total a R U H₀) ≤ κ

theorem tame_scales (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hμ : α < μ)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (D V Z : ℝ) (hκ : 0 < κ) (W : ℕ) :
    ∀ᶠ R : ℝ in atTop, TameScale a R α μ β L D V Z κ W (𝒰 R) (𝒮 R) (ℋ R) := by
  let j := jumpFactor (β+1) (L+1)
  have hj : 0 ≤ j := by unfold j jumpFactor; positivity
  have ht := (tame_tendsto h W D (V+4*Z) j (allowance L j)).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [scales h hα hμ hL hj D,ht.eventually_le_const hκ] with R hs hn
  exact ⟨hs,hn⟩

theorem TameScale.small {ε : ℕ → ℝ} {z : c.Path}
    {P : Reference c.m EdgeTypes.S (ℝ × ℝ)} {qhat : Parameters c.m (ℝ × ℝ)}
    (hs : TameScale a R α μ β L D V Z κ W U c.short c.long)
    (hr : Ready a R α U c.short c.long K) (hp : Allowed c.short c.long W c.out)
    (hβ : 0 ≤ β) (hη : η ≤ 1) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hV : 0 ≤ V) (hZ : 0 ≤ Z) (hm : c.Matches z)
    (he : ExternalSize P EdgeTypes.I μ L (closedBall (β,E) η))
    (hd : EdgeDrift qhat (pureWeight c.m a R U c.short c.long c.out) V)
    (hshift : ∀ e i, dist (qhat e i) (c.parameters β ε z e i) ≤
      weight a R α U c.short c.long c.out K M (c.stamp e i) * Z)
    (hin : ∀ e i, c.parameters β ε z e i ∈ closedBall (β,E) η)
    (hy : bound c a R α β U ε z P D) :
    2 * tameSum (pureWeight c.m a R U c.short c.long c.out)
      (c.parameters β ε z) z.1 (target c β ε z P) ≤ κ := by
  let q := c.parameters β ε z
  let j := jumpFactor (β+1) (L+1)
  have hj : 0 ≤ j := by unfold j jumpFactor; positivity
  have hrole : RoleChange Label c.m EdgeTypes.I z.1 q (β+1) := by
    apply c.roles ε hm hβ
    intro e i
    have h := (mem_closedBall.mp (hin e i)).trans hη
    rw [Prod.dist_eq] at h
    have hu : |(q e i).1 - β| ≤ 1 := (Real.dist_eq _ _).symm.trans_le (max_le_iff.mp h).1
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hu)
  have hjump : SwitchDrift q α j := by
    refine hrole.drift (H := L+1)
      (he.weaken hL (by linarith) hs.1.gap.le) hy
      (fun _ _ => hs.1.control hD _ _) hin (by positivity) hr.alpha.le ?_
    intro e f hef
    change incoming c.short c.long (e.val+1) ≤ c.out f.val
    rw [← hef]
    exact (hp _).1
  have hd' := drift_from_model (c := c) hr hZ hd hshift
  exact (mul_le_mul_of_nonneg_left (tame_bound (kind := c.m.kind) hs.1 hp hL hD
    (by positivity) hj hjump hd' hy) (by norm_num : (0:ℝ) ≤ 2)).trans hs.2

end Kirchhoff.Unified.Stage.Bootstrap
