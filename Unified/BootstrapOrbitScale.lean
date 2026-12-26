module

public import Unified.BootstrapPhysical
public import Unified.RestoreOpening

@[expose] public section

/-!
# Opening the signed arc charts on an arbitrary physical orbit

The coarse radius D is used only in choosing how large R has to be.
No trial set, central path or previous finite stage occurs here.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.UniformInverse Restore Metric Filter

variable {a R α β E A T η ψ L D : ℝ} {W : ℕ} {U S₀ H₀ : ℕ → ℝ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

structure OrbitScale (a R α β E A T η ψ L D : ℝ) (W : ℕ)
    (U S₀ H₀ : ℕ → ℝ) : Prop where
  physical : PhysicalScale a R α β E A T (min η (openingGap ψ L)) W U S₀ H₀
  charts : Opening a R α ψ 0 D 0 U S₀ H₀
  loss : costFactor a β E A T * (count W * total a R U H₀) ≤ ψ
  time : 0 ≤ T
  rate : 0 ≤ α
  regular : 0 ≤ L
  radius : 0 < ψ

theorem orbit_scales (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hβ : 0 < β)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hη : 0 < η) (hψ : 0 < ψ) (hL : 0 ≤ L)
    (E D : ℝ) (W : ℕ) :
    ∀ᶠ R in atTop, OrbitScale a R α β E A T η ψ L D W (𝒰 R) (𝒮 R) (ℋ R) := by
  have hc := (h.total_tendsto.const_mul (count W)).const_mul (costFactor a β E A T)
  rw [mul_zero,mul_zero] at hc
  filter_upwards [physical_scales h hα hβ hA hT (lt_min hη (openingGap_pos hψ hL)) E W,
    opening_eventually h hα hψ 0 D 0, hc.eventually_le_const hψ] with R hs ho ht
  exact ⟨hs,ho,ht,hT,hα.le,hL,hψ⟩

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Restore.Run}
    {P : Reference c.m S (ℝ × ℝ)} {Y₀ : c.State}

theorem Dynamics.energy_near (h : Dynamics c a R α β E A T U ω δ ε z r)
    (hs : OrbitScale a R α β E A T η ψ L D W U c.short c.long)
    (hp : Allowed c.short c.long W c.out) (s : ℕ) (hs' : s ≤ c.N) :
    |c.energyAt z s - E| ≤ ψ := by
  have hc := hs.physical
  have h₀ := costFactor_nonneg hc.apos hc.beta hc.coefficient hs.time E
  rw [c.energyAt_eq z hs',abs_sub_comm]
  obtain ⟨hl,hu⟩ := cumulative_fin hc.toSchedule hp h₀ h.initial h.equations.account
    ((h.controls hc).cost_le h.time) ⟨s,Nat.lt_succ_of_le hs'⟩
  rw [abs_of_nonneg hl]
  exact hu.trans hs.loss

theorem Dynamics.chart_near (h : Dynamics c a R α β E A T U ω δ ε z r)
    (hs : OrbitScale a R α β E A T η ψ L D W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hreg : Regular P I α L (closedBall (β,E) η))
    (hn : ∀ e i, P e i (β,E) = Y₀ e i)
    (hy : bound c a R α β U ε z P D) (e : Fin M) (i : c.Time e) :
    ‖z.1 e i - Y₀ e i‖ ≤ ψ := by
  have hr := hs.physical
  have hL := hs.regular
  let q := c.parameters β ε z e i
  have hq : dist q (β,E) ≤ min η (openingGap ψ L) :=
    mem_closedBall.mp ((h.estimates hr hp).2.1 e i)
  obtain ⟨hQ,hd⟩ := le_min_iff.mp hq
  apply (pi_norm_le_iff_of_nonneg hs.radius.le).mpr
  intro j
  let v := Profile.weight α (Wiring.external I (c.m.kind e)) i.val j
  have hv : v ≤ 1 := Profile.weight_le hs.rate ..
  have hm : ‖z.1 e i j - P e i q j‖ ≤ ψ/4 :=
    (hy e i j).trans ((mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (hr.radius_pos ..).le hv).trans (hr.err_le _)) hD).trans hs.charts.model)
  have hm' : ‖P e i q j - P e i (β,E) j‖ ≤ ψ/4 :=
    (hreg e i j q (mem_closedBall.mpr hQ) _ (mem_closedBall_self hη)).trans
      ((mul_le_mul (mul_le_of_le_one_left hL hv) hd dist_nonneg hL).trans
        (openingGap_bound hs.radius hL).2)
  rw [Pi.sub_apply,← hn e i]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P e i q j) _).trans
    ((add_le_add hm hm').trans (by linarith only [hs.radius]))

end Kirchhoff.Unified.Stage.Bootstrap
