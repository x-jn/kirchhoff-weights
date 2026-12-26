module

public import Unified.TrialBase
public import Unified.BootstrapPhysical

@[expose] public section

/-! # Continuity of both boundary readings on the entire trial box -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.UniformInverse Bootstrap
open Damping.Arcs Weights.Inverse Metric
open scoped NNReal

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)
    (β : ℝ) (ε : ℕ → ℝ)

theorem continuous_parameters (e : Fin M) (i : c.Time e) :
    Continuous (fun z : c.Path => c.parameters β ε z e i) := by
  have hc (l : Label) : Continuous (fun z : c.Path => c.state β ε z (c.stamp e i) l) :=
    (continuous_apply l).comp (c.continuous_state β ε _)
  unfold parameters parameter stiffness activeEnergy energy mass potential posAt velAt
  fun_prop

theorem continuous_target {b : c.Box} {P : Reference c.m S (ℝ × ℝ)}
    {Q : Set (ℝ × ℝ)} {α L : ℝ}
    (hp : Regular P I α L Q) (hL : 0 ≤ L)
    (hq : ∀ (t : b.box) e i, c.parameters β ε t.val e i ∈ Q) :
    Continuous (fun t : b.box => target c β ε t.val P) := by
  refine continuous_pi fun e => continuous_pi fun i => continuous_pi fun j => ?_
  let v := Profile.weight α (Wiring.external I (c.m.kind e)) i.val j
  have hv : 0 ≤ v := (Profile.weight_pos ..).le
  have hl : LipschitzOnWith (⟨v*L,mul_nonneg hv hL⟩ : ℝ≥0)
      (fun q => P e i q j) Q := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm]
    exact hp e i j x hx y hy
  exact hl.continuousOn.comp_continuous
    ((c.continuous_parameters β ε e i).comp continuous_subtypeVal) (fun t => hq t e i)


theorem BoxModel.widen
    {c : Clock σ p (M+1)} {a R α β B D ν E : ℝ} {U : ℕ → ℝ} {K : ℕ}
    {b : c.Box} {P : Reference c.m S (ℝ × ℝ)} {X : Parameters c.m (Forecast.State Label)}
    (h : c.BoxModel a R α β B D U K b X P (closedBall (β,E) (ν/2))) (hν : 0 ≤ ν) :
    c.BoxModel a R α β B D U K b X P (closedBall (β,E) ν) :=
  ⟨h.start,h.readings,h.earlier,fun e i =>
    closedBall_subset_closedBall (half_le_self hν) (h.inside e i)⟩

end Kirchhoff.Unified.Stage.Restore.Clock
