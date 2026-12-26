module

public import Damping.PowersPrefixCriterion
public import Damping.LogWeightsExact
public import Damping.TerminalStrong

@[expose] public section

/-!
# The exact two order tests on the same strong trajectory

The initial data are recovered from the field and its derivative. A
single iterated logarithm supplies all of the first-logarithm estimates.
Positive solvability excludes both endpoints on this trajectory.
-/

noncomputable section

open Set Filter Real MeasureTheory Kirchhoff Kirchhoff.Threshold.Zero
open scoped Topology

namespace Damping.LogWeights

theorem Moment.components {f g : ℝ → ℝ} {s r : ℝ} (h : Moment f g s r) :
    Summable (fun n => exp (2*r*freq n^(1/s)) * coeff f n ^ 2) ∧
    Summable (fun n => exp (2*r*freq n^(1/s)) * coeff g n ^ 2) :=
  ⟨Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (exp_pos _).le) h,
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
        (exp_pos _).le) h⟩

end Damping.LogWeights

namespace Damping.Terminal.Approximation.Trajectory

open Damping.String Damping.LogWeights

variable {β E δ σ : ℝ} {φ γ : ℝ → ℝ} {P : Approximation β E γ}

theorem data_initial (S : P.Trajectory) :
    data (S.field 0) = unweight S.displacement 0 ∧
    data (velocity S.field 0) = slots S.speed 0 := by
  constructor
  · funext n
    cases n with
    | zero => rfl
    | succ n => exact (S.initial_coefficients n).1
  · funext n
    cases n with
    | zero => rfl
    | succ n => exact (S.initial_coefficients n).2

theorem weighted_initial {S : P.Trajectory} (h : S.StrongConclusion φ) :
    AllWeights φ (unweight S.displacement 0) (slots S.speed 0) := by
  rw [← S.data_initial.1,← S.data_initial.2,allWeights_iff]
  exact h.physical.data

theorem no_continuation (S : P.Trajectory) (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (J : Set ℝ) (hJ : J.OrdConnected) (hT : S.time ∈ J) :
    ¬ ∃ u v, Solves γ J (data (S.field 0)) (data (velocity S.field 0)) u v := by
  rw [S.data_initial.1,S.data_initial.2]
  exact Friction.no_extension hγ S.solves S.escape_consequences.2 hJ hT

theorem no_dirichlet_solution (S : P.Trajectory) (hγ : ∀ n : ℕ, 0 ≤ γ n) :
    ¬ Powers.DirichletSolution γ (S.field 0) (velocity S.field 0) := by
  rintro ⟨u,v,h,_⟩
  exact S.no_continuation hγ _ ordConnected_Ici S.time_pos.le ⟨u,v,h.1⟩

variable {Q : Approximation β E (Powers.power δ σ)} {S : Q.Trajectory}

theorem supercritical_of_iterated (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (h : S.StrongConclusion (iteratedWeight σ 2)) :
    SupercriticalString δ σ (unweight S.displacement 0) (slots S.speed 0)
      S.time (unweight S.displacement) (slots S.speed) :=
  physical_of_solution hδ hσ hlt (common_of_iterated hσ hlt (weighted_initial h))
    S.solves S.escape_consequences.2

theorem exact_exponents (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (h : S.StrongConclusion (iteratedWeight σ 2)) :
    (∀ s r : ℝ, 0 < s → 0 < r →
      (Moment (S.field 0) (velocity S.field 0) s r ↔ Powers.critical σ < s)) ∧
    (∀ p r : ℝ, 0 < r → (Weights.InitialEnergy (criticalWeight σ p (max 4 (2*p))) r
      (S.field 0) (velocity S.field 0) ↔ 1 < p)) ∧
    ∀ p : ℝ, Weights.AllData (criticalWeight σ p (max 4 (2*p)))
      (S.field 0) (velocity S.field 0) ↔ 1 < p := by
  have H := supercritical_of_iterated hδ hσ hlt h
  have hw (p : ℝ) (hp : 1 < p) := all_log_corrections hσ hlt (weighted_initial h) hp
  refine ⟨fun _ _ hs hr => H.moment_iff hδ hσ hlt hs hr,?_,?_⟩
  · intro p r hr
    exact ⟨H.log_necessary hδ hσ hlt hr,fun hp => H.energy_iff.mpr
      ((hw p hp).implications (Powers.shifted_weight hlt.le p) |>.2 r hr)⟩
  · intro p
    change Weights.AllData _ (wave (unweight S.displacement) 0)
      (velocity (wave (unweight S.displacement)) 0) ↔ _
    rw [H.allData_iff]
    exact ⟨fun hall => H.log_necessary hδ hσ hlt one_pos (H.energy_iff.mpr
      ((hall.implications (Powers.shifted_weight hlt.le p)).2 1 one_pos)),hw p⟩

end Damping.Terminal.Approximation.Trajectory
