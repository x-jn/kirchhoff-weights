module

public import Weights.GlobalLimitStrong
public import Damping.SineLiftGraph

@[expose] public section

/-!
# The normalized sine coefficients with an initial zero slot

An index shift identifies the two all-weights conditions. No assumption
on the weight at the origin or on the choice of representatives is needed.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set Filter MeasureTheory
open Damping.String (slots AllWeights)
open scoped Topology

/-- Sine data in the counting-measure indexing convention. -/
def data (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => coeff f n

/-- The lifted trajectory in the same indexing convention. -/
def lift (u : ℝ → ℝ → ℝ) (t : ℝ) : ℕ → ℝ := data (u t)

@[simp] theorem data_zero (f : ℝ → ℝ) : data f 0 = 0 := rfl
@[simp] theorem data_succ (f : ℝ → ℝ) (n : ℕ) : data f (n+1) = coeff f n := rfl
@[simp] theorem lift_zero (u : ℝ → ℝ → ℝ) (t : ℝ) : lift u t 0 = 0 := rfl
@[simp] theorem lift_succ (u : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) : lift u t (n+1) = coeff (u t) n := rfl

theorem lift_eq_slots (u : ℝ → ℝ → ℝ) : lift u = slots (fun t => coeff (u t)) := by
  funext t n
  cases n <;> rfl

variable {φ f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

theorem data_eq (he : f =ᵐ[stringMeasure] g) : data f = data g := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact congrFun (StrongEvolution.coeff_eq_ae he) n

theorem allWeights_iff : AllWeights φ (data f) (data g) ↔ AllData φ f g := by
  constructor
  · intro hd Θ q hΘ hq
    simpa only [Nat.cast_add,Nat.cast_one,freq,data_succ] using
      (summable_nat_add_iff 1).mpr (hd Θ hΘ q hq)
  · intro hd Θ hΘ q hq
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add,Nat.cast_one,freq,data_succ] using hd Θ q hΘ hq

end Kirchhoff.Threshold.Zero

