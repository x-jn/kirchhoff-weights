module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# A single prediction before choosing the integer wait

The outgoing recursion is evaluated once. Every candidate reads its
prefix from this recursion. The first update after the prefix, at the
flight itself, already uses the target period.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Finset

variable {X : Type*}

/-- Iteration before cutting at the outgoing wait. -/
def source (F : X → X) (x : X) (r : ℕ) : X := F^[r] x

/-- Candidate with outgoing count n. At n the state is still shared,
but the next state is computed by the target rule. -/
def run (F G : X → X) (x : X) (n r : ℕ) : X :=
  if r ≤ n then source F x r else G^[r - n] (source F x n)

theorem run_source (F G : X → X) (x : X) {n r : ℕ} (hr : r ≤ n) :
    run F G x n r = source F x r := ite_eq_left hr

@[simp] theorem run_zero (F G : X → X) (x : X) (n : ℕ) : run F G x n 0 = x := by
  rw [run_source F G x (Nat.zero_le n)]
  rfl

theorem run_target (F G : X → X) (x : X) (n j : ℕ) :
    run F G x n (n+j) = G^[j] (source F x n) := by
  cases j with
  | zero => exact run_source F G x le_rfl
  | succ j => rw [run, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem run_step (F G : X → X) (x : X) (n r : ℕ) :
    run F G x n (r+1) = (if r < n then F else G) (run F G x n r) := by
  split
  next h =>
    rw [run_source F G x h, run_source F G x h.le, source, source, Function.iterate_succ_apply']
  next h =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_assoc, run_target, run_target, Function.iterate_succ_apply']

@[simp] theorem run_flight (F G : X → X) (x : X) (n : ℕ) :
    run F G x n (n+1) = G (source F x n) := by
  rw [run_step, ite_eq_right (Nat.lt_irrefl n), run_source F G x le_rfl]

abbrev Parameter := ℝ × ℝ

def qNat (Q : X → Parameter) (F : X → X) (x : X) (r : ℕ) : Parameter :=
  Q (source F x r)

def qAt (Q : X → Parameter) (F G : X → X) (x : X) (n r : ℕ) : Parameter :=
  Q (run F G x n r)

theorem qAt_eq (Q : X → Parameter) (F G : X → X) (x : X) {n r : ℕ} (hr : r ≤ n) :
    qAt Q F G x n r = qNat Q F x r := congrArg Q (run_source F G x hr)

def variation (q : ℕ → Parameter) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, ‖q (j+1) - q j‖

theorem variation_le {q : ℕ → Parameter} {n : ℕ} {d : ℝ}
    (h : ∀ r < n, ‖q (r+1) - q r‖ ≤ d) :
    variation q n ≤ (n : ℝ) * d := by
  have h' := sum_le_sum (s := range n) (g := fun _ => d)
    (fun r hr => h r (mem_range.mp hr))
  simpa [variation] using h'

theorem displacement_le (q : ℕ → Parameter) (q₀ : Parameter) (n : ℕ) :
    ‖q n - q₀‖ ≤ ‖q 0 - q₀‖ + variation q n := by
  induction n with
  | zero => simp [variation]
  | succ n ih =>
    rw [variation, sum_range_succ]
    rw [variation] at ih
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q n) _).trans
      ((add_le_add le_rfl ih).trans_eq (by rw [add_comm, add_assoc]))

/-- Quantitative input to the integer selection. The cut can be any
of the W+1 candidates, including a window of width zero. -/
structure Window (A W B : ℕ) (q₀ : Parameter) (d V ε : ℝ)
    (common : ℕ → Parameter) (candidate : ℕ → ℕ → Parameter) : Prop where
  shared : ∀ n r : ℕ, r ≤ n → candidate n r = common r
  close : ∀ r ≤ A+W, ‖common r - q₀‖ ≤ ε
  near : ∀ n ∈ Icc A (A+W), ∀ r ≤ n+1+B, ‖candidate n r - q₀‖ ≤ ε
  step : ∀ n ∈ Icc A (A+W), ∀ r < n+1+B, ‖candidate n (r+1) - candidate n r‖ ≤ d
  total : ∀ n ∈ Icc A (A+W), ∀ r ≤ n+1+B, variation (candidate n) r ≤ V

theorem window {A W B : ℕ} {q₀ : Parameter} {d V ε : ℝ}
    {Q : X → Parameter} {F G : X → X} {x : X}
    (hc : ∀ n ∈ Icc A (A+W), ∀ r ≤ n+1+B, ‖qAt Q F G x n r - q₀‖ ≤ ε)
    (hs : ∀ n ∈ Icc A (A+W), ∀ r < n+1+B,
      ‖qAt Q F G x n (r+1) - qAt Q F G x n r‖ ≤ d)
    (hv : ∀ n ∈ Icc A (A+W), ∀ r ≤ n+1+B, variation (qAt Q F G x n) r ≤ V) :
    Window A W B q₀ d V ε (qNat Q F x) (qAt Q F G x) := by
  refine ⟨fun _ _ => qAt_eq Q F G x, ?_, hc, hs, hv⟩
  intro r hr
  rw [← qAt_eq Q F G x hr]
  exact hc _ (mem_Icc.mpr ⟨Nat.le_add_right _ _, le_rfl⟩) r (by omega)

end Kirchhoff.Unified.Forecast
