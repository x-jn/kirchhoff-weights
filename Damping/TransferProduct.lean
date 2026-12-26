module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Chronological products and perturbations

Products between nodes `a` and `b` contain exactly the steps in [a,b).
This file is independent of the oscillator construction.
-/

noncomputable section
namespace Damping.Transfer

open Finset

/-- A chronological transfer product, with the first step on the right. -/
def flow {R : Type*} [Monoid R] (T : ℕ → R) (a : ℕ) : ℕ → R
  | 0 => 1
  | b+1 => if a ≤ b then T b * flow T a b else 1

variable {R : Type*} {a b c : ℕ}

section Monoid
variable [Monoid R] {T : ℕ → R}

@[simp] theorem flow_self (T : ℕ → R) (a : ℕ) : flow T a a = 1 := by
  cases a <;> simp [flow]

theorem flow_succ (T : ℕ → R) (hab : a ≤ b) : flow T a (b+1) = T b * flow T a b := by
  rw [flow, ite_eq_left hab]

@[simp] theorem flow_single (T : ℕ → R) (a : ℕ) : flow T a (a+1) = T a := by
  rw [flow_succ T le_rfl, flow_self, mul_one]

theorem flow_split (T : ℕ → R) (hab : a ≤ b) (hbc : b ≤ c) :
    flow T a c = flow T b c * flow T a b := by
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [flow_succ T (hab.trans hn), flow_succ T hn, ih, mul_assoc]

theorem flow_shift (T : ℕ → R) (hab : a < b) :
    flow T a b = flow T (a+1) b * T a := by
  rw [flow_split T (Nat.le_succ a) hab, flow_single]

end Monoid

section Ring
variable [Ring R]

theorem flow_sub (T U : ℕ → R) (hab : a ≤ b) :
    flow T a b - flow U a b =
    ∑ i ∈ Ico a b, flow T (i+1) b * (T i - U i) * flow U a i := by
  let F := fun i => flow T i b * flow U a i
  have htel (n : ℕ) (hn : a ≤ n) :
      F a - F n = ∑ i ∈ Ico a n, (F i - F (i+1)) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [sum_Ico_succ_top hk, ← ih, sub_add_sub_cancel]
  have h := htel b hab
  simp only [F, flow_self, mul_one, one_mul] at h
  rw [h]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨hai,hib⟩ := mem_Ico.mp hi
  rw [flow_shift T hib, flow_succ U hai, mul_sub, sub_mul, mul_assoc _ (U i)]

end Ring

section NormedRing
variable [NormedRing R] {T U : ℕ → R} {C D : ℝ}

theorem norm_flow_sub (hab : a ≤ b) (hC : 0 ≤ C)
    (hT : ∀ i ∈ Ico a b, ‖flow T (i+1) b‖ ≤ C)
    (hU : ∀ i ∈ Ico a b, ‖flow U a i‖ ≤ D) :
    ‖flow T a b - flow U a b‖ ≤ (C*D) * ∑ i ∈ Ico a b, ‖T i - U i‖ := by
  rw [flow_sub T U hab, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  calc
    _ ≤ ‖flow T (i+1) b * (T i - U i)‖ * ‖flow U a i‖ := norm_mul_le _ _
    _ ≤ (‖flow T (i+1) b‖ * ‖T i - U i‖) * ‖flow U a i‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (C * ‖T i - U i‖) * D :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hT i hi) (norm_nonneg _))
        (hU i hi) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
    _ = _ := by ring

end NormedRing

/-- Accumulated one-step costs, allowing a jump after each step. -/
theorem accumulate {F G A B : ℕ → ℝ} (hab : a ≤ b)
    (hstep : ∀ i ∈ Ico a b, G i ≤ Real.exp (A i) * F i)
    (hjump : ∀ i ∈ Ico a b, F (i+1) ≤ Real.exp (B i) * G i) :
    F b ≤ Real.exp (∑ i ∈ Ico a b, (A i + B i)) * F a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsub : Ico a n ⊆ Ico a (n+1) := Ico_subset_Ico le_rfl (Nat.le_succ n)
    have hlast : n ∈ Ico a (n+1) := mem_Ico.mpr ⟨hn, Nat.lt_succ_self n⟩
    have h₀ := ih (fun i hi => hstep i (hsub hi)) (fun i hi => hjump i (hsub hi))
    refine (hjump n hlast).trans ?_
    refine (mul_le_mul_of_nonneg_left (hstep n hlast) (Real.exp_pos _).le).trans ?_
    rw [sum_Ico_succ_top hn, add_comm _ (A n + B n), add_comm (A n), Real.exp_add,
      Real.exp_add, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Discrete Gronwall inequality on an arbitrary integer interval. -/
theorem discrete_bound {F A : ℕ → ℝ} {C : ℝ} (hab : a ≤ b)
    (hC : 0 ≤ C) (hA : ∀ i ∈ Ico a b, 0 ≤ A i)
    (hF : ∀ n ∈ Icc a b, F n ≤ C + ∑ i ∈ Ico a n, A i * F i) :
    F b ≤ Real.exp (∑ i ∈ Ico a b, A i) * C := by
  let G := fun n => C + ∑ i ∈ Ico a n, A i * F i
  have h : ∀ n ∈ Icc a b, G n ≤ Real.exp (∑ i ∈ Ico a n, A i) * C := by
    intro n hn
    obtain ⟨han,hnb⟩ := mem_Icc.mp hn
    clear hn
    induction n, han using Nat.le_induction with
    | base => simp [G]
    | succ n hn ih =>
      have h₀ : n ∈ Ico a b := mem_Ico.mpr ⟨hn, hnb⟩
      have h₁ := hF n (mem_Icc.mpr ⟨hn, (Nat.le_succ n).trans hnb⟩)
      have h₂ := ih ((Nat.le_succ n).trans hnb)
      calc
        G (n+1) = G n + A n * F n := by unfold G; rw [sum_Ico_succ_top hn, add_assoc]
        _ ≤ G n + A n * G n := add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (hA n h₀))
        _ = (A n + 1)*G n := by ring
        _ ≤ Real.exp (A n) * (Real.exp (∑ i ∈ Ico a n, A i) * C) := by
          have hpos : 0 ≤ A n + 1 := by linarith [hA n h₀]
          exact (mul_le_mul_of_nonneg_left h₂ hpos).trans
            (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
        _ = _ := by rw [sum_Ico_succ_top hn, add_comm, Real.exp_add, mul_assoc]
  exact (hF b (mem_Icc.mpr ⟨hab,le_rfl⟩)).trans (h b (mem_Icc.mpr ⟨hab,le_rfl⟩))



section Perturbation

variable [NormedRing R] {T U : ℕ → R} {C : ℝ}

/-- Perturb a reference cocycle with uniformly bounded subproducts. -/
theorem perturb_flow (hab : a ≤ b) (hC : 0 ≤ C)
    (hT : ∀ i j, a ≤ i → i ≤ j → j ≤ b → ‖flow T i j‖ ≤ C) :
    ‖flow U a b‖ ≤ Real.exp (C * ∑ i ∈ Ico a b, ‖T i - U i‖) * C := by
  rw [mul_sum]
  refine discrete_bound (F := fun n => ‖flow U a n‖) (A := fun i => C * ‖T i - U i‖)
    hab hC (fun i _ => mul_nonneg hC (norm_nonneg _)) ?_
  intro n hn
  obtain ⟨han,hnb⟩ := mem_Icc.mp hn
  have htriangle := norm_sub_le (flow T a n) (flow T a n - flow U a n)
  rw [sub_sub_cancel] at htriangle
  refine htriangle.trans (add_le_add (hT a n le_rfl han hnb) ?_)
  rw [flow_sub T U han]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  obtain ⟨hai,hin⟩ := mem_Ico.mp hi
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hT (i+1) n (hai.trans (Nat.le_succ i)) hin hnb) (norm_nonneg _))

/-- Lipschitz perturbation bound with no dependence on the number of steps.
The right side depends only on the partial-product bound and total step error. -/
theorem perturb_flow_sub (hab : a ≤ b) (hC : 0 ≤ C)
    (hT : ∀ i j, a ≤ i → i ≤ j → j ≤ b → ‖flow T i j‖ ≤ C) :
    ‖flow T a b - flow U a b‖ ≤
      C * (Real.exp (C * ∑ i ∈ Ico a b, ‖T i - U i‖) * C) *
        ∑ i ∈ Ico a b, ‖T i - U i‖ := by
  refine norm_flow_sub hab hC ?_ ?_
  · intro i hi
    obtain ⟨hai,hib⟩ := mem_Ico.mp hi
    exact hT (i+1) b (hai.trans (Nat.le_succ i)) hib le_rfl
  · intro i hi
    obtain ⟨hai,hib⟩ := mem_Ico.mp hi
    refine (perturb_flow (U := U) hai hC
      (fun j k haj hjk hki => hT j k haj hjk (hki.trans hib.le))).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ hC)) hC
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl hib.le)
      (fun _ _ _ => norm_nonneg _)

end Perturbation

end Damping.Transfer
