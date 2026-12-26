module

public import Damping.TransferWindow
public import Damping.TransferComparison

@[expose] public section

/-!
# The passive fourth moment suffices at the prescribed states

This is an initial-data estimate. Neither a bound for the attained
passive phases nor a bound on the number of passive labels is assumed.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits Kirchhoff.Unified.Stage
open Finset Real

variable {ι : Type*} [DecidableEq ι]

def fourth (a R : ℝ) (l : ι → ℕ) (I A : Finset ι) (x v : ι → ℝ → ℝ) :=
  ∑ i ∈ I \ A, freq R a (l i)^4 * (x i 0 ^ 2 + v i 0 ^ 2)

variable {a R β B L C T ε : ℝ} {U S H : ℕ → ℝ} {l : ι → ℕ} {ω : ι → ℝ}
variable {γ : ℝ → ℝ} {I A : Finset ι} {j : ℕ} {x v : ι → ℝ → ℝ}

theorem sum_passive (a R : ℝ) (l : ι → ℕ) (I A : Finset ι) (x v : ι → ℝ → ℝ) :
    ∑ i ∈ I, weight a R l A i * (x i 0 ^ 2 + v i 0 ^ 2) =
    ∑ i ∈ I \ A, freq R a (l i)^2 * (x i 0 ^ 2 + v i 0 ^ 2) := by
  have he : I \ A = I.filter (fun i => i ∉ A) := by ext; simp
  rw [he, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A <;> simp [weight, hi]

theorem weight_nonneg (a R : ℝ) (l : ι → ℕ) (A : Finset ι) (i : ι) :
    0 ≤ weight a R l A i := by
  unfold weight
  split <;> positivity

namespace Box

variable (h : Box a R β B L C U S H l ω γ I A j)
include h

theorem phase_le (x v : ι → ℝ → ℝ) :
    ∑ i ∈ I, weight a R l A i * (x i 0 ^ 2 + v i 0 ^ 2) ≤ fourth a R l I A x v := by
  rw [sum_passive]
  exact sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (h.unit _) (by decide : (2:ℕ) ≤ 4))
      (by positivity)

theorem phase_subset {P : Finset ι} (hp : P ⊆ I) (x v : ι → ℝ → ℝ) :
    ∑ i ∈ P, weight a R l A i * (x i 0 ^ 2 + v i 0 ^ 2) ≤ fourth a R l I A x v := by
  refine le_trans ?_ (h.phase_le x v)
  exact sum_le_sum_of_subset_of_nonneg hp fun _ _ _ =>
    mul_nonneg (weight_nonneg ..) (by positivity)

theorem sigma_le {P : Finset ι} (hp : P ⊆ I) (hd : Disjoint P A) (x v : ι → ℝ → ℝ) :
    moment P (relative a R j ω) x v 0 ≤ C * err U R a j * fourth a R l I A x v := by
  have hg := mul_nonneg (zero_le_one.trans h.one) (h.schedule.errpos j).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.phase_subset hp x v) hg)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_right
    (h.passive (hp hi) (disjoint_left.mp hd hi)) (by positivity)).trans_eq (mul_assoc ..)

theorem sigma_small {P : Finset ι} (hp : P ⊆ I) (hd : Disjoint P A)
    (hN : fourth a R l I A x v ≤ ε) (he : C*ε ≤ 1) :
    moment P (relative a R j ω) x v 0 ≤ err U R a j := by
  have hr := (h.schedule.errpos j).le
  have ht := (mul_le_mul_of_nonneg_left hN (zero_le_one.trans h.one)).trans he
  exact (h.sigma_le hp hd x v).trans ((mul_right_comm C _ _).trans_le
    (mul_le_of_le_one_left hr ht))

theorem bounded (ht : 0 ≤ T)
    (hs : IsArc I β (relative a R j ω) (decay a R β j ω γ) x v (Set.Icc 0 T))
    (he : energy I β x v 0 ≤ C)
    (hN : fourth a R l I A x v ≤ ε)
    (hε : boost C T * (Arcs.ceiling C * ε) ≤ 1) :
    Bounded I β C T (err U R a j) (weight a R l A) (relative a R j ω)
      (decay a R β j ω γ) x v :=
  (h.window ht).bounded hs he ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((h.phase_le x v).trans hN)
      ((zero_le_one.trans h.one).trans (ceiling_ge (zero_le_one.trans h.one))))
    (by unfold boost; positivity)).trans hε)

end Box
end Damping.Transfer.Modal
