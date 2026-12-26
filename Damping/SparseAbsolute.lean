module

public import Damping.SparseString
public import Damping.GrowthEpsilon
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Absolute convergence of the prepared amplitudes

The summability is on all labels. The two low generations affect only
a finite sum, independently of any spectral multiplicity.
-/

noncomputable section
namespace Damping.Sparse
open Damping.Waits Filter

theorem absolute_of_prepared {R a μ C : ℝ} {H : ℕ → ℝ} {D : Type*} [Fintype D]
    {x v : ℕ × D → ℝ} (F : D)
    (hR : 1 ≤ R) (ha : 1 < a) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hH : ∀ j, Real.log (freq R a j) ^ 2 ≤ H j)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) →
      x i ^ 2 + v i ^ 2 ≤ (C * Real.exp (-μ * H (i.1 - 1))) ^ 2) :
    Summable (fun i => |x i| + |v i|) := by
  have ht : Tendsto (fun j => Real.log (freq R a j)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop
      (zero_lt_one.trans_le hR))
  have hl : ∀ᶠ j in atTop, Real.exp (-μ * H j) ≤ (freq R a j)⁻¹ := by
    filter_upwards [ht.eventually (eventually_ge_atTop (1/μ))] with j hj
    have hp := one_le_freq hR ha.le j
    have hn := Real.log_nonneg hp
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hμ).mp hj) hn
    have h₂ := mul_le_mul_of_nonneg_left (hH j) hμ.le
    refine (Real.exp_le_exp.mpr
      (show -μ * H j ≤ -Real.log (freq R a j) by linarith only [h₁,h₂])).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hp)]
  rw [← (Equiv.prodComm D ℕ).summable_iff]
  refine (summable_prod_of_nonneg (fun i => add_nonneg (abs_nonneg _) (abs_nonneg _))).mpr
    ⟨?_, (hasSum_fintype _).summable⟩
  intro d
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_norm_bounded_eventually_nat
    ((inv_freq_hasSum ha R).summable.mul_left (2*C)) ?_
  filter_upwards [hl, eventually_ge_atTop (1:ℕ)] with j hj hj'
  have h₀ : (j+1,d) ≠ (1,F) := by
    intro he
    have h : j+1 = 1 := congrArg Prod.fst he
    omega
  have h := hcoeff (j+1,d) (Nat.succ_pos _) h₀
  simp only [Nat.add_sub_cancel] at h
  obtain ⟨hx,hv⟩ := components_le (by positivity) h
  change ‖|x (j+1,d)| + |v (j+1,d)|‖ ≤ 2*C * (freq R a j)⁻¹
  rw [Real.norm_of_nonneg (by positivity)]
  linarith only [hx,hv,mul_le_mul_of_nonneg_left hj hC]

end Damping.Sparse
