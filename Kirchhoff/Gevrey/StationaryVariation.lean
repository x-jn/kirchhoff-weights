module

public import Kirchhoff.Gevrey.StationaryScale
public import Kirchhoff.Gevrey.MovingProductData

@[expose] public section

/-!
# From stationary internal returns to total variation

The physical comparison of two consecutive returns only needs the
increment of the internal input, an exponentially small exterior term,
and the small motion of the slow modes. The same estimate works for
the scalar coefficient means and for actual return matrices. Both
observables are indexed by distance from the cut.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Stationary

open Kirchhoff.Cascade Cascade.Directions Real Finset Filter Scale
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
  {α ν θ K C ε ζ M : ℝ} {n D : ℕ} {out : Bool} {u : ℕ → Pair} {A : PairOp}
  {T : ℕ → E}

/-- Chronological source of the earlier return in the pair with cut
indices j and j+1. -/
def pairSource (out : Bool) (n j : ℕ) : ℕ := if out then n-2-j else j

theorem pairSource_spec {j : ℕ} (hj : j+1 < n) (out : Bool) :
    pairSource out n j + 1 < n ∧
      min (depth out n (pairSource out n j)) (depth out n (pairSource out n j + 1)) = j := by
  cases out <;> simp only [pairSource,depth,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Estimate for a single pair of adjacent returns, given by the
short-arc comparison. No assumptions at unused entries are needed. -/
def Adjacent (T : ℕ → E) (M α ζ : ℝ) (out : Bool) (n D : ℕ) (u : ℕ → Pair) : Prop :=
  ∀ j, D ≤ j → j+1 < n →
    ‖T j - T (j+1)‖ ≤ M * (‖inc u (pairSource out n j)‖ + fade α j + ζ)

theorem fade_sum (hα : 0 < α) (D m : ℕ) :
    (∑ j ∈ range m, fade α (D+j)) ≤ fade α D * (1 / (1-exp (-α))) := by
  have hq := exp_lt_one_iff.mpr (neg_neg_of_pos hα)
  simp_rw [fade_add, fade_pow]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (sub_pos.mpr hq)]
  linarith only [geom_sum_mul (exp (-α)) m, pow_nonneg (exp_pos (-α)).le m]

theorem Half.pair_sum (h : Half A α θ C ε ζ out n D u)
    (hg : Green A ν θ K) (hν : ν ≤ α) :
    (∑ j ∈ range (n-D-1), ‖inc u (pairSource out n (D+j))‖) ≤
      K*C * ((n:ℝ)*ζ + 2/(1-exp (-ν)) * (ε + fade α D)) := by
  let f (j : ℕ) := pairSource out n (D+j)
  have hf : Set.InjOn f ↑(range (n-D-1)) := by
    intro j hj k hk he
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    cases out <;> simp only [f,pairSource,Bool.false_eq_true,ite_false,ite_true] at he <;> omega
  have hs : ∀ t ∈ (range (n-D-1)).image f, t < n ∧ D ≤ depth out n t := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hj' := mem_range.mp hj
    obtain ⟨hl,hr⟩ := pairSource_spec (show D+j+1 < n by omega) out
    unfold f
    omega
  have he := h.sum_le hg hν hs
  rw [sum_image hf] at he
  exact he

/-- One quantitative bound with both small parameters displayed. -/
theorem Half.observable (h : Half A α θ C ε ζ out n D u)
    (hg : Green A ν θ K) (hν : ν ≤ α) (hM : 0 ≤ M) (ht : Adjacent T M α ζ out n D u) :
    (∑ j ∈ range (n-D-1), ‖T (D+j) - T (D+j+1)‖) ≤
      M * (K*C * ((n:ℝ)*ζ + 2/(1-exp (-ν)) * (ε + fade α D)) +
        fade α D * (1/(1-exp (-α))) + (n:ℝ)*ζ) := by
  calc
    _ ≤ ∑ j ∈ range (n-D-1), M * (‖inc u (pairSource out n (D+j))‖ + fade α (D+j) + ζ) := by
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      exact ht _ (by omega) (by omega)
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (h.pair_sum hg hν) (fade_sum h.exponent _ _))
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) h.motion)) hM

end Kirchhoff.Gevrey.Stationary
