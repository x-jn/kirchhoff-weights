module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cluster histories

The product is chronological. These are estimates for actual transfers,
so the matrices in this file need not have determinant one.

At step s let the logarithmic growth budget be k(s), the frequency
change a(s), the change of path d(s), and the mixed change m(s).
The mixed estimate retains the product of the two first-order budgets.
This is essential for comparing two reconstructed cluster deviations.
-/
noncomputable section

namespace Damping.Clusters

open Finset Real

variable {R : Type*} [NormedRing R]

/-- Ordered propagation before step n. -/
def history (T : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => T n * history T n

/-- Algebraic identity for two coefficient changes within a single step. -/
theorem mixed_mul (x y u v X Y U V : R) :
    x * X - y * Y - (u * U - v * V) =
      x * (X - Y - (U - V)) + (x - y) * (Y - V) +
      (x - u) * (U - V) + (x - y - (u - v)) * V := by
  noncomm_ring

variable [NormOneClass R]
variable {T F U V : ℕ → R} {k a d m : ℕ → ℝ} {n : ℕ}

/-- Growth over a finite history, with no factor per step outside the exponential. -/
theorem history_norm (hT : ∀ s < n, ‖T s‖ ≤ exp (k s)) :
    ‖history T n‖ ≤ exp (∑ s ∈ range n, k s) := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history, sum_range_succ, exp_add, mul_comm]
    exact norm_mul_le_of_le (hT n (Nat.lt_succ_self n))
      (ih (fun s hs => hT s (Nat.lt_succ_of_lt hs)))

/-- Comparison with the centre frequency or with another path. -/
theorem history_sub (hT : ∀ s < n, ‖T s‖ ≤ exp (k s))
    (hF : ∀ s < n, ‖F s‖ ≤ exp (k s))
    (hTF : ∀ s < n, ‖T s - F s‖ ≤ exp (k s) * a s) :
    ‖history T n - history F n‖ ≤ exp (∑ s ∈ range n, k s) * ∑ s ∈ range n, a s := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    have hi := ih (fun s hs => hT s (Nat.lt_succ_of_lt hs))
      (fun s hs => hF s (Nat.lt_succ_of_lt hs))
      (fun s hs => hTF s (Nat.lt_succ_of_lt hs))
    have hf := history_norm (T := F) (k := k) (n := n)
      (fun s hs => hF s (Nat.lt_succ_of_lt hs))
    rw [history, history, sum_range_succ, sum_range_succ, exp_add]
    rw [show T n * history T n - F n * history F n =
        T n * (history T n - history F n) + (T n - F n) * history F n by noncomm_ring]
    exact (norm_add_le_of_le (norm_mul_le_of_le (hT n (Nat.lt_succ_self n)) hi)
      (norm_mul_le_of_le (hTF n (Nat.lt_succ_self n)) hf)).trans_eq (by ring)

/-- T and F refer to the same path at the variable and central frequencies.
U and V are the corresponding transfers of the second path. -/
theorem history_mixed
    (hT : ∀ s < n, ‖T s‖ ≤ exp (k s)) (hF : ∀ s < n, ‖F s‖ ≤ exp (k s))
    (hU : ∀ s < n, ‖U s‖ ≤ exp (k s)) (hV : ∀ s < n, ‖V s‖ ≤ exp (k s))
    (ha : ∀ s < n, 0 ≤ a s) (hd : ∀ s < n, 0 ≤ d s)
    (hTF : ∀ s < n, ‖T s - F s‖ ≤ exp (k s) * a s)
    (hUV : ∀ s < n, ‖U s - V s‖ ≤ exp (k s) * a s)
    (hTU : ∀ s < n, ‖T s - U s‖ ≤ exp (k s) * d s)
    (hFV : ∀ s < n, ‖F s - V s‖ ≤ exp (k s) * d s)
    (hm : ∀ s < n, ‖T s - F s - (U s - V s)‖ ≤ exp (k s) * (m s + 2 * a s * d s)) :
    ‖history T n - history F n - (history U n - history V n)‖ ≤
      exp (∑ s ∈ range n, k s) *
        ((∑ s ∈ range n, m s) + 2 * (∑ s ∈ range n, a s) * ∑ s ∈ range n, d s) := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    have restrict {p : ℕ → Prop} (h : ∀ s < n+1, p s) : ∀ s < n, p s :=
      fun s hs => h s (Nat.lt_succ_of_lt hs)
    have hi := ih (restrict hT) (restrict hF) (restrict hU) (restrict hV)
      (restrict ha) (restrict hd) (restrict hTF) (restrict hUV) (restrict hTU)
      (restrict hFV) (restrict hm)
    have hfv := history_sub (restrict hF) (restrict hV) (restrict hFV)
    have huv := history_sub (restrict hU) (restrict hV) (restrict hUV)
    have hv := history_norm (restrict hV)
    have hn := Nat.lt_succ_self n
    rw [history, history, history, history, mixed_mul]
    have bound := norm_add_le_of_le
      (norm_add_le_of_le
        (norm_add_le_of_le (norm_mul_le_of_le (hT n hn) hi)
          (norm_mul_le_of_le (hTF n hn) hfv))
        (norm_mul_le_of_le (hTU n hn) huv))
      (norm_mul_le_of_le (hm n hn) hv)
    refine bound.trans ?_
    simp only [sum_range_succ, exp_add]
    have ha' : 0 ≤ ∑ s ∈ range n, a s :=
      sum_nonneg fun s hs => restrict ha s (mem_range.mp hs)
    have hd' : 0 ≤ ∑ s ∈ range n, d s :=
      sum_nonneg fun s hs => restrict hd s (mem_range.mp hs)
    have hextra := mul_nonneg (mul_nonneg (exp_pos (k n)).le
      (exp_pos (∑ s ∈ range n, k s)).le)
      (add_nonneg (mul_nonneg (ha n hn) hd') (mul_nonneg (hd n hn) ha'))
    linarith only [hextra]

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem diff_apply (f g : E →L[ℝ] E) (v : E) :
    (f-g) v = f v - g v := rfl

/-- Reconstruct the discrepancy from the *initial* pair. No orbit
condition is imposed on the central sequence of the trial path. -/
def deviation (T F : ℕ → E →L[ℝ] E) (n : ℕ) (z : E) : E :=
  (history T n - history F n) z

theorem deviation_zero (T F : ℕ → E →L[ℝ] E) (z : E) :
    deviation T F 0 z = 0 := by simp [deviation, history]

/-- At a fixed point the discrepancy reproduces the true evolved data. -/
theorem reconstruct {T F : ℕ → E →L[ℝ] E} {Z : ℕ → E} {n : ℕ}
    (h : ∀ s < n, Z (s+1) = F s (Z s)) :
    Z n + deviation T F n (Z 0) = history T n (Z 0) := by
  have hZ : Z n = history F n (Z 0) := by
    induction n with
    | zero => simp [history]
    | succ n ih =>
      rw [h n (Nat.lt_succ_self n), ih (fun s hs => h s (Nat.lt_succ_of_lt hs)), history]
      rfl
  unfold deviation
  rw [hZ, diff_apply]
  abel

variable [Nontrivial E]

theorem deviation_norm {T F : ℕ → E →L[ℝ] E}
    (hT : ∀ s < n, ‖T s‖ ≤ exp (k s)) (hF : ∀ s < n, ‖F s‖ ≤ exp (k s))
    (hTF : ∀ s < n, ‖T s - F s‖ ≤ exp (k s) * a s) (z : E) :
    ‖deviation T F n z‖ ≤
      (exp (∑ s ∈ range n, k s) * ∑ s ∈ range n, a s) * ‖z‖ :=
  (ContinuousLinearMap.le_opNorm _ z).trans
    (mul_le_mul_of_nonneg_right (history_sub hT hF hTF) (norm_nonneg _))

theorem deviation_sub {T F U V : ℕ → E →L[ℝ] E}
    (hT : ∀ s < n, ‖T s‖ ≤ exp (k s)) (hF : ∀ s < n, ‖F s‖ ≤ exp (k s))
    (hU : ∀ s < n, ‖U s‖ ≤ exp (k s)) (hV : ∀ s < n, ‖V s‖ ≤ exp (k s))
    (ha : ∀ s < n, 0 ≤ a s) (hd : ∀ s < n, 0 ≤ d s)
    (hTF : ∀ s < n, ‖T s - F s‖ ≤ exp (k s) * a s)
    (hUV : ∀ s < n, ‖U s - V s‖ ≤ exp (k s) * a s)
    (hTU : ∀ s < n, ‖T s - U s‖ ≤ exp (k s) * d s)
    (hFV : ∀ s < n, ‖F s - V s‖ ≤ exp (k s) * d s)
    (hm : ∀ s < n, ‖T s - F s - (U s - V s)‖ ≤ exp (k s) * (m s + 2 * a s * d s))
    (z z' : E) :
    ‖deviation T F n z - deviation U V n z'‖ ≤
      exp (∑ s ∈ range n, k s) *
        ((∑ s ∈ range n, a s) * ‖z - z'‖ +
          ((∑ s ∈ range n, m s) + 2 * (∑ s ∈ range n, a s) *
            ∑ s ∈ range n, d s) * ‖z'‖) := by
  let Q := history T n - history F n - (history U n - history V n)
  have hQ := history_mixed hT hF hU hV ha hd hTF hUV hTU hFV hm
  have hZ : ‖Q z'‖ ≤ _ := (Q.le_opNorm z').trans
    (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have heq : deviation T F n z - deviation U V n z' =
      deviation T F n (z - z') + Q z' := by
    simp only [deviation, Q, map_sub, diff_apply]
    abel
  rw [heq]
  exact (norm_add_le_of_le (deviation_norm hT hF hTF _) hZ).trans_eq (by ring)

end Vectors
end Damping.Clusters
