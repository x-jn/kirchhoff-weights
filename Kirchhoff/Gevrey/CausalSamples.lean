module

public import Kirchhoff.Gevrey.CausalAngles

@[expose] public section

/-!
# Comparison by matching returns from their cuts

For either side of a mark the order of summation is increasing distance
from its cut. Thus skipped returns form a suffix on both sides. No
factor proportional to the waiting time multiplies the error on those
additional returns. The accumulated angle itself may be arbitrarily far
from the count times the nominal angle.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Causal

open Cascade Cascade.BandLimit
open Finset

/-- The two observed sums are formed from matched and skipped returns. -/
def Aligned (n n' : ℕ) (φ φ' θ δ κ : ℝ) : Prop :=
  ∃ u v : ℕ → ℝ,
    φ = ∑ j ∈ range n, u j ∧ φ' = ∑ j ∈ range n', v j ∧
      (∀ j < n, |v j - u j| ≤ δ) ∧ (∀ j < n'-n, |v (n+j) - θ| ≤ κ)

variable {n n' K : ℕ} {φ φ' θ δ κ ε : ℝ} {x y : Run} {i : Label} {m : ℕ}

theorem sum_error (u v : ℕ → ℝ) (h : ∀ j < n, |v j - u j| ≤ δ) :
    |(∑ j ∈ range n, v j) - ∑ j ∈ range n, u j| ≤ n * δ := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans_eq (by simp))

theorem Aligned.bound (h : Aligned n n' φ φ' θ δ κ) (hn : n ≤ n') :
    |φ' - (φ + ((n'-n : ℕ) : ℝ) * θ)| ≤ n * δ + ((n'-n : ℕ) : ℝ) * κ := by
  obtain ⟨u,v,rfl,rfl,hu,hv⟩ := h
  have he : (∑ j ∈ range n', v j) =
      (∑ j ∈ range n, v j) + ∑ j ∈ range (n'-n), v (n+j) := by
    rw [← sum_range_add, Nat.add_sub_of_le hn]
  have hv' := sum_error (fun _ => θ) (fun j => v (n+j)) hv
  rw [sum_const, card_range, nsmul_eq_mul] at hv'
  rw [he, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (sum_error u v hu) hv')

/-- Each half can use its own matching. In particular the two sides
may use different time units. -/
def Both (x y : Run) (i : Label) (m : ℕ) (θ δ κ : ℝ) : Prop :=
  ∀ r, r = 2*m ∨ r = 2*m-1 →
    Aligned (x.count m) (y.count m) (x.phase i r) (y.phase i r) θ δ κ

theorem Both.bound (h : Both x y i m θ δ κ)
    (hn : x.count m ≤ y.count m) (hK : y.count m - x.count m ≤ budget K)
    (hk : 0 ≤ κ) :
    |full y.phase i m - (full x.phase i m +
        2 * ((y.count m - x.count m : ℕ) : ℝ) * θ)| ≤
      2 * x.count m * δ + 2 * budget K * κ := by
  have h₁ := (h _ (.inl rfl)).bound hn
  have h₂ := (h _ (.inr rfl)).bound hn
  have he := (abs_add_le ..).trans (add_le_add h₁ h₂)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hK) hk
  rw [full, full, show x.phase i (2*m) + x.phase i (2*m-1) +
      2 * ((y.count m - x.count m : ℕ) : ℝ) * θ =
    (x.phase i (2*m) + ((y.count m - x.count m : ℕ) : ℝ) * θ) +
      (x.phase i (2*m-1) + ((y.count m - x.count m : ℕ) : ℝ) * θ) by ring,
    add_sub_add_comm]
  exact he.trans (by linarith only [h₃])

/-- Pointwise form of the common-prefix comparison. The cost per matched
step may depend on the generation and on the pair being compared. -/
def StepComparison (M : Model) (K : ℕ) (base : ℕ → ℕ) (runs : Set Run) (ε : ℝ) : Prop :=
  ∀ m t, ∀ x ∈ runs, ∀ y ∈ runs, Pair K M.H base m t x y →
    ∀ j, Inside t.2.1 t.2.2 j → j ≤ m →
      ∃ δ κ : ℝ, 0 ≤ κ ∧ 2 * x.count j * δ + 2 * budget K * κ ≤ ε ∧
        Both x y t.1 j (Elliptic.angle (M.U t.1 j)) δ κ

theorem StepComparison.comparison {M : Model} {base : ℕ → ℕ} {runs : Set Run}
    (h : StepComparison M K base runs ε) : Comparison M K base runs ε := by
  intro m t x hx y hy p
  have hstep := h m t x hx y hy p
  constructor
  · obtain ⟨δ,κ,hk,he,hb⟩ := hstep m p.test.inside le_rfl
    exact (hb.bound p.step.le p.range.2 hk).trans he
  · intro j hj hjm
    obtain ⟨δ,κ,hk,he,hb⟩ := hstep j hj hjm.le
    have hn := p.past j hjm
    have hh := (hb.bound hn.le (K := K) (by rw [hn, Nat.sub_self]; omega) hk).trans he
    simpa [hn] using hh

end Kirchhoff.Gevrey.Causal
