module

public import Weights.PhaseStep
public import Kirchhoff.Cascade.BandLimit

@[expose] public section

/-!
# Scores between cuts and the transfer cost of a perturbation

The test interval starts at the outgoing cut of the first hyperbolic
mark and ends just after the last flight. No hyperbolic endpoint
returns occur in this product. In particular a bound on its partial
products can be obtained from elliptic half-stays and flights alone.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Products Cascade.Directions Cascade.BandLimit Finset

/-- Chronological transfer over the half-open interval [a,b). -/
def travel (T : ℕ → Op) (a b : ℕ) : Op := segment T a (b-a)

@[simp] theorem travel_self (T : ℕ → Op) (a : ℕ) : travel T a a = 1 := by
  simp [travel]

@[simp] theorem travel_one (T : ℕ → Op) (a : ℕ) : travel T a (a+1) = T a := by
  simp [travel, segment_succ]

theorem travel_split (T : ℕ → Op) {a m b : ℕ} (h₁ : a ≤ m) (h₂ : m ≤ b) :
    travel T a b = travel T m b * travel T a m := by
  unfold travel
  rw [show b-a = m-a + (b-m) by omega, segment_add,
    show a+(m-a) = m by omega]

theorem travel_congr {U V : ℕ → Op} {a b : ℕ}
    (h : ∀ s, a ≤ s → s < b → U s = V s) :
    travel U a b = travel V a b := by
  by_cases hab : a ≤ b
  · have aux (n : ℕ) (hn : a+n ≤ b) : segment U a n = segment V a n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [segment_succ, segment_succ, h (a+n) (by omega) (by omega), ih (by omega)]
    exact aux _ (by omega)
  · simp [travel, Nat.sub_eq_zero_of_le (le_of_not_ge hab)]

/-- Every subproduct between the two cuts is bounded by B. -/
def ProductBound (T : ℕ → Op) (a b : ℕ) (B : ℝ) : Prop :=
  ∀ s n, a ≤ s → s+n ≤ b → ‖segment T s n‖ ≤ B

theorem ProductBound.travel_le {T : ℕ → Op} {a b : ℕ} {B : ℝ}
    (h : ProductBound T a b B) (hab : a ≤ b) : ‖travel T a b‖ ≤ B :=
  h a (b-a) le_rfl (by omega)

/-- Telescope with one actual prefix and one model suffix. All dependence
on the interval length is through the sum of the one-step weights. -/
theorem travel_change {U V : ℕ → Op} {a b : ℕ} {B C : ℝ} {w : ℕ → ℝ}
    (hB : 0 ≤ B) (hu : ProductBound U a b B) (hv : ProductBound V a b B)
    (he : ∀ s, a ≤ s → s < b → ‖U s - V s‖ ≤ C * w s) :
    ‖travel U a b - travel V a b‖ ≤ (B^2 * C) * ∑ s ∈ Ico a b, w s := by
  unfold travel
  rw [segment_sub, sum_Ico_eq_sum_range, mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro j hj
  have hj' := mem_range.mp hj
  have hv' := hv (a+j+1) (b-a-(j+1)) (by omega) (by omega)
  have hu' := hu a j le_rfl (by omega)
  have hd := he (a+j) (by omega) (by omega)
  have hs := (norm_mul_le ..).trans
    (mul_le_mul hv' hd (norm_nonneg _) hB)
  exact (norm_mul_le ..).trans
    ((mul_le_mul hs hu' (norm_nonneg _) ((norm_nonneg _).trans hs)).trans_eq (by ring))

/-- Testing a difference against a fixed row and vector. -/
theorem eval_change (β : Row) (α : Plane) (U V : Op) :
    |β (U α) - β (V α)| ≤ ‖β‖ * (‖U - V‖ * ‖α‖) := by
  rw [← map_sub, ← Real.norm_eq_abs]
  change ‖β ((U-V) α)‖ ≤ _
  exact (β.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((U-V).le_opNorm _) (norm_nonneg _))

/-- A score consists of a fixed outgoing vector, all transfers between
the two cuts, and the fixed incoming covector. -/
def cutScore (α : Label → ℕ → Plane) (β : Label → ℕ → Row)
    (first last : ℕ → ℕ) (T : Label → ℕ → Op) : Score :=
  fun i a b => β i b (travel (T i) (first a) (last b) (α i a))

variable {K M L : ℕ} {H : Label → ℕ → Prop}
  {α : Label → ℕ → Plane} {β : Label → ℕ → Row}
  {first last : ℕ → ℕ} {U V : Label → ℕ → Op}

theorem cutScore_flight {i : Label} (h : last (M+1) = first M + 1) :
    cutScore α β first last U i M (M+1) = β i (M+1) (U i (first M) (α i M)) := by
  rw [cutScore, h, travel_one]

/-- The last factor contains exactly the outgoing half and its flight.
Its length is allowed to vary while the product ending at m stays fixed. -/
theorem cutScore_split {i : Label} {a b m : ℕ} (ha : first a ≤ m) (hb : m ≤ last b) :
    cutScore α β first last U i a b =
      β i b (travel (U i) m (last b) (travel (U i) (first a) m (α i a))) := by
  rw [cutScore, travel_split _ ha hb]
  rfl

/-- Old cut locations can be compared only on the retained indices.
Unspecified values on future edges play no role. -/
theorem cutScore_prefix {first' last' : ℕ → ℕ}
    (hf : ∀ a < M, first' a = first a)
    (hl : ∀ b ≤ M, last' b = last b)
    (hu : ∀ i a b, MarkTest K H i a b → b ≤ M →
      ∀ s, first a ≤ s → s < last b → U i s = V i s) :
    ∀ i a b, MarkTest K H i a b → b ≤ M →
      cutScore α β first' last' U i a b = cutScore α β first last V i a b := by
  intro i a b t hb
  rw [cutScore, cutScore, hf a (t.lt.trans_le hb), hl _ hb, travel_congr (hu _ _ _ t hb)]

/-- With the uniform bounds on the two endpoint factors and each subproduct
included in B, the loss is at most B⁴ C times a single row sum. -/
theorem cutScore_close {B C : ℝ} {w : ℕ → ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : ∀ s < L, 0 ≤ w s)
    (bounds : ∀ i a b, MarkTest K H i a b → b ≤ M →
      last b ≤ L ∧ ‖α i a‖ ≤ B ∧ ‖β i b‖ ≤ B ∧
      ProductBound (U i) (first a) (last b) B ∧
      ProductBound (V i) (first a) (last b) B)
    (step : ∀ i a b, MarkTest K H i a b → b ≤ M →
      ∀ s, first a ≤ s → s < last b → ‖U i s - V i s‖ ≤ C * w s) :
    Close K H M (cutScore α β first last U) (cutScore α β first last V)
      (B^4 * C * ∑ s ∈ range L, w s) := by
  intro i a b t hb
  obtain ⟨hl,hα,hβ,hu,hv⟩ := bounds i a b t hb
  have hsum : ∑ s ∈ Ico (first a) (last b), w s ≤ ∑ s ∈ range L, w s := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le hl)
    · exact fun j hj _ => hw _ (mem_range.mp hj)
  have hd := (travel_change hB hu hv (step i a b t hb)).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hx := mul_le_mul hd hα (norm_nonneg _) ((norm_nonneg _).trans hd)
  exact (eval_change _ _ _ _).trans
    ((mul_le_mul hβ hx (by positivity) hB).trans_eq (by ring))

end Kirchhoff.Weights.Phase
