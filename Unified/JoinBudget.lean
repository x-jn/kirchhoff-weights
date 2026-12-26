module

public import Unified.StageCalendar
public import Unified.JoinTimes

@[expose] public section

/-!
# Physical durations and the budget for dissipation

Every step has a duration comparable to the reciprocal frequency. Its
energy loss is controlled by the generally larger damping scale.
-/

noncomputable section
namespace Kirchhoff.Unified.Join
open Damping.Waits Kirchhoff.Duration Finset
open Stage

def boundary (S H : ℕ → ℝ) (p : ℕ → ℕ) := nodeStart (generationSteps S H p)

theorem boundary_zero (S H : ℕ → ℝ) (p : ℕ → ℕ) : boundary S H p 0 = 0 := by
  simp [boundary, nodeStart]

theorem boundary_strict (S H : ℕ → ℝ) (p : ℕ → ℕ) : StrictMono (boundary S H p) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [boundary, nodeStart_succ]
  exact Nat.lt_add_of_pos_right (generationSteps_pos _ _ _ _)

variable {R a c C : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {N j W s : ℕ}

theorem owns_step (hs : s ∈ Finset.Ico (boundary S H p j) (boundary S H p (j+1))) :
    nodeGen S H p s = j :=
  generation_eq (generationSteps_pos S H p) (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2

def lo (R a c : ℝ) (j : ℕ) := c / Damping.Waits.freq R a j
def hi (R a C : ℝ) (W : ℕ) (U H : ℕ → ℝ) (j : ℕ) :=
  (Stage.count W * C) * (H (j+1) * err U R a j)

theorem hi_sum (h : Schedule a R U S H) (C : ℝ) (W : ℕ) :
    Summable (hi R a C W U H) :=
  h.finite_shift.mul_left _

theorem freq_positive (h : Schedule a R U S H) (j : ℕ) :
    0 < Damping.Waits.freq R a j := mul_pos h.rpos (pow_pos h.apos _)

theorem duration_bounds (h : Schedule a R U S H) (hp : Allowed S H W p)
    (hc : 0 < c) (hC : 0 < C) {d : ℕ → ℝ} (hj : j < N)
    (hd : ∀ s < boundary S H p N,
      d s ∈ Set.Icc (lo R a c (nodeGen S H p s)) (lo R a C (nodeGen S H p s))) :
    spans (boundary S H p) d N j ∈ Set.Icc (lo R a c j) (hi R a C W U H j) := by
  have hs := boundary_strict S H p
  have hstep : ∀ s ∈ Finset.Ico (boundary S H p j) (boundary S H p (j+1)),
      d s ∈ Set.Icc (lo R a c j) (lo R a C j) := by
    intro s hm
    have h' := hd s ((Finset.mem_Ico.mp hm).2.trans_le (hs.monotone hj))
    rwa [owns_step hm] at h'
  rw [spans_eq hs.monotone hj]
  have hf := freq_positive h j
  have hh := hs (Nat.lt_succ_self j)
  constructor
  · have ha := Finset.mem_Ico.mpr (show boundary S H p j ≤ boundary S H p j ∧
        boundary S H p j < boundary S H p (j+1) from ⟨le_rfl,hh⟩)
    exact (hstep _ ha).1.trans (Finset.single_le_sum
      (fun i hi => (div_pos hc hf).le.trans (hstep i hi).1) ha)
  · have hsize : (generationSteps S H p j : ℝ) ≤ Stage.count W * H (j+1) :=
      (generationSteps_bounds h.Sle h.Smono h.Hmono h.upper hp j).2
    have hcard : (Finset.Ico (boundary S H p j) (boundary S H p (j+1))).card =
        generationSteps S H p j := by
      rw [Nat.card_Ico, boundary, nodeStart_succ, Nat.add_sub_cancel_left]
    calc
      _ ≤ ∑ _s ∈ Finset.Ico (boundary S H p j) (boundary S H p (j+1)), lo R a C j :=
        Finset.sum_le_sum fun s hm => (hstep s hm).2
      _ = generationSteps S H p j * (C / Damping.Waits.freq R a j) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, lo]
      _ ≤ (Stage.count W * H (j+1)) * (C / Damping.Waits.freq R a j) :=
        mul_le_mul_of_nonneg_right hsize (div_pos hC hf).le
      _ ≤ (Stage.count W * H (j+1)) * (C / Damping.Waits.freq R a j) * U j :=
        le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (Stage.count_nonneg W) (h.Hnonneg _)) (div_pos hC hf).le)
          (h.one _)
      _ = hi R a C W U H j := by unfold hi err; ring

theorem paid_bound (h : Schedule a R U S H) (hp : Allowed S H W p)
    (hC : 0 ≤ C) {q : ℕ → ℝ} {n : ℕ}
    (hq : ∀ s < n, q s ≤ C * Stage.radius a R U S H p s) :
    start q n ≤ C * (Stage.count W * Stage.total a R U H) := by
  refine (Finset.sum_le_sum fun s hs => hq s (Finset.mem_range.mp hs)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sum_radius hp n) hC

end Kirchhoff.Unified.Join
