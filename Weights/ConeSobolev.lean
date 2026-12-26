module

public import Weights.ConeMoments
public import Weights.ConeWords

/-!
# A finite Sobolev estimate with a moving apex

The pointwise estimate uses only the L² norms of the ordered coordinate
derivatives through order d+1. The recursive expression for the right
hand side is a finite linear combination of squared norms. Its continuity
in an external parameter follows from continuity of each L² class.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.Cone

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

variable {d : ℕ} {x : Space d} {D Ω U : Set (Space d)} {f : Space d → ℝ} {K : ℝ}

/-- Finite weighted sum of squared L² norms after n radial steps. -/
def cost (K : ℝ) : ℕ → (List (Fin d) → ℝ) → ℝ
  | 0, A => A []
  | n+1, A => 2 * A [] + 4 * (K * ∑ i, cost K n (fun w => A (w ++ [i])))

/-- Explicit right hand side for the pointwise estimate. -/
def total (K : ℝ) (A : List (Fin d) → ℝ) : ℝ :=
  2 * cost K d A + K * ∑ i, cost K d (fun w => A (w ++ [i]))

theorem Rays.moment_le (h : Rays x D Ω U) (ho : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hk : 0 ≤ K) (hK : ∀ v ∈ D, ‖v‖ ^ 2 ≤ K)
    {n k : ℕ} (hn : d ≤ k + n)
    {a : List (Fin d) → H U} (ha : ∀ w, w.length ≤ n → partialWord w f =ᵐ[μ U] a w) :
    moment x D k f ≤ cost K n (fun w => ‖a w‖ ^ 2) := by
  induction n generalizing k f a with
  | zero =>
    rw [cost]
    exact h.high hf.continuousOn (ha [] le_rfl) (by simpa using hn)
  | succ n ih =>
    rw [cost]
    apply (h.step ho hf hK (ha [] (Nat.zero_le _)) k).trans
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hk) (by norm_num))
    intro i _
    refine ih (BoundaryJet.partialD_smooth ho hf i) (k := k+1) (a := fun w => a (w ++ [i]))
      (by omega) ?_
    intro w hw
    rw [append_dir]
    exact ha _ (by simp [hw])

/-- Pointwise Sobolev bound from an inward cone, valid in every dimension. -/
theorem Rays.sobolev (h : Rays x D Ω U) (ho : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hk : 0 ≤ K) (hK : ∀ v ∈ D, ‖v‖ ^ 2 ≤ K)
    {a : List (Fin d) → H U} (ha : ∀ w, w.length ≤ d+1 → partialWord w f =ᵐ[μ U] a w) :
    volume.real D * f x ^ 2 ≤ total K (fun w => ‖a w‖ ^ 2) := by
  apply (h.start ho hf hK).trans
  unfold total
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (h.moment_le ho hf hk hK (n := d) (by simp) (a := a)
        (fun w hw => ha w (hw.trans (Nat.le_succ _)))) (by norm_num)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hk
    intro i _
    refine h.moment_le ho (BoundaryJet.partialD_smooth ho hf i) hk hK (n := d) (by simp)
      (a := fun w => a (w ++ [i])) ?_
    intro w hw
    rw [append_dir]
    exact ha _ (by simp [hw])

section Parameter

variable {E : Type*} [TopologicalSpace E] {P : Set E} {A : List (Fin d) → E → ℝ}

theorem continuousOn_cost (h : ∀ w, ContinuousOn (A w) P) (K : ℝ) (n : ℕ) :
    ContinuousOn (fun t => cost K n (fun w => A w t)) P := by
  induction n generalizing A with
  | zero => exact h []
  | succ n ih =>
    simp only [cost]
    refine (continuousOn_const.mul (h [])).add
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_finsetSum _ ?_)))
    intro i _
    exact ih (A := fun w => A (w ++ [i])) (fun w => h _)

theorem continuousOn_total (h : ∀ w, ContinuousOn (A w) P) (K : ℝ) :
    ContinuousOn (fun t => total K (fun w => A w t)) P := by
  unfold total
  refine (continuousOn_const.mul (continuousOn_cost h K d)).add
    (continuousOn_const.mul (continuousOn_finsetSum _ ?_))
  intro i _
  exact continuousOn_cost (A := fun w => A (w ++ [i])) (fun w => h _) K d

end Parameter

end Kirchhoff.Weights.Domains.Cone
