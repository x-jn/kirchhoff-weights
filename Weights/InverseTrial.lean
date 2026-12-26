module

public import Weights.InverseChart
public import Weights.InverseClosed

@[expose] public section

/-!
# A common smallness condition for old and new active trials

The trial displacement is divided by the weight at the input. The
deviation from the nominal reference has two contributions, the
previous pure-radius error and the movement of the parameters.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse

def reserve (R H D : ℝ) := min (min R 1) (threshold H D / (H+1))

variable {R H D w : ℝ}

theorem reserve_pos (hR : 0 < R) (hH : 1 ≤ H) (hD : 0 < D) :
    0 < reserve R H D :=
  lt_min (lt_min hR one_pos) (div_pos (threshold_pos hH hD) (by linarith))

theorem reserve_le (hH : 1 ≤ H) :
    (H+1) * reserve R H D ≤ threshold H D :=
  (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith : 0 ≤ H+1)).trans_eq
    (mul_div_cancel₀ _ (by linarith : H+1 ≠ 0))

variable {J : Type*} [Fintype J] {s : J → ℝ} {x y z : Space J}

structure TrialInput (s : J → ℝ) (x y z : Space J) (R H D : ℝ) : Prop where
  model : ‖x-z‖ ≤ reserve R H D
  trial : ‖y-z‖ ≤ reserve R H D
  model_size : ∀ j, s j < 1 → ‖x j‖ ≤ H*s j ∧ ‖x j-z j‖ ≤ threshold H D * s j
  trial_size : ∀ j, s j < 1 → ‖y j‖ ≤ H*s j


theorem trial_input (hR : 0 < R) (hH : 1 ≤ H) (hD : 0 < D)
    (hs : ∀ j, 0 < s j ∧ s j ≤ 1)
    (hx : ∀ j, ‖x j-z j‖ ≤ s j * (reserve R H D / 2))
    (hz : ∀ j, s j < 1 → ‖z j‖ ≤ (H-1) * s j)
    (hy : ∀ j, ‖y j-x j‖ ≤ w * s j * D)
    (hw : w * D ≤ reserve R H D / 2) :
    TrialInput s x y z R H D := by
  have hr := reserve_pos hR hH hD
  have hr' : reserve R H D ≤ 1 := min_le_of_left_le (min_le_right _ _)
  have hx' (j : J) : ‖x j-z j‖ ≤ s j * reserve R H D :=
    (hx j).trans (mul_le_mul_of_nonneg_left (half_le_self hr.le) (hs j).1.le)
  have hy' (j : J) : ‖y j-z j‖ ≤ s j * reserve R H D := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (x j) _).trans
      ((add_le_add (hy j) (hx j)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hw (hs j).1.le]
  have norm {u : Space J} (h : ∀ j, ‖u j-z j‖ ≤ s j * reserve R H D) :
      ‖u-z‖ ≤ reserve R H D :=
    (pi_norm_le_iff_of_nonneg hr.le).mpr fun j =>
      (h j).trans (mul_le_of_le_one_left hr.le (hs j).2)
  have size (j : J) (hj : s j < 1) {u : Plane} (hu : ‖u-z j‖ ≤ s j * reserve R H D) :
      ‖u‖ ≤ H*s j := by
    refine (norm_le_norm_sub_add _ (z j)).trans ((add_le_add hu (hz j hj)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hr' (hs j).1.le]
  have hδ : reserve R H D ≤ threshold H D :=
    (le_mul_of_one_le_left hr.le (by linarith : 1 ≤ H+1)).trans (reserve_le hH)
  refine ⟨norm hx',norm hy',fun j hj => ⟨size j hj (hx' j),?_⟩,fun j hj => size j hj (hy' j)⟩
  rw [mul_comm]
  exact (hx' j).trans (mul_le_mul_of_nonneg_left hδ (hs j).1.le)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set (P × Space J)} {F : P → Space J → Space J}
    {T : J → P → Space J → Transfer} {p q q' : P} {X x' : Space J}
    {B η V : ℝ}

/-- The old active input need not be a point of the ideal orbit. -/
theorem TrialInput.old (h : TrialInput s x y z R H D)
    (hd : ShotDomain K R H F T s) (hH : 1 ≤ H)
    (hp : (p,z) ∈ K) (hq : ‖q-p‖ ≤ reserve R H D)
    (hs : ∀ j, 0 < s j) {f : Space J → Space J} (h₀ : f x = x')
    (h₁ : OutputComparison s y X (f y) (w*B))
    (hm : Mixed (F q) (fun j => T j q) s f x y η) (hη : η ≤ reserve R H D) :
    ShotComparison s (fderiv ℝ (F p) z) x x' y X H B (threshold H D) w := by
  refine ShotComparison.old (p := z) h.trial_size h₁ ?_ hs h₀
  refine hd.linearize (zero_le_one.trans hH) le_rfl hp
    (min_le_of_left_le (min_le_left _ _)) hq h.model h.trial h.model_size hm ?_
  exact (show H*reserve R H D + η ≤ (H+1)*reserve R H D by linarith).trans (reserve_le hH)

theorem TrialInput.fresh (h : TrialInput s x y z R H D)
    (hd : ShotDomain K R H F T s) (hH : 1 ≤ H)
    (hp : (p,z) ∈ K) (hq : ‖q-p‖ ≤ reserve R H D)
    (hq' : ‖q'-p‖ ≤ reserve R H D)
    (hw : 0 ≤ w) (h₁ : OutputComparison s y X (F q' y) (w*B))
    (h₂ : ‖q'-q‖ ≤ w * V) (hB : H*V ≤ B)
    (h₄ : ∀ j, ‖(F q x-x') j‖ ≤ s j * (w*B)) :
    ShotComparison s (fderiv ℝ (F p) z) x x' y X H B (threshold H D) w := by
  have hnn := zero_le_one.trans hH
  refine hd.new_edge hnn le_rfl hp (min_le_of_left_le (min_le_left _ _)) hq hq'
    h.model h.trial h.model_size h.trial_size ?_ h₁ ?_ h₄
  · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      ((norm_nonneg _).trans hq)).trans (reserve_le hH)
  · exact (mul_le_mul_of_nonneg_left h₂ hnn).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hB hw)

end Kirchhoff.Weights.Inverse
