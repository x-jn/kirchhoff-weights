module

public import Weights.ClusterEnergy

@[expose] public section

/-!
# The nonlinear field on a finite product of cluster spaces

A finite set of clusters can contain infinitely many frequencies. The
pointwise oscillator field acts on the Banach space of continuous
functions on these compact sets. The explicit Lipschitz bounds use
the finite label count, never compactness of a ball of functions.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Finset Set Metric

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]

/-- The parameter already includes the time unit on the current arc.
Its second coordinate is twice the scaled damping coefficient. -/
def frozen (p : Curves Ω) (c : ℝ) (z : Curves Ω) : Curves Ω :=
  fun j => ⟨fun ω => generator (1,c) (p j ω) (z j ω),
    ((generator (1,c)).continuous.comp (p j).continuous).clm_apply (z j).continuous⟩

omit [Fintype ι] [∀ j, CompactSpace (Ω j)] in
theorem frozen_apply (p : Curves Ω) (c : ℝ) (z : Curves Ω) (j : ι) (ω : Ω j) :
    frozen p c z j ω =
      ((p j ω).1 * (z j ω).2, -(p j ω).1 * c * (z j ω).1 - (p j ω).2 * (z j ω).2) := by
  change Damping.Clusters.generator 1 (p j ω) (1,c) (z j ω) = _
  rw [Damping.Clusters.generator_apply]
  ext <;> simp
  ring

theorem point_norm (z : Curves Ω) (j : ι) (ω : Ω j) : ‖z j ω‖ ≤ ‖z‖ :=
  ((z j).norm_coe_le_norm ω).trans (norm_le_pi_norm z j)

theorem frozen_bound (p : Curves Ω) (c : ℝ) (z : Curves Ω) :
    ‖frozen p c z‖ ≤ ‖p‖ * (2 * (1+|c|)) * ‖z‖ := by
  have hg : ‖generator (1,c)‖ ≤ 2*(1+|c|) := by
    refine (generator_bound _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left zero_le_one)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro ω
  exact op_param_bound (point_norm p j ω) hg (point_norm z j ω)

theorem frozen_sub (p : Curves Ω) (c d : ℝ) (z w : Curves Ω) :
    ‖frozen p c z - frozen p d w‖ ≤
      ‖p‖ * (2*(1+|c|)) * ‖z-w‖ + ‖p‖ * (2*|c-d|) * ‖w‖ := by
  have hg : ‖generator (1,c) - generator (1,d)‖ ≤ 2*|c-d| := by
    refine (generator_sub_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    simp [Prod.norm_def, Real.norm_eq_abs]
  have e : frozen p c z - frozen p d w =
      frozen p c (z-w) + (frozen p c w - frozen p d w) := by
    funext j
    apply ContinuousMap.ext
    intro ω
    change generator (1,c) (p j ω) (z j ω) - generator (1,d) (p j ω) (w j ω) =
      generator (1,c) (p j ω) (z j ω - w j ω) +
        (generator (1,c) (p j ω) (w j ω) - generator (1,d) (p j ω) (w j ω))
    rw [map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (frozen_bound p c _) ?_)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro ω
  exact op_param_bound (point_norm p j ω) hg (point_norm w j ω)

variable [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]

def coefficient (β : ℝ) (z : Curves Ω) : ℝ := β + strain ν 0 z

def field (β : ℝ) (p : Curves Ω) (z : Curves Ω) : Curves Ω :=
  frozen p (coefficient ν β z) z

theorem strain_zero (z : Curves Ω) :
    strain ν 0 z = ∑ j, average (ν j) (first (z j) * first (z j)) := by
  simp [strain, moment]

theorem kinetic_zero (z : Curves Ω) :
    kinetic ν 0 z = ∑ j, average (ν j) (second (z j) * second (z j)) := by
  simp [kinetic, moment]

theorem energy_zero (β : ℝ) (z : Curves Ω) :
    energy ν β 0 z = kinetic ν 0 z + β * strain ν 0 z + (1/2) * (strain ν 0 z)^2 := by
  rw [energy, potential, add_assoc]

theorem strain_bound (z : Curves Ω) :
    strain ν 0 z ≤ (Fintype.card ι : ℝ) * ‖z‖^2 := by
  rw [strain_zero]
  refine le_trans (b := ∑ _ : ι, ‖z‖^2) (sum_le_sum ?_) (by simp)
  intro j _
  have hf := (first_norm (z j)).trans (norm_le_pi_norm z j)
  rw [sq]
  exact (le_abs_self _).trans ((average_bound _ _).trans
    ((norm_mul_le _ _).trans (mul_le_mul hf hf (norm_nonneg _) (norm_nonneg _))))

theorem strain_sub_bound (z w : Curves Ω) :
    |strain ν 0 z - strain ν 0 w| ≤
      (Fintype.card ι : ℝ) * ((‖z‖+‖w‖)*‖z-w‖) := by
  rw [strain_zero, strain_zero, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b := ∑ _ : ι, (‖z‖+‖w‖)*‖z-w‖) (sum_le_sum ?_) (by simp)
  intro j _
  refine (average_sub_bound _ _ _).trans ?_
  rw [show first (z j)*first (z j) - first (w j)*first (w j) =
      (first (z j) + first (w j))*(first (z j) - first (w j)) by ring]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
  · exact (norm_add_le _ _).trans (add_le_add
      ((first_norm (z j)).trans (norm_le_pi_norm z j))
      ((first_norm (w j)).trans (norm_le_pi_norm w j)))
  rw [← map_sub]
  exact (first_norm _).trans (norm_le_pi_norm (z-w) j)

theorem coefficient_sub (β : ℝ) (z w : Curves Ω) :
    |coefficient ν β z - coefficient ν β w| ≤
      (Fintype.card ι : ℝ) * ((‖z‖ + ‖w‖) * ‖z-w‖) := by
  unfold coefficient
  rw [add_sub_add_left_eq_sub]
  exact strain_sub_bound ν z w

theorem coefficient_bound (β : ℝ) (z : Curves Ω) :
    |coefficient ν β z| ≤ |β| + (Fintype.card ι : ℝ) * ‖z‖^2 := by
  unfold coefficient
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg (strain_nonneg ν _ _)]
  exact strain_bound ν z

/-- Lipschitz constant on the closed ball of radius B. -/
def sensitivity (β : ℝ) (p : Curves Ω) (B : ℝ) : ℝ :=
  ‖p‖ * (2 * (1 + (|β| + (Fintype.card ι : ℝ) * B^2))) +
    ‖p‖ * (2 * ((Fintype.card ι : ℝ) * (B+B))) * B

omit [∀ j, OpensMeasurableSpace (Ω j)] [∀ j, MeasurableSpace (Ω j)] in
theorem sensitivity_nonneg (β : ℝ) (p : Curves Ω) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ sensitivity β p B := by unfold sensitivity; positivity

theorem field_sub (β : ℝ) (p : Curves Ω) {z w : Curves Ω} {B : ℝ}
    (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖field ν β p z - field ν β p w‖ ≤ sensitivity β p B * ‖z-w‖ := by
  have hB := (norm_nonneg z).trans hz
  have hc : |coefficient ν β z| ≤ |β| + (Fintype.card ι : ℝ)*B^2 :=
    (coefficient_bound ν β z).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) (Nat.cast_nonneg _)))
  have hcc : |coefficient ν β z - coefficient ν β w| ≤
      (Fintype.card ι : ℝ) * ((B+B)*‖z-w‖) :=
    (coefficient_sub ν β z w).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (add_le_add hz hw) (norm_nonneg _)) (Nat.cast_nonneg _))
  refine (frozen_sub p (coefficient ν β z) (coefficient ν β w) z w).trans ?_
  unfold sensitivity
  rw [add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) zero_le_two) (norm_nonneg p))
      (norm_nonneg _)
  calc
    _ ≤ ‖p‖ * (2*((Fintype.card ι : ℝ)*((B+B)*‖z-w‖))) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcc zero_le_two)
        (norm_nonneg p)) hw (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem field_zero (β : ℝ) (p : Curves Ω) : field ν β p 0 = 0 := by
  funext j
  apply ContinuousMap.ext
  intro ω
  exact map_zero (generator (1,coefficient ν β 0) (p j ω))

theorem field_bound (β : ℝ) (p : Curves Ω) {z : Curves Ω} {B : ℝ} (hz : ‖z‖ ≤ B) :
    ‖field ν β p z‖ ≤ sensitivity β p B * ‖z‖ := by
  have h0 : ‖(0 : Curves Ω)‖ ≤ B := by rw [norm_zero]; exact (norm_nonneg z).trans hz
  simpa only [field_zero, sub_zero] using field_sub ν β p hz h0

end Kirchhoff.Weights.Cluster
