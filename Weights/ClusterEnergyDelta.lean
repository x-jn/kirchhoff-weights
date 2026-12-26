module

public import Weights.ClusterDistances
public import Weights.ClusterFlux

@[expose] public section

/-!
# Packet energy in the central path distance

Only the initial spectral corrections and a weighted moment of the two
central paths enter the estimate. In particular it applies after the
missing velocity has been set to zero.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
  {z y : ι → Pair} {h g : Curves Ω} {κ L : ι → ℝ} {M : ℝ}

omit [Fintype ι] [∀ j, OpensMeasurableSpace (Ω j)] [∀ j, MeasurableSpace (Ω j)] in
theorem size_nonneg (z y : ι → Pair) (hκ : ∀ j, 0 ≤ κ j) (j : ι) :
    0 ≤ initialSize z y κ j := by
  have := hκ j
  unfold initialSize
  positivity

omit [Fintype ι] in
theorem moment_change (z y : ι → Pair) (hh : ∀ j, ‖h j‖ ≤ κ j)
    (hg : ∀ j, ‖g j‖ ≤ κ j) (j : ι) :
    |position2 ν (assemble z h) j - position2 ν (assemble y g) j| ≤
      initialSize z y κ j * initialGap z y h g j ∧
    |velocity2 ν (assemble z h) j - velocity2 ν (assemble y g) j| ≤
      initialSize z y κ j * initialGap z y h g j := by
  have hs (q : Ω j) := Damping.Arcs.phase_sq_sub (X := (assemble z h j q).1)
    (V := (assemble z h j q).2) (Y := (assemble y g j q).1) (W := (assemble y g j q).2)
    (initialSize_bound (hh j) (hg j) q) (initialGap_bound z y h g j q)
  unfold position2 velocity2
  rw [← map_sub,← map_sub]
  constructor
  · apply average_ae_bound
    exact Filter.Eventually.of_forall fun q => by
      have hq := (hs q).1
      simp only [sq] at hq
      exact hq
  apply average_ae_bound
  exact Filter.Eventually.of_forall fun q => by
    have hq := (hs q).2
    simp only [sq] at hq
    exact hq

theorem strain_pair_bound (z y : ι → Pair) (hh : ∀ j, ‖h j‖ ≤ κ j)
    (hg : ∀ j, ‖g j‖ ≤ κ j) (hL : ∀ j, 1 ≤ L j)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M) :
    strain ν z h ≤ M ∧ strain ν y g ≤ M := by
  have hp (v : Curves Ω) (hv : ∀ j, ∀ q, ‖v j q‖ ≤ initialSize z y κ j) :
      strain ν 0 v ≤ M := by
    rw [← sum_position2]
    refine le_trans (sum_le_sum ?_) hm
    intro j _
    have hl : 1 ≤ L j ^ 2 := one_le_pow₀ (hL j)
    refine (le_abs_self _).trans (le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) hl))
    unfold position2
    apply average_ae_bound
    refine Filter.Eventually.of_forall ?_
    intro q
    change |(v j q).1 * (v j q).1| ≤ _
    rw [← sq,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Damping.Arcs.le_amp_fst _ _).trans (hv j q)) 2
  rw [← strain_assemble ν z h, ← strain_assemble ν y g]
  exact ⟨hp _ (fun j q => (le_add_of_nonneg_right (norm_nonneg (assemble y g j q))).trans
    (initialSize_bound (hh j) (hg j) q)), hp _ (fun j q =>
    (le_add_of_nonneg_left (norm_nonneg (assemble z h j q))).trans
      (initialSize_bound (hh j) (hg j) q))⟩

theorem phase_change_bound (z y : ι → Pair) (hh : ∀ j, ‖h j‖ ≤ κ j)
    (hg : ∀ j, ‖g j‖ ≤ κ j) (hL : ∀ j, 1 ≤ L j) (hM : 0 ≤ M)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M) :
    |strain ν z h - strain ν y g| ≤ (M+2)*pathGap L κ z y h g ∧
    |kinetic ν z h - kinetic ν y g| ≤ (M+2)*pathGap L κ z y h g := by
  have hk := fun j => (norm_nonneg _).trans (hh j)
  have hv := (weight_dominates hL (size_nonneg z y hk) (initialGap_nonneg z y h g)).trans
    (distance_bound z y h g hL hk hM hm)
  rw [← strain_assemble ν z h, ← strain_assemble ν y g,
    ← kinetic_assemble ν z h, ← kinetic_assemble ν y g,
    ← sum_position2,← sum_position2,← sum_velocity2,← sum_velocity2,
    ← sum_sub_distrib,← sum_sub_distrib]
  exact ⟨(abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ =>
    (moment_change ν z y hh hg j).1).trans hv), (abs_sum_le_sum_abs ..).trans
      ((sum_le_sum fun j _ => (moment_change ν z y hh hg j).2).trans hv)⟩

theorem energy_change_bound (β : ℝ) (z y : ι → Pair) (hh : ∀ j, ‖h j‖ ≤ κ j)
    (hg : ∀ j, ‖g j‖ ≤ κ j) (hL : ∀ j, 1 ≤ L j) (hM : 0 ≤ M)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M) :
    |energy ν β z h - energy ν β y g| ≤ (1+|β|+M)*(M+2)*pathGap L κ z y h g := by
  obtain ⟨hx,hv⟩ := phase_change_bound ν z y hh hg hL hM hm
  obtain ⟨hs,hr⟩ := strain_pair_bound ν z y hh hg hL hm
  have hc : |β + (strain ν z h + strain ν y g)/2| ≤ |β| + M := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (div_nonneg (add_nonneg (strain_nonneg ν z h) (strain_nonneg ν y g)) zero_le_two)]
    linarith
  rw [show energy ν β z h - energy ν β y g =
    (kinetic ν z h - kinetic ν y g) +
      (β + (strain ν z h + strain ν y g)/2)*(strain ν z h - strain ν y g) by
    unfold energy potential
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hv (mul_le_mul hc hx (abs_nonneg _) (by positivity))).trans_eq (by ring)

end Kirchhoff.Weights.Cluster
