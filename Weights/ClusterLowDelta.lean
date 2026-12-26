module

public import Weights.ClusterEnergyDelta

@[expose] public section

/-!
# The missing velocity in the joint distance

Use the two actual energies, so the estimate allows a different
energy on the second arc. The standard signed branch condition
supplies the denominator directly.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open scoped Classical

theorem signed_velocity_bound {δ θ v w m n b c E F : ℝ}
    (hθ : θ^2 = 1)
    (hv : δ ≤ θ * (v+m)) (hw : 0 ≤ θ * (w+n))
    (he : b + v^2 + 2*m*v = E) (hf : c + w^2 + 2*n*w = F) :
    |v-w| * δ ≤ |E-F| + |b-c| + (|v|+|w|)*|m-n| := by
  have ht : |θ| = 1 := by rw [← Real.sqrt_sq_eq_abs,hθ,Real.sqrt_one]
  have hd : δ ≤ |v+w+m+n| := by
    have hh : δ ≤ θ * (v+w+m+n) := by linarith
    exact hh.trans ((le_abs_self _).trans (by rw [abs_mul,ht,one_mul]))
  have e : (v-w)*(v+w+m+n) = E-F-(b-c)-(v+w)*(m-n) := by linarith
  refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
  rw [← abs_mul,e]
  refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)

variable {ι : Type*}

theorem zero_velocity_le (low : ι) (z : ι → Pair) (j : ι) :
    ‖replaceV low z 0 j‖ ≤ ‖z j‖ := by
  by_cases hj : j = low
  · subst j
    simp only [replaceV,ite_true,norm_zero,Prod.norm_def]
    exact max_le_max le_rfl (norm_nonneg _)
  simp [replaceV,hj]

theorem low_gap (low : ι) {z y : ι → Pair} (hx : (z low).1 = (y low).1) :
    ‖z low - y low‖ = |(z low).2 - (y low).2| := by
  simp [Prod.norm_def,hx,Real.norm_eq_abs]

variable [Fintype ι] {κ L : ι → ℝ} {M : ℝ} {z y : ι → Pair}

theorem trimmed_moment (low : ι) (hκ : ∀ j, 0 ≤ κ j)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M) :
    (∑ j, L j ^ 2 * initialSize (replaceV low z 0) (replaceV low y 0) κ j ^ 2) ≤ M := by
  refine le_trans (sum_le_sum ?_) hm
  intro j _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_nonneg _ _ hκ _)
    (add_le_add (add_le_add (zero_velocity_le low z j) (zero_velocity_le low y j)) le_rfl) 2)
    (sq_nonneg _)

variable {Ω : ι → Type*} [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  {h g : Curves Ω}

theorem pathGap_trimmed (low : ι) (hx : (z low).1 = (y low).1)
    (hκ : ∀ j, 0 ≤ κ j) (hL : ∀ j, 1 ≤ L j)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M) (h g : Curves Ω) :
    pathGap L κ z y h g ≤ pathGap L κ (replaceV low z 0) (replaceV low y 0) h g +
      (M+1)*|(z low).2 - (y low).2| := by
  unfold pathGap
  rw [add_right_comm _ (∑ j, ‖h j-g j‖) _]
  refine add_le_add ?_ le_rfl
  rw [← sum_erase_add _ _ (mem_univ low),← sum_erase_add univ
    (fun j => L j * (‖replaceV low z 0 j‖ + ‖replaceV low y 0 j‖ + κ j) *
      ‖replaceV low z 0 j - replaceV low y 0 j‖) (mem_univ low)]
  have hl := zero_le_one.trans (hL low)
  have hk := hκ low
  refine add_le_add (le_trans ?_ (le_add_of_nonneg_right (by positivity))) ?_
  · refine le_of_eq (sum_congr rfl ?_)
    intro j hj
    simp [replaceV,(mem_erase.mp hj).1]
  rw [low_gap low hx]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (single_moment hm low)) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hl
  unfold initialSize
  linarith


def baseDistance (L κ : ι → ℝ) (low : ι) (z y : ι → Pair) (h g : Curves Ω) :=
  pathGap L κ (replaceV low z 0) (replaceV low y 0) h g

theorem baseDistance_norm (low : ι) (z y : ι → Pair) (h g : Curves Ω)
    (hκ : ∀ j, 0 ≤ κ j) (hL : ∀ j, 1 ≤ L j) (j : ι) :
    ‖h j-g j‖ ≤ baseDistance L κ low z y h g := by
  unfold baseDistance pathGap
  refine le_trans (single_le_sum (f := fun i => ‖h i-g i‖)
    (fun _ _ => norm_nonneg _) (mem_univ j)) (le_add_of_nonneg_left ?_)
  refine sum_nonneg ?_
  intro i _
  have hi := zero_le_one.trans (hL i)
  have hk := hκ i
  positivity

def velocityCost (β M δ : ℝ) := (1 + (1+|β|+M)*(M+2) + (M+1))/δ

variable [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)] {θ δ : ℝ}

theorem low_velocity_delta (low : ι) (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hz : δ ≤ θ * ((z low).2 + meanV ν low h))
    (hy : 0 ≤ θ * ((y low).2 + meanV ν low g))
    (hh : ∀ j, ‖h j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j)
    (hL : ∀ j, 1 ≤ L j) (hM : 0 ≤ M)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M) (β : ℝ) :
    |(z low).2 - (y low).2| ≤ velocityCost β M δ *
      (|energy ν β z h - energy ν β y g| + baseDistance L κ low z y h g) := by
  have hκ := fun j => (norm_nonneg _).trans (hh j)
  have h₀ := (norm_nonneg _).trans (baseDistance_norm low z y h g hκ hL low)
  have hf : |(z low).2| + |(y low).2| ≤ M+1 := by
    refine le_trans ?_ (single_moment hm low)
    refine le_trans ?_ (le_mul_of_one_le_left (size_nonneg z y hκ low) (hL low))
    exact (add_le_add (Damping.Arcs.le_amp_snd _ _) (Damping.Arcs.le_amp_snd _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg zero_le_two (hκ low)))
  have he (w : ι → Pair) (u : Curves Ω) :
      energy ν β (replaceV low w 0) u + (w low).2^2 + 2*meanV ν low u*(w low).2 =
      energy ν β w u := by rw [← energy_replaceV,replaceV_self]
  have h₁ := signed_velocity_bound hθ hz hy (he z h) (he y g)
  have h₂ := energy_change_bound ν β (replaceV low z 0) (replaceV low y 0) hh hg hL hM
    (trimmed_moment low hκ hm)
  have h₃ := (meanV_sub_bound ν low h g).trans (baseDistance_norm low z y h g hκ hL low)
  have h₄ := h₁.trans (add_le_add (add_le_add le_rfl h₂)
    (mul_le_mul hf h₃ (abs_nonneg _) (by positivity)))
  rw [velocityCost,div_mul_eq_mul_div,le_div_iff₀ hδ]
  unfold baseDistance at *
  have hC : 0 ≤ (1+|β|+M)*(M+2) := by positivity
  linarith only [h₄,h₀,mul_nonneg hC (abs_nonneg (energy ν β z h - energy ν β y g)),
    mul_nonneg (show 0 ≤ M+1 by positivity) (abs_nonneg (energy ν β z h - energy ν β y g))]

theorem pathGap_baseDelta (low : ι) (hx : (z low).1 = (y low).1)
    (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hz : δ ≤ θ * ((z low).2 + meanV ν low h))
    (hy : 0 ≤ θ * ((y low).2 + meanV ν low g))
    (hh : ∀ j, ‖h j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j)
    (hL : ∀ j, 1 ≤ L j) (hM : 0 ≤ M)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M) (β : ℝ) :
    pathGap L κ z y h g ≤ (1+(M+1)*velocityCost β M δ) *
      (|energy ν β z h - energy ν β y g| + baseDistance L κ low z y h g) := by
  have hκ := fun j => (norm_nonneg _).trans (hh j)
  have hh' := low_velocity_delta ν low hθ hδ hz hy hh hg hL hM hm β
  refine (pathGap_trimmed low hx hκ hL hm h g).trans ?_
  rw [add_mul 1, one_mul, mul_assoc (M+1)]
  exact add_le_add (le_add_of_nonneg_left (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hh' (by positivity))

end Kirchhoff.Weights.Cluster
