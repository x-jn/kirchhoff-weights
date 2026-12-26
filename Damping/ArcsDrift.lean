module

public import Damping.ArcsProfile

@[expose] public section

/-!
# The parameter on the same edge

The passive bound is retained at its actual scale. This also records
the improved estimate when the passive mass is small and the stronger
rate on arcs carrying no damping.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*} {I B : Finset ι} {β H T r t s a : ℝ}
  {W ρ d : ι → ℝ} {x v : ι → ℝ → ℝ}

theorem mass_subset_le (hB : B ⊆ I) (z : ι → ℝ → ℝ) (t : ℝ) :
    mass B z t ≤ mass I z t :=
  Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => sq_nonneg _

theorem rate_subset_le (hB : B ⊆ I) (hd : ∀ i ∈ I, 0 ≤ d i)
    (v : ι → ℝ → ℝ) (t : ℝ) : rate B d v t ≤ rate I d v t :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hB fun i hi _ =>
    mul_nonneg (hd i hi) (sq_nonneg _)) (by norm_num)

theorem abs_flux_subset_le (hB : B ⊆ I) (hW : ∀ i ∈ I, 0 ≤ W i) (ha : 0 ≤ a)
    (hρ : ∀ i ∈ B, |ρ i| ≤ a * W i) (x v : ι → ℝ → ℝ) (t : ℝ) :
    |flux B ρ x v t| ≤ a * ∑ i ∈ I, W i * (x i t ^ 2 + v i t ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hB ?_)
  · refine Finset.sum_le_sum ?_
    intro i hi
    rw [show 2 * x i t * (ρ i * v i t) = ρ i * (2 * x i t * v i t) by ring,
      abs_mul, ← mul_assoc a]
    exact mul_le_mul (hρ i hi) (abs_two_mul_le _ _) (abs_nonneg _)
      (mul_nonneg ha (hW i (hB hi)))
  · intro i hi _
    exact mul_nonneg ha (mul_nonneg (hW i hi) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem Bounded.passive_flux (h : Bounded I β H T r W ρ d x v)
    (hB : B ⊆ I) (ha : 0 ≤ a) (hρ : ∀ i ∈ B, |ρ i| ≤ a * W i)
    (ht : t ∈ Icc 0 T) :
    |flux B ρ x v t| ≤ a * (H * (boost H T * weighted I β W x v 0)) :=
  (abs_flux_subset_le hB h.weight ha hρ x v t).trans
    (mul_le_mul_of_nonneg_left
      ((weighted_mass_le h.one h.lower h.weight x v t).trans (mul_le_mul_of_nonneg_left
        (h.weighted_le ht) h.toWindow.pos.le)) ha)

theorem Bounded.slow_flux (h : Bounded I β H T r W ρ d x v)
    (hB : B ⊆ I) (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i)
    (ht : t ∈ Icc 0 T) : |flux B ρ x v t| ≤ H ^ 2 * r := by
  have ha := mul_nonneg h.toWindow.pos.le h.scale
  exact (abs_flux_subset_le hB h.weight ha hρ x v t).trans
    ((mul_le_mul_of_nonneg_left (h.weighted_mass ht) ha).trans_eq (by ring))

def driftFactor (H : ℝ) := ceiling H * (H ^ 2 + 4)

/-- X' is small on the same edge. This estimates the perturbation
of the frozen stiffness in the active equation. -/
theorem Bounded.X_change (h : Bounded I β H T r W ρ d x v)
    (hB : B ⊆ I) (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |mass B x t - mass B x s| ≤ H ^ 2 * r * |t - s| := by
  refine increment (convex_Icc _ _) ?_ ht hs
  intro u hu
  exact ⟨_, h.sol.massX_hasDerivWithinAt hB hu, h.slow_flux hB hρ hu⟩

theorem Bounded.V_change (h : Bounded I β H T r W ρ d x v)
    (hB : B ⊆ I) (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |mass B v t - mass B v s| ≤ driftFactor H * r * |t - s| := by
  refine increment (convex_Icc _ _) ?_ ht hs
  intro u hu
  refine ⟨_, h.sol.massV_hasDerivWithinAt hB hu, ?_⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg (rate_nonneg (fun i hi => h.damp i (hB hi)) _ _)]
  exact (add_le_add
    (mul_le_mul (h.control.abs hu) (h.slow_flux hB hρ hu) (abs_nonneg _) h.control.pos.le)
    ((rate_subset_le hB h.damp v u).trans (h.rate_le hu))).trans_eq (by unfold driftFactor; ring)

/-- The second active parameter includes the change of potential
of the passive labels. Its derivative only uses the passive flux
and the loss of the active labels. -/
theorem Bounded.active_change (h : Bounded I β H T r W ρ d x v)
    (hB : B ⊆ I) (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |activeEnergy I B β x v t - activeEnergy I B β x v s| ≤
      driftFactor H * r * |t - s| := by
  refine increment (convex_Icc _ _) ?_ ht hs
  intro u hu
  refine ⟨_, h.sol.activeEnergy_hasDerivWithinAt hB hu, ?_⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (mass_subset_le hB x u)),
    abs_of_nonneg (sub_nonneg.mpr (rate_subset_le hB h.damp v u))]
  have hm : mass I x u - mass B x u ≤ ceiling H :=
    (sub_le_self _ (mass_nonneg _ _ _)).trans
      ((le_add_of_nonneg_left h.beta.le).trans (h.control.upper u hu))
  have hdB : ∀ i ∈ B, 0 ≤ d i := fun i hi => h.damp i (hB hi)
  exact (add_le_add (mul_le_mul hm (h.slow_flux hB hρ hu) (abs_nonneg _) h.control.pos.le)
    ((sub_le_self _ (rate_nonneg hdB _ _)).trans (h.rate_le hu))).trans_eq
      (by unfold driftFactor; ring)

def parameter (I B : Finset ι) (β : ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (stiffness B β x t, activeEnergy I B β x v t)

theorem Bounded.parameter_drift (h : Bounded I β H T r W ρ d x v)
    (hB : B ⊆ I) (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i)
    (ht : t ∈ Icc 0 T) :
    ‖parameter I B β x v t - parameter I B β x v 0‖ ≤
      (H ^ 2 + driftFactor H) * T * r := by
  have h₀ := left_mem_Icc.mpr h.time
  have h₁ := h.X_change hB hρ ht h₀
  have h₂ := h.active_change hB hρ ht h₀
  rw [sub_zero, abs_of_nonneg ht.1] at h₁ h₂
  have h₃ : 0 ≤ driftFactor H := by
    have := h.control.pos
    unfold driftFactor
    positivity
  have hr := h.scale
  have h₄ : H ^ 2 * r * t + driftFactor H * r * t ≤ (H ^ 2 + driftFactor H) * T * r := by
    rw [← add_mul, ← add_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hr
  apply amp_le
  · change |(β + mass B x t) - (β + mass B x 0)| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact h₁.trans ((le_add_of_nonneg_right ((abs_nonneg _).trans h₂)).trans h₄)
  · exact h₂.trans ((le_add_of_nonneg_left ((abs_nonneg _).trans h₁)).trans h₄)

end Damping.Arcs
