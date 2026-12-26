module

public import Unified.StageMoments
public import Unified.BootstrapParameter

@[expose] public section

/-!
# Passive moments in an arbitrary reading

Two labels per generation suffice. The finite support, the reading
and the number of steps are quantified after the large-scale estimate.
The factor four allows for two labels and the maximum norm on pairs.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Damping.Arcs Damping.Waits Finset Filter

variable {ι : Type*} {B I : Finset ι} {l : ι → ℕ} {x v : ι → ℝ → ℝ}
    {U S H : ℕ → ℝ} {a R α t η C : ℝ} {n j : ℕ}

def PassiveSmall (B : Finset ι) (l : ι → ℕ) (α : ℝ) (S : ℕ → ℝ)
    (x v : ι → ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ k, (B.filter (fun i => l i = k)).card ≤ 2) ∧
  ∀ i ∈ B, amp (x i t) (v i t) ≤ cutoff α S (l i)

def PhaseMoment (B : Finset ι) (l : ι → ℕ) (a R : ℝ) (n : ℕ)
    (x v : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ B, freq R a (l i)^n * (x i t ^ 2 + v i t ^ 2)

theorem PassiveSmall.bound (hs : PassiveSmall B l α S x v t)
    (h : Schedule a R U S H) (n : ℕ) :
    PhaseMoment B l a R n x v t ≤ 4 * ∑ k ∈ B.image l, moment a R α S n 2 k := by
  have hm : ∀ i ∈ B, l i ∈ B.image l := fun _ hi => mem_image_of_mem _ hi
  calc
    _ ≤ ∑ i ∈ B, 2 * moment a R α S n 2 (l i) := by
      apply sum_le_sum
      intro i hi
      have hi' := hs.2 i hi
      have hx := sq_le_sq.mpr (((le_amp_fst _ _).trans hi').trans (le_abs_self _))
      have hv := sq_le_sq.mpr (((le_amp_snd _ _).trans hi').trans (le_abs_self _))
      rw [moment,Real.rpow_two,mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hx,hv])
        (pow_nonneg (freq_pos h.rpos h.apos _).le _)
    _ ≤ _ := by
      rw [← sum_fiberwise_of_maps_to' hm (fun k => 2 * moment a R α S n 2 k),Finset.mul_sum]
      apply sum_le_sum
      intro k _
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (h.moment_nonneg ..)
      have hk : ((B.filter (fun i => l i = k)).card:ℝ) ≤ 2 := by exact_mod_cast hs.1 k
      linarith only [hk]

variable {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

/-- Applies in particular to the fourth moment required by the stopped maps. -/
theorem moments (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (n : ℕ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ (B : Finset ι) (l : ι → ℕ) (x v : ι → ℝ → ℝ) (t : ℝ),
      PassiveSmall B l α (𝒮 R) x v t → PhaseMoment B l a R n x v t ≤ η := by
  filter_upwards [h.schedules, h.small_moment hα n (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) ≤ 4) hη] with R hR hb B l x v t hs
  exact (hs.bound hR _).trans (hb _)

/-- A first moment pays for sigma after dividing by the generation
frequency. No factor involving the number of passive labels remains. -/
theorem sigma (h : Schedule a R U S H) (hC : 0 ≤ C)
    (hη : 0 ≤ η) {ρ : ι → ℝ}
    (hρ : ∀ i ∈ B, |ρ i| ≤ C * freq R a (l i) / freq R a j)
    (hm : PhaseMoment B l a R 1 x v t ≤ η) :
    (∑ i ∈ B, |ρ i| * (x i t ^ 2 + v i t ^ 2)) ≤ C * η * err U R a j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (clock_le_err h.rpos h.growth h.one j) (mul_nonneg hC hη))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC)
    (inv_pos.mpr (freq_pos h.rpos h.apos j)).le)
  rw [PhaseMoment,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [pow_one,← mul_assoc,mul_right_comm (C * _),← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hρ _ hi) (by positivity)

theorem mass_le_zero_moment (B : Finset ι) (l : ι → ℕ) (a R : ℝ)
    (x v : ι → ℝ → ℝ) (t : ℝ) :
    mass B x t ≤ PhaseMoment B l a R 0 x v t ∧
    mass B v t ≤ PhaseMoment B l a R 0 x v t := by
  simp only [PhaseMoment,pow_zero,one_mul,mass,Finset.sum_add_distrib]
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _),
    le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)⟩

variable {β D T r : ℝ} {W ρ d : ι → ℝ}

/-- The initial smallness needed for the differential estimates follows
from the second moment on the passive set. -/
theorem bounded (hw : Window I β D T r W ρ d) (hsol : IsArc I β ρ d x v (Set.Icc 0 T))
    (he : energy I β x v 0 ≤ D) (hB : B ⊆ I)
    (hz : ∀ i ∈ I, i ∉ B → W i = 0) (hp : ∀ i ∈ B, W i ≤ freq R a (l i)^2)
    (hm : PhaseMoment B l a R 2 x v 0 ≤ η) (hη : boost D T * (ceiling D * η) ≤ 1) :
    Bounded I β D T r W ρ d x v := by
  apply hw.bounded hsol he
  refine le_trans ?_ hη
  apply mul_le_mul_of_nonneg_left _ (by unfold boost; positivity)
  apply mul_le_mul_of_nonneg_left _ (hw.pos.le.trans (ceiling_ge hw.pos.le))
  rw [← sum_subset hB (fun i hi hi' => by rw [hz _ hi hi',zero_mul])]
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hp i hi)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hm

end Kirchhoff.Unified.Stage.Bootstrap
