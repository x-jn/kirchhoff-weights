module

public import Damping.ArcsProfile
public import Damping.GrowthDamping
public import Unified.StageSchedule

@[expose] public section

/-!
# The physical frequency box gives the arc window

The bound on γ is used pointwise at both clocks of an active label.
A passive label in a different generation can have arbitrarily large
relative frequency. Its phase weight is the square of its own
generation frequency, independent of the clock of the step.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits Kirchhoff.Unified.Stage
open Finset Real

variable {ι : Type*}

def weight [DecidableEq ι] (a R : ℝ) (l : ι → ℕ) (A : Finset ι) (i : ι) :=
  if i ∈ A then (0:ℝ) else freq R a (l i)^2

def cost [DecidableEq ι] (a R : ℝ) (l : ι → ℕ) (A : Finset ι) (i : ι) :=
  if i ∈ A then (1:ℝ) else freq R a (l i)

def relative (a R : ℝ) (j : ℕ) (ω : ι → ℝ) (i : ι) := ω i / freq R a j

def decay (a R β : ℝ) (j : ℕ) (ω : ι → ℝ) (γ : ℝ → ℝ) (i : ι) :=
  Real.sqrt β * γ (ω i) / freq R a j

/-- B bounds Ω_i/λ_l as well as Ω_i/λ_j on the active set. L bounds
λ_l/Ω_i. The upper bound on γ only uses B. -/
structure Box (a R β B L C : ℝ) (U S H : ℕ → ℝ) (l : ι → ℕ) (ω : ι → ℝ)
    (γ : ℝ → ℝ) (I A : Finset ι) (j : ℕ) : Prop where
  schedule : Schedule a R U S H
  beta : 0 < β
  upper : β ≤ 1
  lower : 1 ≤ C*β
  box : 1 ≤ B
  dual : 1 ≤ L
  size : B^2 ≤ C
  scale : B ≤ R
  small : L * total a R U H ≤ 1
  pos : ∀ i ∈ I, 0 < ω i
  hi : ∀ i ∈ I, ω i ≤ B * freq R a (l i)
  lo : ∀ i ∈ I, freq R a (l i) ≤ L * ω i
  near : ∀ i ∈ A, ω i ≤ B * freq R a j
  sign : ∀ i ∈ I, 0 ≤ γ (ω i)
  drag : ∀ i ∈ I, ∀ m, ω i ≤ B * freq R a m → 1 + γ (ω i) ≤ U m

variable {a R β B L C T : ℝ} {U S H : ℕ → ℝ} {l : ι → ℕ} {ω : ι → ℝ}
variable {γ : ℝ → ℝ} {I A : Finset ι} {i : ι} {j : ℕ}

namespace Box

variable (h : Box a R β B L C U S H l ω γ I A j)
include h

theorem bound : B ≤ C := (le_self_pow₀ h.box (by decide : (2:ℕ) ≠ 0)).trans h.size

theorem one : 1 ≤ C := h.box.trans h.bound

theorem left (m : ℕ) : R ≤ freq R a m :=
  le_mul_of_one_le_right h.schedule.rpos.le (one_le_pow₀ h.schedule.growth.le)

theorem unit (m : ℕ) : 1 ≤ freq R a m := h.schedule.scale.trans (h.left m)

theorem budget : total a R U H ≤ 1 :=
  (le_mul_of_one_le_left h.schedule.total_nonneg h.dual).trans h.small

theorem U_le (m : ℕ) : U m ≤ freq R a m :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans ((h.schedule.lower _).trans
    ((h.schedule.upper _).trans (h.schedule.long_le h.budget _)))

theorem rel (hi : i ∈ I) : 0 < relative a R j ω i :=
  div_pos (h.pos i hi) (freq_pos h.schedule.rpos h.schedule.apos _)

theorem active (hi : i ∈ I) (ha : i ∈ A) : |relative a R j ω i| ≤ B := by
  rw [abs_of_pos (h.rel hi)]
  exact (div_le_iff₀ (freq_pos h.schedule.rpos h.schedule.apos _)).mpr (h.near i ha)

theorem any (hi : i ∈ I) : |relative a R j ω i| ≤ freq R a (l i) := by
  have hf := freq_pos h.schedule.rpos h.schedule.apos
  rw [abs_of_pos (h.rel hi), relative, div_le_iff₀ (hf j), mul_comm (freq R a (l i))]
  exact (h.hi i hi).trans (mul_le_mul_of_nonneg_right (h.scale.trans (h.left j)) (hf _).le)

theorem shear (hi : i ∈ I) : decay a R β j ω γ i ≤ |relative a R j ω i| := by
  have hw := h.schedule
  have hs := damping_ratio_le hw.rpos hw.growth h.upper (h.pos i hi)
    (h.lo i hi) (h.sign i hi) (h.drag i hi _ (h.hi i hi)) j
  have hb := hs.trans ((mul_le_mul_of_nonneg_left (hw.err_le _) (zero_le_one.trans h.dual)).trans
    h.small)
  rw [abs_of_pos (h.rel hi)]
  exact (div_le_one (h.rel hi)).mp hb

variable [DecidableEq ι]

theorem cost_one (i : ι) : 1 ≤ cost a R l A i := by
  unfold cost
  split
  · exact le_rfl
  · exact h.unit _

theorem cost_sq (i : ι) : cost a R l A i ^ 2 ≤ C + weight a R l A i := by
  have hC := zero_le_one.trans h.one
  by_cases hi : i ∈ A
  · simpa only [cost, weight, ite_eq_left hi, one_pow, add_zero] using h.one
  · simp only [cost, weight, ite_eq_right hi]
    exact le_add_of_nonneg_left hC

theorem rel_cost (hi : i ∈ I) : |relative a R j ω i| ≤ C * cost a R l A i := by
  by_cases ha : i ∈ A
  · rw [cost, ite_eq_left ha, mul_one]
    exact (h.active hi ha).trans h.bound
  · rw [cost, ite_eq_right ha]
    exact (h.any hi).trans (le_mul_of_one_le_left (zero_le_one.trans (h.unit _)) h.one)

theorem drag_cost (hi : i ∈ I) : decay a R β j ω γ i ≤ err U R a j * cost a R l A i := by
  have hf := freq_pos h.schedule.rpos h.schedule.apos
  unfold decay err
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (hf j).le
  by_cases ha : i ∈ A
  · rw [cost, ite_eq_left ha, mul_one]
    exact scaled_damping_le h.upper (h.sign i hi) (h.drag i hi _ (h.near i ha))
  · rw [cost, ite_eq_right ha]
    exact (scaled_damping_le h.upper (h.sign i hi) (h.drag i hi _ (h.hi i hi))).trans
      ((h.U_le _).trans (le_mul_of_one_le_left (hf _).le (h.schedule.one _)))

theorem passive (hi : i ∈ I) (ha : i ∉ A) :
    |relative a R j ω i| ≤ C * err U R a j * weight a R l A i := by
  have hf := freq_pos h.schedule.rpos h.schedule.apos
  rw [abs_of_pos (h.rel hi), relative, err, weight, ite_eq_right ha, ← mul_div_assoc,
    div_mul_eq_mul_div]
  have hb : B ≤ C*U j := h.bound.trans
    (le_mul_of_one_le_right (zero_le_one.trans h.one) (h.schedule.one _))
  exact div_le_div_of_nonneg_right ((h.hi i hi).trans
    (mul_le_mul hb (le_self_pow₀ (h.unit _) (by decide : (2:ℕ) ≠ 0))
      (hf _).le ((zero_le_one.trans h.box).trans hb))) (hf j).le

theorem window (ht : 0 ≤ T) :
    Window I β C T (err U R a j) (weight a R l A) (relative a R j ω) (decay a R β j ω γ) := by
  have hf := freq_pos h.schedule.rpos h.schedule.apos
  have hc := zero_le_one.trans h.one
  have he := (h.schedule.errpos j).le
  refine ⟨h.one, ht, he, h.beta, h.upper.trans h.one, h.lower, ?_, ?_, ?_, ?_, fun _ => h.shear, ?_⟩
  · intro i _
    unfold weight
    split <;> positivity
  · intro i hi
    by_cases ha : i ∈ A
    · rw [weight, ite_eq_left ha, add_zero]
      exact (h.active hi ha).trans h.bound
    · rw [weight, ite_eq_right ha]
      exact (h.any hi).trans ((le_self_pow₀ (h.unit _) (by decide : (2:ℕ) ≠ 0)).trans
        (le_add_of_nonneg_left hc))
  · intro i hi
    rw [← sq_abs]
    by_cases ha : i ∈ A
    · rw [weight, ite_eq_left ha, add_zero]
      exact (pow_le_pow_left₀ (abs_nonneg _) (h.active hi ha) _).trans h.size
    · rw [weight, ite_eq_right ha]
      exact (pow_le_pow_left₀ (abs_nonneg _) (h.any hi) _).trans (le_add_of_nonneg_left hc)
  · exact fun _ hi => div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h.sign _ hi)) (hf _).le
  · intro i hi
    exact (h.drag_cost hi).trans (mul_le_mul_of_nonneg_left
      ((le_self_pow₀ (h.cost_one i) (by decide : (2:ℕ) ≠ 0)).trans (h.cost_sq i)) he)

end Box
end Damping.Transfer.Modal
