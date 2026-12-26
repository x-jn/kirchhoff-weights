module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy on finite damped arcs

Time in this file is the edge variable τ. The rate d is the scaled damping
parameter, independent of the scaled frequency ρ. The finite set of modes
is arbitrary. The differential equations hold with derivatives relative to
the closed time interval, so no continuation beyond an endpoint is assumed.
-/

noncomputable section

namespace Damping.Arcs

open Set MeasureTheory

variable {ι : Type*}

/-- Squared mass of one component on a finite collection of modes. -/
def mass (I : Finset ι) (z : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, z i t ^ 2

def potential (β r : ℝ) : ℝ := β * r + r ^ 2 / 2

def stiffness (I : Finset ι) (β : ℝ) (x : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  β + mass I x t

def energy (I : Finset ι) (β : ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  mass I v t + potential β (mass I x t)

/-- The dissipation rate in the τ coordinate, including the factor four. -/
def rate (I : Finset ι) (d : ι → ℝ) (v : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * ∑ i ∈ I, d i * v i t ^ 2

def loss (I : Finset ι) (d : ι → ℝ) (v : ι → ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, rate I d v t

/-- Equation (damped) on an arbitrary set of times. -/
def IsArc (I : Finset ι) (β : ℝ) (ρ d : ι → ℝ) (x v : ι → ℝ → ℝ)
    (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∀ i ∈ I,
    HasDerivWithinAt (x i) (ρ i * v i t) J t ∧
    HasDerivWithinAt (v i) (-ρ i * stiffness I β x t * x i t - 2 * d i * v i t) J t

variable {I : Finset ι} {β : ℝ} {ρ d : ι → ℝ} {x v : ι → ℝ → ℝ} {J : Set ℝ}
  {a b t : ℝ}

theorem IsArc.mono (h : IsArc I β ρ d x v J) {K : Set ℝ} (hK : K ⊆ J) :
    IsArc I β ρ d x v K := by
  intro u hu i hi
  exact ⟨(h u (hK hu) i hi).1.mono hK, (h u (hK hu) i hi).2.mono hK⟩

theorem mass_nonneg (I : Finset ι) (z : ι → ℝ → ℝ) (t : ℝ) : 0 ≤ mass I z t :=
  Finset.sum_nonneg fun i _ => sq_nonneg (z i t)

theorem potential_add (β X r : ℝ) :
    potential β (X + r) = potential β X + potential (β + X) r := by
  unfold potential
  ring

theorem rate_nonneg (hd : ∀ i ∈ I, 0 ≤ d i) (v : ι → ℝ → ℝ) (t : ℝ) :
    0 ≤ rate I d v t :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hd i hi) (sq_nonneg (v i t)))

theorem IsArc.rate_continuousOn (h : IsArc I β ρ d x v J) :
    ContinuousOn (rate I d v) J := by
  unfold rate
  refine continuousOn_const.mul (continuousOn_finsetSum _ ?_)
  intro i hi
  have hc : ContinuousOn (v i) J :=
    fun u hu => (h u hu i hi).2.continuousWithinAt
  exact continuousOn_const.mul (hc.pow 2)

/-- The loss integral always uses an integrable density. -/
theorem IsArc.rate_integrable (h : IsArc I β ρ d x v (Icc a b)) (hab : a ≤ b) :
    IntervalIntegrable (rate I d v) volume a b :=
  h.rate_continuousOn.intervalIntegrable_of_Icc hab

theorem mass_hasDerivWithinAt {z : ι → ℝ → ℝ} {w : ι → ℝ}
    (h : ∀ i ∈ I, HasDerivWithinAt (z i) (w i) J t) :
    HasDerivWithinAt (mass I z) (∑ i ∈ I, 2 * z i t * w i) J t := by
  unfold mass
  refine HasDerivWithinAt.fun_sum (A := fun i u => z i u ^ 2) ?_
  intro i hi
  simpa using (h i hi).fun_pow 2

theorem potential_hasDerivWithinAt {f : ℝ → ℝ} {w : ℝ} (β : ℝ)
    (h : HasDerivWithinAt f w J t) :
    HasDerivWithinAt (fun u => potential β (f u)) ((β + f t) * w) J t := by
  have hq := (h.const_mul β).add ((h.fun_pow 2).div_const 2)
  have eq : (β + f t) * w = β * w + ((2 : ℕ) * f t ^ (2 - 1 : ℕ) * w) / 2 := by
    norm_num
    ring
  rw [eq]
  exact hq

theorem IsArc.energy_hasDerivWithinAt (h : IsArc I β ρ d x v J) (ht : t ∈ J) :
    HasDerivWithinAt (energy I β x v) (-rate I d v t) J t := by
  have hx := mass_hasDerivWithinAt (I := I) (z := x) (w := fun i => ρ i * v i t)
    (fun i hi => (h t ht i hi).1)
  have hv := mass_hasDerivWithinAt (I := I) (z := v)
    (w := fun i => -ρ i * stiffness I β x t * x i t - 2 * d i * v i t)
    (fun i hi => (h t ht i hi).2)
  have eq :
      -rate I d v t = (∑ i ∈ I, 2 * v i t *
        (-ρ i * stiffness I β x t * x i t - 2 * d i * v i t)) +
        (β + mass I x t) * ∑ i ∈ I, 2 * x i t * (ρ i * v i t) := by
    unfold rate stiffness
    rw [← neg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [eq]
  exact hv.add (potential_hasDerivWithinAt β hx)

/-- Exact endpoint identity for a finite arc. -/
theorem IsArc.energy_balance (h : IsArc I β ρ d x v (Icc a b)) (hab : a ≤ b) :
    energy I β x v b + loss I d v a b = energy I β x v a := by
  have hc : ContinuousOn (energy I β x v) (Icc a b) :=
    fun _ hu => (h.energy_hasDerivWithinAt hu).continuousWithinAt
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := energy I β x v) (f' := fun u => -rate I d v u) hab hc
    (fun u hu => (h.energy_hasDerivWithinAt (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2))
    (h.rate_integrable hab).neg
  rw [intervalIntegral.integral_neg] at hft
  unfold loss
  linarith

theorem IsArc.loss_nonneg (h : IsArc I β ρ d x v (Icc a b)) (hab : a ≤ b)
    (hd : ∀ i ∈ I, 0 ≤ d i) : 0 ≤ loss I d v a b := by
  have _hi := h.rate_integrable hab
  exact intervalIntegral.integral_nonneg hab fun u _ => rate_nonneg hd v u

/-- The energy bound is independent of support size and frequency range. -/
theorem IsArc.energy_antitoneOn (h : IsArc I β ρ d x v J) (hJ : OrdConnected J)
    (hd : ∀ i ∈ I, 0 ≤ d i) : AntitoneOn (energy I β x v) J := by
  intro u hu w hw huw
  have h' := h.mono (hJ.out hu hw)
  exact (le_add_of_nonneg_right (h'.loss_nonneg huw hd)).trans_eq (h'.energy_balance huw)

theorem IsArc.loss_le (h : IsArc I β ρ d x v (Icc a b)) (hab : a ≤ b)
    {M : ℝ} (hM : ∀ t ∈ Icc a b, rate I d v t ≤ M) :
    loss I d v a b ≤ (b - a) * M := by
  have hi := intervalIntegral.integral_mono_on hab (h.rate_integrable hab)
    (g := fun _ => M) intervalIntegrable_const hM
  simpa only [loss, intervalIntegral.integral_const, smul_eq_mul] using hi

end Damping.Arcs
