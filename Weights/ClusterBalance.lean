module

public import Weights.ClusterField
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Energy balance on a finite family of continuous spectral packets

The coefficient is formed from the integrated positions rather than
from central point evaluations. Dissipation is imposed only almost
everywhere for the spectral measures.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Set Finset

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]

/-- The second coordinate of p includes the factor two. -/
def dissipation (p z : Curves Ω) : ℝ :=
  2 * ∑ j, average (ν j) (second (p j) * (second (z j) * second (z j)))

def dissipative (p : Curves Ω) : Prop :=
  ∀ j, ∀ᵐ ω ∂ν j, 0 ≤ (p j ω).2

def OnArc (β : ℝ) (p : Curves Ω) (Z : ℝ → Curves Ω) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt Z (field ν β p (Z t)) J t

def loss (p : Curves Ω) (Z : ℝ → Curves Ω) (a b : ℝ) : ℝ :=
  ∫ t in a..b, dissipation ν p (Z t)

theorem energy_nonneg {β : ℝ} (hβ : 0 ≤ β) (z : Curves Ω) :
    0 ≤ energy ν β 0 z := by
  rw [energy_zero]
  have h1 := kinetic_nonneg ν 0 z
  have h2 := strain_nonneg ν 0 z
  positivity

theorem coefficient_of_energy {β E : ℝ} (hβ : 0 ≤ β) {z : Curves Ω}
    (he : energy ν β 0 z ≤ E) :
    |coefficient ν β z| ≤ β + (1 + 2*E) := by
  have hx := strain_nonneg ν 0 z
  have hv := kinetic_nonneg ν 0 z
  rw [energy_zero] at he
  rw [coefficient, abs_of_nonneg (add_nonneg hβ hx)]
  linarith [sq_nonneg (strain ν 0 z - 1/2), mul_nonneg hβ hx]

theorem dissipation_nonneg {p : Curves Ω} (hp : dissipative ν p) (z : Curves Ω) :
    0 ≤ dissipation ν p z := by
  refine mul_nonneg zero_le_two (sum_nonneg ?_)
  intro j _
  rw [average_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hp j] with ω hω
  exact mul_nonneg hω (mul_self_nonneg (z j ω).2)

variable {ν} {β a b t : ℝ} {p : Curves Ω} {Z : ℝ → Curves Ω} {J : Set ℝ}

theorem OnArc.mono (h : OnArc ν β p Z J) {I : Set ℝ} (hI : I ⊆ J) :
    OnArc ν β p Z I := fun _ ht => (h _ (hI ht)).mono hI

theorem OnArc.continuousOn (h : OnArc ν β p Z J) : ContinuousOn Z J :=
  fun t ht => (h t ht).continuousWithinAt

theorem OnArc.at_label (h : OnArc ν β p Z J) (ht : t ∈ J) (j : ι) :
    HasDerivWithinAt (fun u => Z u j) (field ν β p (Z t) j) J t :=
  hasDerivWithinAt_pi.mp (h t ht) j

theorem OnArc.pointwise (h : OnArc ν β p Z J) (ht : t ∈ J) (j : ι) (ω : Ω j) :
    HasDerivWithinAt (fun u => Z u j ω)
      ((p j ω).1 * (Z t j ω).2, -(p j ω).1 * coefficient ν β (Z t) *
      (Z t j ω).1 - (p j ω).2 * (Z t j ω).2) J t := by
  rw [← frozen_apply]
  exact (ContinuousMap.evalCLM ℝ ω).hasFDerivAt.comp_hasDerivWithinAt t (h.at_label ht j)

theorem OnArc.continuous_dissipation (h : OnArc ν β p Z J) :
    ContinuousOn (fun t => dissipation ν p (Z t)) J := by
  refine continuousOn_const.mul (continuousOn_finsetSum _ ?_)
  intro j _
  have hc : ContinuousOn (fun u => Z u j) J := fun u hu =>
    (h.at_label hu j).continuousWithinAt
  have hv := (second (Ω := Ω j)).continuous.comp_continuousOn hc
  exact (average (ν j)).continuous.comp_continuousOn
    (continuousOn_const.mul (hv.mul hv))

theorem OnArc.integrable_dissipation (h : OnArc ν β p Z (Icc a b)) (hab : a ≤ b) :
    IntervalIntegrable (fun t => dissipation ν p (Z t)) volume a b :=
  h.continuous_dissipation.intervalIntegrable_of_Icc hab

def slope (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (j : ι) (f g : C(Ω j,ℝ)) := average (ν j) (g*f + f*g)

omit [Fintype ι] in
theorem slope_deriv {j : ι} {f : ℝ → C(Ω j,ℝ)} {g : C(Ω j,ℝ)}
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (hf : HasDerivWithinAt f g J t) :
    HasDerivWithinAt (fun u => average (ν j) (f u * f u)) (slope ν j (f t) g) J t :=
  (average (ν j)).hasFDerivAt.comp_hasDerivWithinAt t (hf.mul hf)


theorem slope_cancel (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) (p z : Curves Ω) (j : ι) :
    slope ν j (second (z j)) (second (field ν β p z j)) +
      coefficient ν β z * slope ν j (first (z j)) (first (field ν β p z j)) =
    -2 * average (ν j) (second (p j) * (second (z j) * second (z j))) := by
  unfold slope
  rw [← smul_eq_mul (coefficient ν β z), ← smul_eq_mul (-2 : ℝ), ← map_smul, ← map_smul, ← map_add]
  apply congrArg (average (ν j))
  apply ContinuousMap.ext
  intro ω
  change (field ν β p z j ω).2 * (z j ω).2 + (z j ω).2 * (field ν β p z j ω).2 +
    coefficient ν β z * ((field ν β p z j ω).1 * (z j ω).1 +
      (z j ω).1 * (field ν β p z j ω).1) =
    -2 * ((p j ω).2 * ((z j ω).2 * (z j ω).2))
  rw [field, frozen_apply]
  ring

private theorem potential_deriv {f : ℝ → ℝ} {w : ℝ} (β : ℝ)
    (hf : HasDerivWithinAt f w J t) :
    HasDerivWithinAt (fun u => potential β (f u)) ((β + f t) * w) J t := by
  have hd := (hf.const_mul β).add ((hf.fun_pow 2).const_mul (1/2))
  rw [show (β + f t) * w = β * w + (1/2) * ((2 : ℕ) * f t ^ (2 - 1 : ℕ) * w) by
    norm_num
    ring]
  exact hd

theorem OnArc.energy_hasDerivWithinAt (h : OnArc ν β p Z J) (ht : t ∈ J) :
    HasDerivWithinAt (fun u => energy ν β 0 (Z u)) (-dissipation ν p (Z t)) J t := by
  have hx : HasDerivWithinAt (fun u => strain ν 0 (Z u))
      (∑ j, slope ν j (first (Z t j)) (first (field ν β p (Z t) j))) J t := by
    simp_rw [strain_zero]
    refine HasDerivWithinAt.fun_sum
      (A := fun j u => average (ν j) (first (Z u j) * first (Z u j))) ?_
    intro j _
    exact slope_deriv ν ((first (Ω := Ω j)).hasFDerivAt.comp_hasDerivWithinAt t
      (h.at_label ht j))
  have hv : HasDerivWithinAt (fun u => kinetic ν 0 (Z u))
      (∑ j, slope ν j (second (Z t j)) (second (field ν β p (Z t) j))) J t := by
    simp_rw [kinetic_zero]
    refine HasDerivWithinAt.fun_sum
      (A := fun j u => average (ν j) (second (Z u j) * second (Z u j))) ?_
    intro j _
    exact slope_deriv ν ((second (Ω := Ω j)).hasFDerivAt.comp_hasDerivWithinAt t
      (h.at_label ht j))
  have e : -dissipation ν p (Z t) =
      (∑ j, slope ν j (second (Z t j)) (second (field ν β p (Z t) j))) +
      coefficient ν β (Z t) * ∑ j, slope ν j (first (Z t j)) (first (field ν β p (Z t) j)) := by
    rw [dissipation, ← neg_mul, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (slope_cancel ν β p (Z t) j).symm
  rw [e]
  exact hv.add (potential_deriv β hx)

/-- Every finite family of packets has the same exact energy identity as
a finite set of modes, including when the measures have no atoms. -/
theorem OnArc.energy_balance (h : OnArc ν β p Z (Icc a b)) (hab : a ≤ b) :
    energy ν β 0 (Z b) + loss ν p Z a b = energy ν β 0 (Z a) := by
  have hc : ContinuousOn (fun u => energy ν β 0 (Z u)) (Icc a b) :=
    fun _ hu => (h.energy_hasDerivWithinAt hu).continuousWithinAt
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun u => energy ν β 0 (Z u)) (f' := fun u => -dissipation ν p (Z u)) hab hc
    (fun u hu => (h.energy_hasDerivWithinAt (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2))
    (h.integrable_dissipation hab).neg
  rw [intervalIntegral.integral_neg] at hft
  unfold loss
  linarith

theorem OnArc.loss_nonneg (h : OnArc ν β p Z (Icc a b)) (hab : a ≤ b)
    (hp : dissipative ν p) : 0 ≤ loss ν p Z a b := by
  have _hi := h.integrable_dissipation hab
  exact intervalIntegral.integral_nonneg hab fun _ _ => dissipation_nonneg ν hp _

theorem OnArc.energy_antitoneOn (h : OnArc ν β p Z J) (hJ : OrdConnected J)
    (hp : dissipative ν p) : AntitoneOn (fun u => energy ν β 0 (Z u)) J := by
  intro u hu v hv huv
  have h' := h.mono (hJ.out hu hv)
  exact (le_add_of_nonneg_right (h'.loss_nonneg huv hp)).trans_eq (h'.energy_balance huv)

theorem OnArc.energy_le (h : OnArc ν β p Z (Icc a b))
    (hp : dissipative ν p) (ht : t ∈ Icc a b) :
    energy ν β 0 (Z t) ≤ energy ν β 0 (Z a) :=
  h.energy_antitoneOn ordConnected_Icc hp (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

theorem OnArc.loss_le (h : OnArc ν β p Z (Icc a b)) (hab : a ≤ b)
    {M : ℝ} (hM : ∀ t ∈ Icc a b, dissipation ν p (Z t) ≤ M) :
    loss ν p Z a b ≤ (b-a)*M := by
  have hi := intervalIntegral.integral_mono_on hab (h.integrable_dissipation hab)
    (g := fun _ => M) intervalIntegrable_const hM
  simpa only [loss, intervalIntegral.integral_const, smul_eq_mul] using hi

end Kirchhoff.Weights.Cluster
