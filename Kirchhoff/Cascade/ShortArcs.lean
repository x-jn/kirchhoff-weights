module

public import Kirchhoff.Dynamics.Flow
public import Kirchhoff.Cascade.Freeze
public import Kirchhoff.Cascade.Gluing
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option linter.concreteInstances false

/-!
# Short arcs in the finite trial problem

The scalar `b` is the offset coefficient `β - B`. Frequencies `ρ` are in generation
time. No upper bound on a passive frequency and no bound on the number of passive
labels is used for the estimates on the coefficient.
-/

noncomputable section

namespace Kirchhoff.Cascade.ShortArcs

open Set Kirchhoff.Modal

variable {ι : Type*} [Fintype ι]
variable {b μ E H D t R : ℝ} {ρ : ι → ℝ} {P : Finset ι} {z : State ι}

/-- The first derivative of the common coefficient along the flow. -/
def dc (ρ : ι → ℝ) (z : State ι) : ℝ :=
  ∑ i, 2 * ρ i * z.1 i * z.2 i

/-- The second derivative of the common coefficient along the flow. -/
def ddc (b : ℝ) (ρ : ι → ℝ) (z : State ι) : ℝ :=
  ∑ i, 2 * ρ i ^ 2 * (z.2 i ^ 2 - coeff b z * z.1 i ^ 2)

/-- Instantaneous energy of a single oscillator in the varying coefficient. -/
def modeEnergy (b : ℝ) (z : State ι) (i : ι) : ℝ :=
  coeff b z * z.1 i ^ 2 + z.2 i ^ 2

/-- Passive energy with one additional squared frequency weight. -/
def W (b : ℝ) (ρ : ι → ℝ) (P : Finset ι) (z : State ι) : ℝ :=
  ∑ i ∈ P, (1 + ρ i ^ 2) * modeEnergy b z i

def dW (ρ : ι → ℝ) (P : Finset ι) (z : State ι) : ℝ :=
  ∑ i ∈ P, (1 + ρ i ^ 2) * (dc ρ z * z.1 i ^ 2)

/-- Upper bound on the weighted energy of all modes while `W ≤ 1`. -/
def J (E H : ℝ) : ℝ := 1 + (1 + H ^ 2) * (2 * E)

/-- Bound on the first derivative when `μ > 0` is a lower bound on `b`. -/
def M (μ E H : ℝ) : ℝ := (1 + μ⁻¹) * J E H

/-- Exponent in the energy comparison. -/
def K (μ E H : ℝ) : ℝ := M μ E H * μ⁻¹

theorem hasDerivAt_coeff (b : ℝ) (ρ : ι → ℝ) (z : State ι) (t : ℝ) :
    HasDerivAt (fun s => coeff b (flow b ρ z s)) (dc ρ (flow b ρ z t)) t := by
  have hx := (hasDerivAt_field_iff.mp (hasDerivAt_flow b ρ z t)).1
  unfold coeff dc
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro i _
  convert (hx i).fun_pow 2 using 1
  norm_num
  ring

theorem hasDerivAt_dc (b : ℝ) (ρ : ι → ℝ) (z : State ι) (t : ℝ) :
    HasDerivAt (fun s => dc ρ (flow b ρ z s)) (ddc b ρ (flow b ρ z t)) t := by
  obtain ⟨hx, hv⟩ := hasDerivAt_field_iff.mp (hasDerivAt_flow b ρ z t)
  unfold dc ddc
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hx i).const_mul (2 * ρ i)).fun_mul (hv i) using 1
  ring

theorem hasDerivAt_modeEnergy (b : ℝ) (ρ : ι → ℝ) (z : State ι) (i : ι) (t : ℝ) :
    HasDerivAt (fun s => modeEnergy b (flow b ρ z s) i)
      (dc ρ (flow b ρ z t) * (flow b ρ z t).1 i ^ 2) t := by
  obtain ⟨hx, hv⟩ := hasDerivAt_field_iff.mp (hasDerivAt_flow b ρ z t)
  unfold modeEnergy
  convert ((hasDerivAt_coeff b ρ z t).fun_mul ((hx i).fun_pow 2)).add ((hv i).fun_pow 2)
    using 1
  norm_num
  ring

theorem hasDerivAt_W (b : ℝ) (ρ : ι → ℝ) (P : Finset ι) (z : State ι) (t : ℝ) :
    HasDerivAt (fun s => W b ρ P (flow b ρ z s)) (dW ρ P (flow b ρ z t)) t :=
  HasDerivAt.fun_sum (u := P) fun i _ =>
    (hasDerivAt_modeEnergy b ρ z i t).const_mul (1 + ρ i ^ 2)

theorem coeff_lower (b : ℝ) (z : State ι) : b ≤ coeff b z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem coeff_upper (hb : 0 ≤ b) (hE : energy b z ≤ E) : coeff b z ≤ b + E + 1 := by
  have hx : 0 ≤ ∑ i, z.1 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, z.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold energy at hE
  unfold coeff
  nlinarith [sq_nonneg ((∑ i, z.1 i ^ 2) - 1), mul_nonneg hb hx]

theorem energy_nonneg (hb : 0 ≤ b) (z : State ι) : 0 ≤ energy b z := by
  unfold energy
  positivity

theorem modeEnergy_nonneg (hb : 0 ≤ b) (z : State ι) (i : ι) : 0 ≤ modeEnergy b z i :=
  add_nonneg (mul_nonneg (hb.trans (coeff_lower b z)) (sq_nonneg _)) (sq_nonneg _)

theorem W_nonneg (hb : 0 ≤ b) (ρ : ι → ℝ) (P : Finset ι) (z : State ι) :
    0 ≤ W b ρ P z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (modeEnergy_nonneg hb z i)

theorem modeEnergy_sum (hb : 0 ≤ b) (z : State ι) :
    ∑ i, modeEnergy b z i ≤ 2 * energy b z := by
  have hx : 0 ≤ ∑ i, z.1 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, z.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold modeEnergy energy coeff
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [mul_nonneg hb hx]

theorem total_weight_bound (hb : 0 ≤ b) (hE : energy b z ≤ E)
    (hH : ∀ i ∉ P, |ρ i| ≤ H) (hW : W b ρ P z ≤ 1) : W b ρ Finset.univ z ≤ J E H := by
  classical
  unfold W
  rw [← Finset.sum_add_sum_compl P]
  refine add_le_add hW ?_
  calc
    _ ≤ ∑ i ∈ Pᶜ, (1 + H ^ 2) * modeEnergy b z i := by
      apply Finset.sum_le_sum
      intro i hi
      have hsq : ρ i ^ 2 ≤ H ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (ρ i))
          (hH i (Finset.mem_compl.mp hi)) 2
      exact mul_le_mul_of_nonneg_right (add_le_add_right hsq _) (modeEnergy_nonneg hb z i)
    _ ≤ (1 + H ^ 2) * (2 * E) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_univ_sum_of_nonneg (modeEnergy_nonneg hb z)).trans
        ((modeEnergy_sum hb z).trans (mul_le_mul_of_nonneg_left hE (by norm_num)))

theorem x_sq_le (hμ : 0 < μ) (hb : μ ≤ b) (z : State ι) (i : ι) :
    z.1 i ^ 2 ≤ μ⁻¹ * modeEnergy b z i := by
  rw [← div_eq_inv_mul, le_div_iff₀ hμ]
  unfold modeEnergy
  nlinarith [mul_le_mul_of_nonneg_right (hb.trans (coeff_lower b z)) (sq_nonneg (z.1 i)),
    sq_nonneg (z.2 i)]

theorem v_sq_le (hb : 0 ≤ b) (z : State ι) (i : ι) : z.2 i ^ 2 ≤ modeEnergy b z i :=
  le_add_of_nonneg_left (mul_nonneg (hb.trans (coeff_lower b z)) (sq_nonneg _))


theorem dc_bound (hμ : 0 < μ) (hb : μ ≤ b) (hE : energy b z ≤ E)
    (hH : ∀ i ∉ P, |ρ i| ≤ H) (hW : W b ρ P z ≤ 1) : |dc ρ z| ≤ M μ E H := by
  have hb' := hμ.le.trans hb
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_weight_bound hb' hE hH hW)
    (show 0 ≤ 1 + μ⁻¹ by positivity))
  unfold W
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he := modeEnergy_nonneg hb' z i
  calc
    _ ≤ z.1 i ^ 2 + ρ i ^ 2 * z.2 i ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (z.1 i + ρ i * z.2 i),
        sq_nonneg (z.1 i - ρ i * z.2 i)]
    _ ≤ μ⁻¹ * modeEnergy b z i + ρ i ^ 2 * modeEnergy b z i :=
      add_le_add (x_sq_le hμ hb z i) (mul_le_mul_of_nonneg_left (v_sq_le hb' z i) (sq_nonneg _))
    _ ≤ _ := by
      linarith [show 0 ≤ μ⁻¹ * ρ i ^ 2 * modeEnergy b z i by positivity]

theorem ddc_bound (hb : 0 ≤ b) (hE : energy b z ≤ E)
    (hH : ∀ i ∉ P, |ρ i| ≤ H) (hW : W b ρ P z ≤ 1) : |ddc b ρ z| ≤ 2 * J E H := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_weight_bound hb hE hH hW)
    (show (0 : ℝ) ≤ 2 by norm_num))
  unfold W
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hc := hb.trans (coeff_lower b z)
  have hd : |z.2 i ^ 2 - coeff b z * z.1 i ^ 2| ≤ modeEnergy b z i := by
    rw [abs_le, modeEnergy]
    constructor <;> linarith [sq_nonneg (z.2 i), mul_nonneg hc (sq_nonneg (z.1 i))]
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * ρ i ^ 2 by positivity), ← mul_assoc]
  exact mul_le_mul (by linarith) hd (abs_nonneg _) (by positivity)

theorem modeEnergy_deriv_bound (hμ : 0 < μ) (hb : μ ≤ b) (hE : energy b z ≤ E)
    (hH : ∀ i ∉ P, |ρ i| ≤ H) (hW : W b ρ P z ≤ 1) (i : ι) :
    |dc ρ z * z.1 i ^ 2| ≤ K μ E H * modeEnergy b z i := by
  have hc := dc_bound hμ hb hE hH hW
  rw [abs_mul, abs_of_nonneg (sq_nonneg (z.1 i)), K, mul_assoc]
  exact mul_le_mul hc (x_sq_le hμ hb z i) (sq_nonneg _) ((abs_nonneg _).trans hc)

theorem dW_bound (hμ : 0 < μ) (hb : μ ≤ b) (hE : energy b z ≤ E)
    (hH : ∀ i ∉ P, |ρ i| ≤ H) (hW : W b ρ P z ≤ 1) :
    |dW ρ P z| ≤ K μ E H * W b ρ P z := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold W
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + ρ i ^ 2 by positivity), mul_left_comm (K μ E H)]
  exact mul_le_mul_of_nonneg_left (modeEnergy_deriv_bound hμ hb hE hH hW i) (by positivity)

/-- A first contact with the barrier is excluded by the estimate on the
half-open interval strictly before contact. -/
theorem gronwall_bootstrap {f g : ℝ → ℝ} {k : ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hk : 0 ≤ k) (h0 : |f 0| * Real.exp (k * D) < 1)
    (hlocal : ∀ t ∈ Icc 0 D, f t < 1 → |g t| ≤ k * f t) :
    ∀ t ∈ Icc 0 D, f t < 1 := by
  intro s hs
  by_contra! hs'
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hclosed := (isClosed_Ici (a := (1 : ℝ))).preimage hf
  obtain ⟨r, hr, hmin⟩ := (isCompact_Icc.inter_right hclosed).exists_isLeast
    (show (Icc 0 D ∩ f ⁻¹' Ici 1).Nonempty from ⟨s, hs, hs'⟩)
  have hbound (x : ℝ) (hx : x ∈ Ico 0 r) : ‖g x‖ ≤ k * ‖f x‖ + 0 := by
    have hxD : x ∈ Icc 0 D := ⟨hx.1, hx.2.le.trans hr.1.2⟩
    have hfx : f x < 1 := lt_of_not_ge fun h => (not_le.mpr hx.2) (hmin ⟨hxD, h⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
    exact (hlocal x hxD hfx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hk)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hf.continuousOn
    (fun x _ => (hd x).hasDerivWithinAt) (le_refl _) hbound r (right_mem_Icc.mpr hr.1.1)
  rw [gronwallBound_ε0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hgr
  have hrc : 1 ≤ f r := hr.2
  exact not_le_of_gt h0 <| hrc.trans <| (le_abs_self _).trans <| hgr.trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.1.2 hk))
      (abs_nonneg _)

/-- The only smallness requirement for propagation over time `D` involves the initial
passive energy. Its threshold is independent of the passive frequencies. -/
theorem bootstrap (hμ : 0 < μ) (hb : μ ≤ b) (hE : energy b z ≤ E)
    (hH : ∀ i ∉ P, |ρ i| ≤ H) (h0 : W b ρ P z * Real.exp (K μ E H * D) < 1) :
    ∀ t ∈ Icc 0 D, W b ρ P (flow b ρ z t) < 1 := by
  have hb' := hμ.le.trans hb
  have hE' := (energy_nonneg hb' z).trans hE
  apply gronwall_bootstrap (hasDerivAt_W b ρ P z)
    (k := K μ E H) (by unfold K M J; positivity)
  · rwa [flow_zero, abs_of_nonneg (W_nonneg hb' ρ P z)]
  intro t _ ht
  exact dW_bound hμ hb (by rw [energy_flow]; exact hE) hH ht.le

/-- All constants here can be chosen before the band width. -/
theorem coefficient_bounds {β : ℝ} (hμ : 0 < μ) (hb : μ ≤ b) (hbβ : b ≤ β)
    (hE : energy b z ≤ E) (hH : ∀ i ∉ P, |ρ i| ≤ H)
    (h0 : W b ρ P z * Real.exp (K μ E H * D) < 1) (ht : t ∈ Icc 0 D) :
    μ ≤ coeff b (flow b ρ z t) ∧ coeff b (flow b ρ z t) ≤ β + E + 1 ∧
    |dc ρ (flow b ρ z t)| ≤ M μ E H ∧ |ddc b ρ (flow b ρ z t)| ≤ 2 * J E H := by
  have hb' := hμ.le.trans hb
  have hEt : energy b (flow b ρ z t) ≤ E := by rwa [energy_flow]
  have hw := (bootstrap hμ hb hE hH h0 t ht).le
  exact ⟨hb.trans (coeff_lower b _), (coeff_upper hb' hEt).trans (by linarith),
    dc_bound hμ hb hEt hH hw, ddc_bound hb' hEt hH hw⟩

/-- Trial values bounded separately in both coordinates give an explicit
upper bound on the initial weighted energy. -/
theorem initial_W_bound {β : ℝ} {r : ι → ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β)
    (hE : energy b z ≤ E) (P : Finset ι) (ρ : ι → ℝ)
    (hr : ∀ i ∈ P, |z.1 i| ≤ r i ∧ |z.2 i| ≤ r i) :
    W b ρ P z ≤ (β + E + 2) * ∑ i ∈ P, (1 + ρ i ^ 2) * r i ^ 2 := by
  unfold W
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm (β + E + 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx : z.1 i ^ 2 ≤ r i ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hr i hi).1 2
  have hv : z.2 i ^ 2 ≤ r i ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hr i hi).2 2
  have hc : coeff b z ≤ β + E + 1 := (coeff_upper hb hE).trans (by linarith)
  have hc' := (hb.trans (coeff_lower b z)).trans hc
  unfold modeEnergy
  linarith [mul_le_mul hc hx (sq_nonneg _) hc']

theorem modeEnergy_bound (hμ : 0 < μ) (hb : μ ≤ b) (hE : energy b z ≤ E)
    (hH : ∀ i ∉ P, |ρ i| ≤ H) (h0 : W b ρ P z * Real.exp (K μ E H * D) < 1)
    (i : ι) (ht : t ∈ Icc 0 D) :
    modeEnergy b (flow b ρ z t) i ≤ modeEnergy b z i * Real.exp (K μ E H * D) := by
  have hb' := hμ.le.trans hb
  have hE' := (energy_nonneg hb' z).trans hE
  have hk : 0 ≤ K μ E H := by unfold K M J; positivity
  have hd := hasDerivAt_modeEnergy b ρ z i
  have hbound (s : ℝ) (hs : s ∈ Ico 0 D) :
      ‖dc ρ (flow b ρ z s) * (flow b ρ z s).1 i ^ 2‖ ≤
        K μ E H * ‖modeEnergy b (flow b ρ z s) i‖ + 0 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (modeEnergy_nonneg hb' _ i), add_zero]
    exact modeEnergy_deriv_bound hμ hb (by rw [energy_flow]; exact hE) hH
      (bootstrap hμ hb hE hH h0 s (Ico_subset_Icc_self hs)).le i
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hd s) (fun s _ => (hd s).hasDerivWithinAt)
    (le_refl _) hbound t ht
  rw [gronwallBound_ε0, sub_zero, flow_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (modeEnergy_nonneg hb' _ i), abs_of_nonneg (modeEnergy_nonneg hb' z i)] at hgr
  exact hgr.trans <| mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)) (modeEnergy_nonneg hb' z i)

/-- Measured in the original Euclidean phase coordinates. -/
def pair (z : State ι) (i : ι) : EuclideanSpace ℝ (Fin 2) := !₂[z.1 i, z.2 i]

omit [Fintype ι] in
theorem pair_sq (z : State ι) (i : ι) : ‖pair z i‖ ^ 2 = z.1 i ^ 2 + z.2 i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

omit [Fintype ι] in
theorem pair_sub_sq (z w : State ι) (i : ι) :
    ‖pair z i - pair w i‖ ^ 2 = (z.1 i - w.1 i) ^ 2 + (z.2 i - w.2 i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

omit [Fintype ι] in
theorem pair_coords (hz : ‖pair z i‖ ≤ R) : |z.1 i| ≤ R ∧ |z.2 i| ≤ R := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [pair_sq] at h
  constructor <;> apply abs_le_of_sq_le_sq _ ((norm_nonneg _).trans hz) <;>
    linarith [sq_nonneg (z.1 i), sq_nonneg (z.2 i)]

/-- Common factor for pair norms over all frequencies. -/
def growth (μ β E H D : ℝ) : ℝ :=
  Real.sqrt ((1 + μ⁻¹) * (β + E + 1) * Real.exp (K μ E H * D))

theorem pair_bound {β : ℝ} (hμ : 0 < μ) (hb : μ ≤ b) (hbβ : b ≤ β)
    (hE : energy b z ≤ E) (hH : ∀ i ∉ P, |ρ i| ≤ H)
    (h0 : W b ρ P z * Real.exp (K μ E H * D) < 1)
    (i : ι) (hi : ‖pair z i‖ ≤ R) (ht : t ∈ Icc 0 D) :
    ‖pair (flow b ρ z t) i‖ ≤ growth μ β E H D * R := by
  have hb' := hμ.le.trans hb
  have hE' := (energy_nonneg hb' z).trans hE
  have hβ := hb'.trans hbβ
  have hR := (norm_nonneg _).trans hi
  have hcoef : coeff b z ≤ β + E + 1 := (coeff_upper hb' hE).trans (by linarith)
  have hz : modeEnergy b z i ≤ (β + E + 1) * R ^ 2 := by
    have hR2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
    rw [pair_sq] at hR2
    unfold modeEnergy
    linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (z.1 i)),
      mul_le_mul_of_nonneg_right (show 1 ≤ β + E + 1 by linarith) (sq_nonneg (z.2 i)),
      mul_le_mul_of_nonneg_left hR2 (show 0 ≤ β + E + 1 by positivity)]
  have hfact : 0 ≤ 1 + μ⁻¹ := by positivity
  unfold growth
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), pair_sq, mul_pow,
    Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (1 + μ⁻¹) * modeEnergy b (flow b ρ z t) i := by
      linarith [x_sq_le hμ hb (flow b ρ z t) i, v_sq_le hb' (flow b ρ z t) i]
    _ ≤ (1 + μ⁻¹) * (((β + E + 1) * R ^ 2) * Real.exp (K μ E H * D)) :=
      mul_le_mul_of_nonneg_left ((modeEnergy_bound hμ hb hE hH h0 i ht).trans
        (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le)) hfact
    _ = _ := by ring

/-- A bound for scalar increments, stated with the total arc duration. -/
theorem increment {f g : ℝ → ℝ} {L : ℝ} (hd : ∀ s, HasDerivAt f (g s) s)
    (hL : 0 ≤ L) (hle : ∀ s ∈ Icc 0 D, |g s| ≤ L) (ht : t ∈ Icc 0 D) :
    |f t - f 0| ≤ L * D := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt) (fun s (hs : s ∈ Ico 0 D) => by
      rw [Real.norm_eq_abs]
      exact hle s (Ico_subset_Icc_self hs)) t ht
  rw [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 hL)

/-- Each short-arc variation has a factor of the mode's own frequency.
This factor is important for the modes below the active band. -/
theorem pair_variation {β : ℝ} (hμ : 0 < μ) (hb : μ ≤ b) (hbβ : b ≤ β)
    (hE : energy b z ≤ E) (hH : ∀ i ∉ P, |ρ i| ≤ H)
    (h0 : W b ρ P z * Real.exp (K μ E H * D) < 1)
    (i : ι) (hi : ‖pair z i‖ ≤ R) (ht : t ∈ Icc 0 D) :
    ‖pair (flow b ρ z t) i - pair z i‖ ≤
      ((β + E + 2) * D * growth μ β E H D) * |ρ i| * R := by
  have hb' := hμ.le.trans hb
  have hE' := (energy_nonneg hb' z).trans hE
  have hβ := hb'.trans hbβ
  have hR := (norm_nonneg _).trans hi
  have hD := ht.1.trans ht.2
  have hg : 0 ≤ growth μ β E H D := Real.sqrt_nonneg _
  have hv (s : ℝ) := (hasDerivAt_field_iff.mp (hasDerivAt_flow b ρ z s)).2 i
  have hx (s : ℝ) := (hasDerivAt_field_iff.mp (hasDerivAt_flow b ρ z s)).1 i
  have hdx := increment hx
    (show 0 ≤ |ρ i| * (growth μ β E H D * R) by positivity)
    (fun s hs => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (pair_coords (pair_bound hμ hb hbβ hE hH h0 i hi hs)).2 (abs_nonneg _)) ht
  have hdv := increment hv
    (show 0 ≤ |ρ i| * (β + E + 1) * (growth μ β E H D * R) by positivity)
    (fun s hs => by
      obtain ⟨hl, hu, _⟩ := coefficient_bounds hμ hb hbβ hE hH h0 hs
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (hμ.le.trans hl)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
        (pair_coords (pair_bound hμ hb hbβ hE hH h0 i hi hs)).1
        (abs_nonneg _) (by positivity)) ht
  rw [flow_zero] at hdx hdv
  have heq : |(flow b ρ z t).1 i - z.1 i| + |(flow b ρ z t).2 i - z.2 i| ≤
      (β + E + 2) * D * growth μ β E H D * |ρ i| * R := by linarith
  refine le_trans ?_ heq
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), pair_sub_sq, add_sq, sq_abs, sq_abs]
  linarith [show 0 ≤ 2 * |(flow b ρ z t).1 i - z.1 i| * |(flow b ρ z t).2 i - z.2 i|
    by positivity]


omit [Fintype ι] in
theorem pair_sub_coords {w : State ι} (hz : ‖pair z i - pair w i‖ ≤ R) :
    |z.1 i - w.1 i| ≤ R ∧ |z.2 i - w.2 i| ≤ R := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [pair_sub_sq] at h
  constructor <;> apply abs_le_of_sq_le_sq _ ((norm_nonneg _).trans hz) <;>
    linarith [sq_nonneg (z.1 i - w.1 i), sq_nonneg (z.2 i - w.2 i)]

/-- Both phase components satisfy the estimates needed to freeze the passive
coordinate sums at interior points of an independently started arc. Only the
values of `idx` on the passive labels are used. -/
theorem observations {β a C U : ℝ} {m N : ℕ} {r : ℕ → ℝ}
    (idx : Label → ι) (hm : m < 4 * N) (ha : 0 < a)
    (hμ : 0 < μ) (hb : μ ≤ b) (hbβ : b ≤ β)
    (hE : energy b z ≤ E) (hH : ∀ i ∉ P, |ρ i| ≤ H)
    (h0 : W b ρ P z * Real.exp (K μ E H * D) < 1)
    (hC : growth μ β E H D ≤ C)
    (hCU : (β + E + 2) * D * growth μ β E H D * U ≤ C)
    (hi : ∀ i ∈ passiveLabels N m, ‖pair z (idx i)‖ ≤ r i.1)
    (hρ : ∀ i : Label, i.1 < m / 4 → |ρ (idx i)| ≤ U * (a ^ i.1 / a ^ (m / 4)))
    (ht : t ∈ Icc 0 D) :
    Freeze.Observation N m a C r (fun i => z.1 (idx i))
      (fun i => (flow b ρ z t).1 (idx i)) ∧
    Freeze.Observation N m a C r (fun i => z.2 (idx i))
      (fun i => (flow b ρ z t).2 (idx i)) := by
  have hβ := (hμ.le.trans hb).trans hbβ
  have hE' := (energy_nonneg (hμ.le.trans hb) z).trans hE
  have hD := ht.1.trans ht.2
  have hg : 0 ≤ growth μ β E H D := Real.sqrt_nonneg _
  have hbound (i : Label) (hip : i ∈ passiveLabels N m) :
      ‖pair (flow b ρ z t) (idx i)‖ ≤ C * r i.1 :=
    (pair_bound hμ hb hbβ hE hH h0 _ (hi i hip) ht).trans
      (mul_le_mul_of_nonneg_right hC ((norm_nonneg _).trans (hi i hip)))
  have hstep (i : Label) (hij : i.1 < m / 4) :
      ‖pair (flow b ρ z t) (idx i) - pair z (idx i)‖ ≤ C * (a ^ i.1 / a ^ (m / 4)) * r i.1 := by
    have hip := (slow_passive hij le_rfl hm).1
    have hr := (norm_nonneg _).trans (hi i hip)
    refine (pair_variation hμ hb hbβ hE hH h0 (idx i) (hi i hip) ht).trans ?_
    apply mul_le_mul_of_nonneg_right _ hr
    refine (mul_le_mul_of_nonneg_left (hρ i hij) (by positivity :
      0 ≤ (β + E + 2) * D * growth μ β E H D)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCU (by positivity)
  exact ⟨⟨fun i hip => (pair_coords (hbound i hip)).1,
          fun i hij => (pair_sub_coords (hstep i hij)).1⟩,
         ⟨fun i hip => (pair_coords (hbound i hip)).2,
          fun i hij => (pair_sub_coords (hstep i hij)).2⟩⟩


open Filter

/-- Sum over the finite set of labels by extending the nonnegative majorant
to all generations. -/
theorem sum_all_labels {N : ℕ} {F : ℕ → ℝ} (hF : Summable F) (hFn : ∀ n, 0 ≤ F n)
    (P : Finset ↥(allLabels N)) :
    ∑ i ∈ P, F i.val.1 ≤ 2 * ∑' l, F l := by
  refine (Finset.sum_le_univ_sum_of_nonneg (f := fun i : ↥(allLabels N) => F i.val.1)
    (fun i => hFn i.val.1)).trans ?_
  rw [Finset.sum_coe_sort (allLabels N) (fun i => F i.1), allLabels, Freeze.sum_labels _ F]
  exact mul_le_mul_of_nonneg_left (hF.sum_le_tsum _ (fun n _ => hFn n)) (by norm_num)

theorem weighted_point_bound [Kirchhoff.Cascade.Growth] {a α U x : ℝ} {j₀ l : ℕ} (hx : |x| ≤ U * a ^ l) :
    (1 + x ^ 2) * Cascade.R α j₀ l ^ 2 ≤
      (1 + U ^ 2) * ((1 + a ^ (2*l)) * Cascade.R α j₀ l ^ 2) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs, mul_pow] at hs
  rw [← mul_assoc, mul_comm 2 l, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [sq_nonneg U, sq_nonneg (a ^ l)]

theorem weighted_input [Kirchhoff.Cascade.Growth] {a α U : ℝ} {j₀ N : ℕ} (ha : 0 < a) (hα : 0 < α)
    {P : Finset ↥(allLabels N)} {ρ : ↥(allLabels N) → ℝ}
    (hρ : ∀ i ∈ P, |ρ i| ≤ U * a ^ i.val.1) :
    ∑ i ∈ P, (1 + ρ i ^ 2) * Cascade.R α j₀ i.val.1 ^ 2 ≤
      (1 + U ^ 2) * (2 * ∑' l : ℕ, (1 + a ^ (2*l)) * Cascade.R α j₀ l ^ 2) := by
  have h := sum_all_labels (Gaussian.summable_W hα ha j₀) (fun n => by positivity) P
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + U ^ 2 by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => weighted_point_bound (hρ i hi)

private theorem small_weighted_input [Kirchhoff.Cascade.Growth] {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (C V L : ℝ) :
    ∀ᶠ j₀ : ℕ in atTop, C * (V * (2 * ∑' l : ℕ, (1 + a ^ (2*l)) * Cascade.R α j₀ l ^ 2))
      * L < 1 := by
  have ht := ((((Gaussian.W_tendsto hα ha).const_mul (2 : ℝ)).const_mul V).const_mul C).mul_const L
  simp only [mul_zero, zero_mul] at ht
  exact ht.eventually_lt_const (by norm_num)

theorem initial_W_uniform [Kirchhoff.Cascade.Growth] {a α : ℝ} {j₀ N : ℕ} {β U : ℝ} (ha : 0 < a) (hα : 0 < α)
    {ρ : ↥(allLabels N) → ℝ} {P : Finset ↥(allLabels N)} {z : State ↥(allLabels N)}
    (hb : 0 ≤ b) (hbβ : b ≤ β) (he : energy b z ≤ E)
    (hρ : ∀ i ∈ P, |ρ i| ≤ U * a ^ i.val.1)
    (hz : ∀ i ∈ P, ‖pair z i‖ ≤ Cascade.R α j₀ i.val.1) :
    W b ρ P z ≤ (β + E + 2) * ((1 + U ^ 2) *
      (2 * ∑' l : ℕ, (1 + a ^ (2*l)) * Cascade.R α j₀ l ^ 2)) := by
  have hc : 0 ≤ β + E + 2 := by
    have hβ := hb.trans hbβ
    have hE := (energy_nonneg hb z).trans he
    positivity
  let r : ↥(allLabels N) → ℝ := fun i => Cascade.R α j₀ i.val.1
  have hcoords : ∀ i ∈ P, |z.1 i| ≤ r i ∧ |z.2 i| ≤ r i :=
    fun i hi => pair_coords (ι := ↥(allLabels N)) (z := z) (i := i) (R := r i) (hz i hi)
  have hw := initial_W_bound (ι := ↥(allLabels N)) (b := b) (β := β) (E := E)
    (z := z) (r := r) hb hbβ he P ρ hcoords
  have hsum := weighted_input (j₀ := j₀) (N := N) (P := P) (ρ := ρ) (U := U) ha hα hρ
  exact hw.trans (mul_le_mul_of_nonneg_left hsum hc)

/-- Initial smallness follows from the Gaussian trial radii. In particular the
threshold for the starting parameter is independent of the final generation. -/
theorem eventually_initial_W [Kirchhoff.Cascade.Growth] {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (μ E H D : ℝ) (β U : ℝ) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ (N : ℕ) (b : ℝ) (ρ : ↥(allLabels N) → ℝ)
      (P : Finset ↥(allLabels N)) (z : State ↥(allLabels N)),
      0 ≤ b → b ≤ β → energy b z ≤ E →
      (∀ i ∈ P, |ρ i| ≤ U * a ^ i.val.1) →
      (∀ i ∈ P, ‖pair z i‖ ≤ Cascade.R α j₀ i.val.1) →
      W b ρ P z * Real.exp (K μ E H * D) < 1 := by
  refine (small_weighted_input hα ha (β + E + 2) (1 + U ^ 2)
    (Real.exp (K μ E H * D))).mono ?_
  intro j₀ hj N b ρ P z hb hbβ he hρ hz
  have hw := initial_W_uniform ha hα hb hbβ he hρ hz
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le) hj

/-! ## Comparison with the active ideal solution -/

/-- A finite family of oscillators in an externally specified coefficient. -/
def drift (ρ : ι → ℝ) (c : ℝ) (z : State ι) : State ι :=
  (fun i => ρ i * z.2 i, fun i => -ρ i * c * z.1 i)

theorem coords_le (z : State ι) (i : ι) : |z.1 i| ≤ ‖z‖ ∧ |z.2 i| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact ⟨(norm_le_pi_norm z.1 i).trans (norm_fst_le z),
    (norm_le_pi_norm z.2 i).trans (norm_snd_le z)⟩

theorem state_le {X : ℝ} (hX : 0 ≤ X)
    (hz : ∀ i, |z.1 i| ≤ X ∧ |z.2 i| ≤ X) : ‖z‖ ≤ X := by
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hX, pi_norm_le_iff_of_nonneg hX]
  exact ⟨fun i => by rw [Real.norm_eq_abs]; exact (hz i).1,
    fun i => by rw [Real.norm_eq_abs]; exact (hz i).2⟩

theorem norm_energy_bound (hb : 0 ≤ b) (he : energy b z ≤ E) : ‖z‖ ≤ E + 2 := by
  have hE := (energy_nonneg hb z).trans he
  have hx : 0 ≤ ∑ i, z.1 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, z.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold energy at he
  have hX : (∑ i, z.1 i ^ 2) ≤ E + 1 := by
    nlinarith [mul_nonneg hb hx, sq_nonneg ((∑ i, z.1 i ^ 2) - 1)]
  have hV : (∑ i, z.2 i ^ 2) ≤ E := by
    nlinarith [mul_nonneg hb hx, sq_nonneg (∑ i, z.1 i ^ 2)]
  apply state_le (by positivity)
  intro i
  have hxi : z.1 i ^ 2 ≤ E + 1 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (z.1 j)) (Finset.mem_univ i)).trans hX
  have hvi : z.2 i ^ 2 ≤ E :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (z.2 j)) (Finset.mem_univ i)).trans hV
  constructor <;> apply abs_le_of_sq_le_sq _ (by positivity) <;> nlinarith

/-- A Lipschitz estimate using only the cardinality of the active set. -/
theorem coeff_lipschitz {w : State ι} {V : ℝ} (β : ℝ) (hz : ‖z‖ ≤ V) (hw : ‖w‖ ≤ V) :
    |coeff β z - coeff β w| ≤ Fintype.card ι * (2 * V) * ‖z - w‖ := by
  have hV := (norm_nonneg _).trans hz
  unfold coeff
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  refine (Freeze.abs_sq_sub_bound ((coords_le z i).1.trans hz) ((coords_le w i).1.trans hw)).trans ?_
  exact mul_le_mul_of_nonneg_left (coords_le (z - w) i).1 (by positivity)


theorem mul_error {a b c d A B U V : ℝ} (ha : |a| ≤ A) (hd : |d| ≤ B)
    (hac : |a - c| ≤ U) (hbd : |b - d| ≤ V) :
    |a * b - c * d| ≤ A * V + U * B := by
  rw [show a * b - c * d = a * (b - d) + (a - c) * d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul ha hbd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hac hd (abs_nonneg _) ((abs_nonneg _).trans hac))

/-- Comparison works both for the active system and for passive transfer columns.
For the latter the coefficient is specified, so the feedback constant `L` vanishes. -/
theorem drift_bound {η : ι → ℝ} {c d C V L ε : ℝ} {w : State ι}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hρ : ∀ i, |ρ i| ≤ H)
    (hρη : ∀ i, |ρ i - η i| ≤ ε) (hc : |c| ≤ C) (hd : |d| ≤ C)
    (hcd : |c - d| ≤ L * ‖z - w‖ + ε) (hw : ‖w‖ ≤ V) :
    ‖drift ρ c z - drift η d w‖ ≤
      H * (1 + C + L * V) * ‖z - w‖ + (1 + H + C) * ε * V := by
  have hC := (abs_nonneg _).trans hc
  have hV := (norm_nonneg _).trans hw
  apply state_le (by positivity)
  intro i
  have hq : |ρ i * c - η i * d| ≤ H * (L * ‖z - w‖ + ε) + ε * C :=
    mul_error (hρ i) hd (hρη i) hcd
  constructor
  · change |ρ i * z.2 i - η i * w.2 i| ≤ _
    refine (mul_error (hρ i) ((coords_le w i).2.trans hw) (hρη i)
      (show |z.2 i - w.2 i| ≤ ‖z - w‖ from (coords_le (z - w) i).2)).trans ?_
    linarith [show 0 ≤ H * C * ‖z - w‖ by positivity,
      show 0 ≤ H * L * V * ‖z - w‖ by positivity,
      show 0 ≤ (H + C) * ε * V by positivity]
  · change |-ρ i * c * z.1 i - -η i * d * w.1 i| ≤ _
    rw [neg_mul, neg_mul, neg_mul, neg_mul, neg_sub_neg, abs_sub_comm]
    have hrc : |ρ i * c| ≤ H * C := by
      rw [abs_mul]
      exact mul_le_mul (hρ i) hc (abs_nonneg _) hH
    refine (mul_error hrc ((coords_le w i).1.trans hw) hq
      (show |z.1 i - w.1 i| ≤ ‖z - w‖ from (coords_le (z - w) i).1)).trans ?_
    linarith [show 0 ≤ H * ‖z - w‖ by positivity, show 0 ≤ ε * V by positivity]


theorem gronwall_factor (δ k e D r : ℝ) :
    gronwallBound (δ * r) k (e * r) D = gronwallBound δ k e D * r := by
  unfold gronwallBound
  split <;> ring

/-- Grönwall comparison in the maximum norm, uniform in the dimension. -/
theorem system_comparison {η : ι → ℝ} {c d : ℝ → ℝ} {f g : ℝ → State ι}
    {C V L ε δ : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hρ : ∀ i, |ρ i| ≤ H) (hρη : ∀ i, |ρ i - η i| ≤ ε)
    (hf : ∀ s, HasDerivAt f (drift ρ (c s) (f s)) s)
    (hg : ∀ s, HasDerivAt g (drift η (d s) (g s)) s)
    (hc : ∀ s ∈ Icc 0 D, |c s| ≤ C) (hd : ∀ s ∈ Icc 0 D, |d s| ≤ C)
    (hcd : ∀ s ∈ Icc 0 D, |c s - d s| ≤ L * ‖f s - g s‖ + ε)
    (hw : ∀ s ∈ Icc 0 D, ‖g s‖ ≤ V) (h0 : ‖f 0 - g 0‖ ≤ δ)
    (ht : t ∈ Icc 0 D) :
    ‖f t - g t‖ ≤ gronwallBound δ (H * (1 + C + L * V)) ((1 + H + C) * ε * V) D := by
  have hC := (abs_nonneg _).trans (hc t ht)
  have hV := (norm_nonneg _).trans (hw t ht)
  have hδ := (norm_nonneg _).trans h0
  have hder (s : ℝ) := (hf s).sub (hg s)
  have hbound (s : ℝ) (hs : s ∈ Ico 0 D) :
      ‖drift ρ (c s) (f s) - drift η (d s) (g s)‖ ≤
        H * (1 + C + L * V) * ‖f s - g s‖ + (1 + H + C) * ε * V := by
    have hs' := Ico_subset_Icc_self hs
    exact drift_bound hH hL hε hρ hρη (hc s hs') (hd s hs') (hcd s hs') (hw s hs')
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hder s) (fun s _ => (hder s).hasDerivWithinAt)
    h0 hbound t ht
  rw [sub_zero] at hgr
  exact hgr.trans (gronwallBound_mono hδ (by positivity) (by positivity) ht.2)

/-- Projection onto just the labels of the active union. -/
def restrict (A : Finset ι) (z : State ι) : State ↥A :=
  (fun i => z.1 i.val, fun i => z.2 i.val)

theorem restrict_norm (A : Finset ι) (z : State ι) : ‖restrict A z‖ ≤ ‖z‖ :=
  state_le (norm_nonneg z) (fun i => coords_le z i.val)

theorem restrict_deriv (A : Finset ι) (b : ℝ) (ρ : ι → ℝ) (z : State ι) (s : ℝ) :
    HasDerivAt (fun t => restrict A (flow b ρ z t))
      (drift (fun i : A => ρ i.val) (coeff b (flow b ρ z s)) (restrict A (flow b ρ z s))) s := by
  obtain ⟨hx, hv⟩ := hasDerivAt_field_iff.mp (hasDerivAt_flow b ρ z s)
  exact (hasDerivAt_pi.mpr (fun i : A => hx i.val)).prodMk
    (hasDerivAt_pi.mpr (fun i : A => hv i.val))

theorem restrict_coeff [DecidableEq ι] (A : Finset ι) (β B : ℝ) (z : State ι) :
    coeff (β - B) z = coeff β (restrict A z) + ((∑ i ∈ Aᶜ, z.1 i ^ 2) - B) := by
  unfold coeff restrict
  dsimp only
  rw [Finset.sum_coe_sort A (fun i => z.1 i ^ 2), ← Finset.sum_add_sum_compl A]
  ring

/-- A single factor for the two- and three-oscillator active comparisons. -/
def activeFactor (β E H D R₀ : ℝ) : ℝ :=
  gronwallBound R₀ (H * (1 + (β + E + 1) + 6 * (E + 2) * (E + 2)))
    ((1 + H + (β + E + 1)) * (E + 2)) D

/-- The trial system keeps all passive oscillators. Only the ideal comparison is
restricted to the active set. Its error depends on the frozen passive sums,
frequency rounding and initial discrepancy, with no dimension dependence. -/
theorem active_comparison [DecidableEq ι] {A : Finset ι} {β B ε R₀ : ℝ}
    {η : ↥A → ℝ} {w : State ↥A} (hA : A.card ≤ 3)
    (hB : 0 ≤ B) (hb : B ≤ β) (hE : energy (β - B) z ≤ E) (he : energy β w ≤ E)
    (hH : 0 ≤ H) (hρ : ∀ i ∈ A, |ρ i| ≤ H) (hε : 0 ≤ ε)
    (hρη : ∀ i : A, |ρ i.val - η i| ≤ ε)
    (hfreeze : ∀ s ∈ Icc 0 D, |(∑ i ∈ Aᶜ, (flow (β - B) ρ z s).1 i ^ 2) - B| ≤ ε)
    (h0 : ‖restrict A z - w‖ ≤ R₀ * ε) (ht : t ∈ Icc 0 D) :
    ‖restrict A (flow (β - B) ρ z t) - flow β η w t‖ ≤ activeFactor β E H D R₀ * ε ∧
    |coeff (β - B) (flow (β - B) ρ z t) - coeff β (flow β η w t)| ≤
      (6 * (E + 2) * activeFactor β E H D R₀ + 1) * ε := by
  let f := flow (β - B) ρ z
  let g := flow β η w
  have hb' := sub_nonneg.mpr hb
  have hβ := hB.trans hb
  have hE' := (energy_nonneg hβ w).trans he
  have he₁ (s : ℝ) : energy (β - B) (f s) ≤ E := by simp only [f, energy_flow]; exact hE
  have he₂ (s : ℝ) : energy β (g s) ≤ E := by simp only [g, energy_flow]; exact he
  have hc (s : ℝ) (_ : s ∈ Icc 0 D) : |coeff (β - B) (f s)| ≤ β + E + 1 := by
    rw [abs_of_nonneg (hb'.trans (coeff_lower _ _))]
    exact (coeff_upper hb' (he₁ s)).trans (by linarith)
  have hd (s : ℝ) (_ : s ∈ Icc 0 D) : |coeff β (g s)| ≤ β + E + 1 := by
    rw [abs_of_nonneg (hβ.trans (coeff_lower _ _))]
    exact coeff_upper hβ (he₂ s)
  have hw (s : ℝ) (_ : s ∈ Icc 0 D) : ‖g s‖ ≤ E + 2 := norm_energy_bound hβ (he₂ s)
  have hcd (s : ℝ) (hs : s ∈ Icc 0 D) :
      |coeff (β - B) (f s) - coeff β (g s)| ≤ 6 * (E + 2) * ‖restrict A (f s) - g s‖ + ε := by
    have hlip := coeff_lipschitz β
      ((restrict_norm A (f s)).trans (norm_energy_bound hb' (he₁ s))) (hw s hs)
    rw [Fintype.card_coe] at hlip
    have hA' : (A.card : ℝ) ≤ 3 := by exact_mod_cast hA
    have hfac : (A.card : ℝ) * (2 * (E + 2)) ≤ 6 * (E + 2) := by
      linarith [mul_le_mul_of_nonneg_right hA' (show 0 ≤ E + 2 by positivity)]
    rw [restrict_coeff A β B (f s), add_sub_right_comm]
    exact (abs_add_le _ _).trans
      (add_le_add (hlip.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))) (hfreeze s hs))
  have hinit : ‖restrict A (f 0) - g 0‖ ≤ R₀ * ε := by simpa only [f, g, flow_zero] using h0
  have hg (s : ℝ) : HasDerivAt g (drift η (coeff β (g s)) (g s)) s :=
    hasDerivAt_flow β η w s
  have hcomp := system_comparison (ρ := fun i : A => ρ i.val) (η := η)
    (f := fun s => restrict A (f s)) (g := g)
    (c := fun s => coeff (β - B) (f s)) (d := fun s => coeff β (g s))
    hH (show 0 ≤ 6 * (E + 2) by positivity) hε (fun i => hρ i.val i.property) hρη
    (restrict_deriv A (β - B) ρ z) hg hc hd hcd hw hinit ht
  rw [show (1 + H + (β + E + 1)) * ε * (E + 2) =
    ((1 + H + (β + E + 1)) * (E + 2)) * ε by ring, gronwall_factor] at hcomp
  refine ⟨hcomp, (hcd t ht).trans ?_⟩
  unfold activeFactor
  have hh := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ 6 * (E + 2) by positivity)
  linarith

/-! ## Transverse crossings -/

theorem slope_lower {x x' : ℝ → ℝ} {σ a u v : ℝ} (huv : u ≤ v)
    (hu : a ≤ u) (hv : v ≤ b) (hder : ∀ s ∈ Icc a b, HasDerivAt x (x' s) s)
    (hslope : ∀ s ∈ Icc a b, σ ≤ x' s) :
    σ * (v - u) ≤ x v - x u := by
  rcases huv.eq_or_lt with h | h
  · simp [h]
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope x x' h
    (HasDerivAt.continuousOn (fun s hs => hder s (hsub hs)))
    (fun s hs => hder s (hsub (Ioo_subset_Icc_self hs)))
  rw [← le_div_iff₀ (sub_pos.mpr h), ← he]
  exact hslope s (hsub (Ioo_subset_Icc_self hs))

/-- A prescribed return window can contain the designated crossing even
when the orbit has earlier zeros. The displacement at the nominal time
controls the time error with the reciprocal of the crossing margin. -/
theorem crossing_window {x x' : ℝ → ℝ} {σ τ r ε : ℝ}
    (hσ : 0 < σ) (hε : |x τ| ≤ ε) (hsmall : ε < σ * r)
    (hder : ∀ s ∈ Icc (τ-r) (τ+r), HasDerivAt x (x' s) s)
    (hslope : ∀ s ∈ Icc (τ-r) (τ+r), σ ≤ x' s) :
    ∃ s ∈ Ioo (τ-r) (τ+r), x s = 0 ∧ |s - τ| ≤ ε / σ ∧
      ∀ y ∈ Icc (τ-r) (τ+r), x y = 0 → y = s := by
  have hr := pos_of_mul_pos_right (((abs_nonneg _).trans hε).trans_lt hsmall) hσ.le
  have hl : τ - r ≤ τ := sub_le_self _ hr.le
  have hu : τ ≤ τ + r := le_add_of_nonneg_right hr.le
  have hleft := slope_lower hl le_rfl hu hder hslope
  have hright := slope_lower hu hl le_rfl hder hslope
  have hneg : x (τ - r) < 0 := by linarith [(abs_le.mp hε).2]
  have hpos : 0 < x (τ + r) := by linarith [(abs_le.mp hε).1]
  obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc (hl.trans hu)
    (HasDerivAt.continuousOn hder) (show (0 : ℝ) ∈ Icc (x (τ-r)) (x (τ+r)) from
      ⟨hneg.le, hpos.le⟩)
  have hs' : s ∈ Ioo (τ-r) (τ+r) :=
    ⟨lt_of_le_of_ne hs.1 (fun h => by rw [h, hzero] at hneg; exact hneg.false),
      lt_of_le_of_ne hs.2 (fun h => by rw [← h, hzero] at hpos; exact hpos.false)⟩
  refine ⟨s, hs', hzero, ?_, ?_⟩
  · rw [le_div_iff₀ hσ]
    rcases le_total τ s with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [slope_lower h hl hs.2 hder hslope, (abs_le.mp hε).1]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [slope_lower h hs.1 hu hder hslope, (abs_le.mp hε).2]
  · intro y hy hyz
    rcases lt_trichotomy y s with h | h | h
    · linarith [slope_lower h.le hy.1 hs.2 hder hslope, mul_pos hσ (sub_pos.mpr h)]
    · exact h
    · linarith [slope_lower h.le hs.1 hy.2 hder hslope, mul_pos hσ (sub_pos.mpr h)]

/-- A uniform positive velocity on the ideal arc survives the comparison
and fixes the sign of the omitted coordinate at the crossing. -/
theorem projected_crossing {A : Finset ι} (k : A) {ν v τ r ε : ℝ}
    {g : ℝ → State ↥A} (hν : 0 < ν) (hρ : ν ≤ ρ k.val) (hv : 0 < v)
    (hr : 0 ≤ r) (hclose : ε ≤ v / 2) (hsmall : ε < ν * (v / 2) * r)
    (hg : (g τ).1 k = 0)
    (hm : ∀ s ∈ Icc (τ-r) (τ+r), v ≤ (g s).2 k)
    (hcomp : ∀ s ∈ Icc (τ-r) (τ+r), ‖restrict A (flow b ρ z s) - g s‖ ≤ ε) :
    ∃ s ∈ Ioo (τ-r) (τ+r), (flow b ρ z s).1 k.val = 0 ∧
      v / 2 ≤ (flow b ρ z s).2 k.val ∧ |s - τ| ≤ ε / (ν * (v / 2)) ∧
      ∀ y ∈ Icc (τ-r) (τ+r), (flow b ρ z y).1 k.val = 0 → y = s := by
  have hvel (s) (hs : s ∈ Icc (τ-r) (τ+r)) : v / 2 ≤ (flow b ρ z s).2 k.val := by
    have he : |(flow b ρ z s).2 k.val - (g s).2 k| ≤ ε :=
      (coords_le (restrict A (flow b ρ z s) - g s) k).2.trans (hcomp s hs)
    linarith [(abs_le.mp he).1, hm s hs]
  have ht : τ ∈ Icc (τ-r) (τ+r) := ⟨sub_le_self _ hr, le_add_of_nonneg_right hr⟩
  have hpos : |(flow b ρ z τ).1 k.val| ≤ ε := by
    have he : |(flow b ρ z τ).1 k.val - (g τ).1 k| ≤ ε :=
      (coords_le (restrict A (flow b ρ z τ) - g τ) k).1.trans (hcomp τ ht)
    rwa [hg, sub_zero] at he
  obtain ⟨s, hs, hz, hst, hu⟩ := crossing_window
    (x := fun t => (flow b ρ z t).1 k.val)
    (x' := fun t => ρ k.val * (flow b ρ z t).2 k.val)
    (show 0 < ν * (v / 2) by positivity) hpos hsmall
    (fun t _ => (hasDerivAt_field_iff.mp (hasDerivAt_flow b ρ z t)).1 _)
    (fun t ht => mul_le_mul hρ (hvel t ht) (by positivity) (hν.le.trans hρ))
  exact ⟨s, hs, hz, hvel _ (Ioo_subset_Icc_self hs), hst, hu⟩

/-- Two-sided short-time displacement control for an output in any normed space. -/
theorem time_error {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {s L : ℝ} (hd : ∀ u, HasDerivAt f (g u) u)
    (hle : ∀ u ∈ Icc 0 D, ‖g u‖ ≤ L) (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D) :
    ‖f t - f s‖ ≤ L * |t - s| := by
  have aux (u v : ℝ) (hu : u ∈ Icc 0 D) (hv : v ∈ Icc 0 D) (huv : u ≤ v) :
      ‖f v - f u‖ ≤ L * (v - u) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => hle y ⟨hu.1.trans hy.1, hy.2.le.trans hv.2⟩) v (right_mem_Icc.mpr huv)
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux _ _ hs ht h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux _ _ ht hs h

/-- The time-change estimate uses the frequencies of the active labels only.
A passive label may be arbitrarily fast. -/
theorem restricted_time_error {β s : ℝ} {A : Finset ι}
    (hb : 0 ≤ b) (hbβ : b ≤ β) (he : energy b z ≤ E)
    (hH : 0 ≤ H) (hρ : ∀ i ∈ A, |ρ i| ≤ H)
    (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D) :
    ‖restrict A (flow b ρ z t) - restrict A (flow b ρ z s)‖ ≤
      H * (β + E + 1) * (E + 2) * |t - s| := by
  have hβ := hb.trans hbβ
  have hE := (energy_nonneg hb z).trans he
  apply time_error (restrict_deriv A b ρ z) _ hs ht
  intro u _
  have heu : energy b (flow b ρ z u) ≤ E := by rwa [energy_flow]
  have hc : coeff b (flow b ρ z u) ≤ β + E + 1 :=
    (coeff_upper hb heu).trans (by linarith)
  have hn := norm_energy_bound hb heu
  apply state_le (by positivity)
  intro i
  obtain ⟨hx, hv⟩ := coords_le (flow b ρ z u) i.val
  constructor
  · change |ρ i.val * (flow b ρ z u).2 i.val| ≤ _
    rw [abs_mul]
    have hbound := (hρ i.val i.property).trans
      (le_mul_of_one_le_right hH (show 1 ≤ β + E + 1 by linarith))
    exact mul_le_mul hbound (hv.trans hn) (abs_nonneg _) (by positivity)
  · change |-ρ i.val * coeff b (flow b ρ z u) * (flow b ρ z u).1 i.val| ≤ _
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (hb.trans (coeff_lower b _))]
    exact mul_le_mul (mul_le_mul (hρ i.val i.property) hc
      (hb.trans (coeff_lower b _)) hH) (hx.trans hn) (abs_nonneg _) (by positivity)

def stopFactor (β E H D R₀ ν v : ℝ) : ℝ :=
  (1 + H * (β + E + 1) * (E + 2) / (ν * (v / 2))) * activeFactor β E H D R₀

/-- Passage from a shared-time comparison to the actual section map.
The time, internal coordinates and endpoint coefficient each have a bound
linear in `ε`. This applies both to the ideal arc starting at the same trial
coordinates and to the reference arc at the larger comparison scale. -/
theorem active_stop [DecidableEq ι] {A : Finset ι} {β B ε R₀ ν v τ r : ℝ}
    {η : ↥A → ℝ} {w : State ↥A} (hA : A.card ≤ 3)
    (hB : 0 ≤ B) (hb : B ≤ β) (hE : energy (β - B) z ≤ E) (he : energy β w ≤ E)
    (hH : 0 ≤ H) (hρ : ∀ i ∈ A, |ρ i| ≤ H) (hε : 0 ≤ ε)
    (hρη : ∀ i : A, |ρ i.val - η i| ≤ ε)
    (hfreeze : ∀ s ∈ Icc 0 D, |(∑ i ∈ Aᶜ, (flow (β - B) ρ z s).1 i ^ 2) - B| ≤ ε)
    (h0 : ‖restrict A z - w‖ ≤ R₀ * ε)
    (k : A) (hν : 0 < ν) (hνρ : ν ≤ ρ k.val) (hv : 0 < v)
    (hr : 0 ≤ r) (hwin : Icc (τ-r) (τ+r) ⊆ Icc 0 D)
    (hclose : activeFactor β E H D R₀ * ε ≤ v / 2)
    (hsmall : activeFactor β E H D R₀ * ε < ν * (v / 2) * r)
    (hg : (flow β η w τ).1 k = 0)
    (hm : ∀ s ∈ Icc (τ-r) (τ+r), v ≤ (flow β η w s).2 k) :
    ∃ s ∈ Ioo (τ-r) (τ+r),
      (flow (β - B) ρ z s).1 k.val = 0 ∧ v / 2 ≤ (flow (β - B) ρ z s).2 k.val ∧
      |s - τ| ≤ activeFactor β E H D R₀ * ε / (ν * (v / 2)) ∧
      ‖restrict A (flow (β - B) ρ z s) - flow β η w τ‖ ≤ stopFactor β E H D R₀ ν v * ε ∧
      |coeff (β - B) (flow (β - B) ρ z s) - coeff β (flow β η w τ)| ≤
        (6 * (E + 2) * stopFactor β E H D R₀ ν v + 1) * ε ∧
      (∀ t ∈ Icc 0 D, |coeff (β - B) (flow (β - B) ρ z t) - coeff β (flow β η w t)| ≤
        (6 * (E + 2) * activeFactor β E H D R₀ + 1) * ε) ∧
      ∀ y ∈ Icc (τ-r) (τ+r), (flow (β - B) ρ z y).1 k.val = 0 → y = s := by
  have hb' := sub_nonneg.mpr hb
  have hβ := hB.trans hb
  have hE' := (energy_nonneg hβ w).trans he
  have hτ : τ ∈ Icc 0 D := hwin ⟨sub_le_self _ hr, le_add_of_nonneg_right hr⟩
  have hcmp (t : ℝ) (ht : t ∈ Icc 0 D) :=
    active_comparison hA hB hb hE he hH hρ hε hρη hfreeze h0 ht
  obtain ⟨s, hs, hz, hvel, hst, hu⟩ :=
    projected_crossing (b := β - B) (z := z) (g := flow β η w)
      k hν hνρ hv hr hclose hsmall hg hm (fun t ht => (hcmp t (hwin ht)).1)
  have hsd := hwin (Ioo_subset_Icc_self hs)
  have hchange := restricted_time_error hb' (sub_le_self β hB) hE hH hρ hτ hsd
  have hstop : ‖restrict A (flow (β - B) ρ z s) - flow β η w τ‖ ≤
      stopFactor β E H D R₀ ν v * ε := by
    have htime := hchange.trans (mul_le_mul_of_nonneg_left hst (by positivity))
    have htri := dist_triangle (restrict A (flow (β - B) ρ z s))
      (restrict A (flow (β - B) ρ z τ)) (flow β η w τ)
    simp only [dist_eq_norm] at htri
    refine (htri.trans (add_le_add htime (hcmp τ hτ).1)).trans_eq ?_
    unfold stopFactor
    ring
  refine ⟨s, hs, hz, hvel, hst, hstop, ?_, fun t ht => (hcmp t ht).2, hu⟩
  have hn₁ := (restrict_norm A (flow (β - B) ρ z s)).trans (norm_energy_bound hb'
    (show energy (β - B) (flow (β - B) ρ z s) ≤ E by rwa [energy_flow]))
  have hn₂ := norm_energy_bound hβ (show energy β (flow β η w τ) ≤ E by rwa [energy_flow])
  have hlip := coeff_lipschitz β hn₁ hn₂
  rw [Fintype.card_coe] at hlip
  have hA' : (A.card : ℝ) ≤ 3 := by exact_mod_cast hA
  have hfac : (A.card : ℝ) * (2 * (E + 2)) ≤ 6 * (E + 2) := by
    linarith [mul_le_mul_of_nonneg_right hA' (show 0 ≤ E + 2 by positivity)]
  rw [restrict_coeff A β B (flow (β - B) ρ z s), add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add
    (hlip.trans (mul_le_mul hfac hstop (norm_nonneg _) (by positivity)))
    (hfreeze s hsd)).trans_eq ?_)
  ring

/-! ## The omitted coordinate and the energy offset -/

section Restoration

open Finset
variable [DecidableEq ι] {A : Finset ι} {β B G ε m : ℝ}

theorem erase_split (r : A) (p : ι → ℝ) :
    (∑ i ∈ univ.erase r.val, p i) =
      (∑ i ∈ (univ : Finset ↥A).erase r, p i.val) + (∑ i ∈ Aᶜ, p i) := by
  have h₁ := Finset.sum_erase_add (univ : Finset ι) p (mem_univ r.val)
  have h₂ := Finset.sum_erase_add (univ : Finset ↥A) (fun i => p i.val) (mem_univ r)
  rw [Finset.sum_coe_sort A p] at h₂
  linarith [Finset.sum_add_sum_compl A p]

/-- The velocity radicand changes by the passive velocity error and the
difference of the two potential energies. -/
theorem margin_eq (β E B G : ℝ) (r : A) (y : Mark.Chart ι) :
    let X := ∑ i ∈ (univ : Finset ↥A).erase r, (y i.val).1 ^ 2
    let dX := (∑ i ∈ Aᶜ, (y i).1 ^ 2) - B
    let dV := (∑ i ∈ Aᶜ, (y i).2 ^ 2) - G
    Mark.margin β E B G r.val y - Mark.margin β E 0 0 r (fun i => y i.val) =
      -dV - (β + X + dX / 2) * dX := by
  unfold Mark.margin
  dsimp only
  rw [erase_split r (fun i => (y i).1 ^ 2), erase_split r (fun i => (y i).2 ^ 2)]
  ring

theorem margin_bound (r : A) (y : Mark.Chart ι) (hβ : 0 ≤ β)
    (hm : 0 ≤ Mark.margin β E 0 0 r (fun i => y i.val))
    (hε : ε ≤ 1)
    (hx : |(∑ i ∈ Aᶜ, (y i).1 ^ 2) - B| ≤ ε)
    (hv : |(∑ i ∈ Aᶜ, (y i).2 ^ 2) - G| ≤ ε) :
    |Mark.margin β E B G r.val y - Mark.margin β E 0 0 r (fun i => y i.val)| ≤
      (β + E + 3) * ε := by
  let X := ∑ i ∈ (univ : Finset ↥A).erase r, (y i.val).1 ^ 2
  let V := ∑ i ∈ (univ : Finset ↥A).erase r, (y i.val).2 ^ 2
  let dX := (∑ i ∈ Aᶜ, (y i).1 ^ 2) - B
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change 0 ≤ E + 0 - V - β * (X - 0) - (X - 0) ^ 2 / 2 at hm
  have hX' : X ≤ E + 1 := by
    linarith [mul_nonneg hβ hX, sq_nonneg (X - 1)]
  have hterm : |β + X + dX / 2| ≤ β + E + 2 := by
    change |dX| ≤ ε at hx
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hx]
  have hb := mul_le_mul hterm hx (abs_nonneg _) ((abs_nonneg _).trans hterm)
  rw [margin_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul]
  exact (add_le_add hv hb).trans_eq (by ring)


theorem restored_energy {r : ι} {y : Mark.Chart ι}
    (hm : 0 ≤ Mark.margin β E B G r y) :
    energy (β - B) (Mark.restore β E B G r y) = E + G + β * B - B ^ 2 / 2 := by
  rw [Gluing.energy_shift, Gluing.restore_energy hm]

theorem ideal_energy {r : ι} {y : Mark.Chart ι}
    (hm : 0 ≤ Mark.margin β E 0 0 r y) :
    energy β (Mark.restore β E 0 0 r y) = E := by simpa using restored_energy hm

/-- Recovering the omitted pair changes the active initial state by a constant
times the error in the frozen sums. The lower bound `m` is taken from the
ideal energy chart. -/
theorem restore_bound (r : A) (y : Mark.Chart ι) (hβ : 0 ≤ β) (hm : 0 < m)
    (hmargin : m ^ 2 ≤ Mark.margin β E 0 0 r (fun i => y i.val))
    (hε : ε ≤ 1) (hsmall : (β + E + 3) * ε ≤ m ^ 2 / 2)
    (hx : |(∑ i ∈ Aᶜ, (y i).1 ^ 2) - B| ≤ ε)
    (hv : |(∑ i ∈ Aᶜ, (y i).2 ^ 2) - G| ≤ ε) :
    0 < Mark.margin β E B G r.val y ∧
    m / 2 < (Mark.restore β E B G r.val y).2 r.val ∧
    ‖restrict A (Mark.restore β E B G r.val y) - Mark.restore β E 0 0 r (fun i => y i.val)‖ ≤
      (β + E + 3) / m * ε := by
  have h₁ := margin_bound r y hβ ((sq_nonneg _).trans hmargin) hε hx hv
  obtain ⟨h₂, h₃⟩ := Mark.velocity_perturbation hm hmargin hsmall h₁
  have h₄ := (Real.sqrt_pos.mp ((half_pos hm).trans h₂))
  rw [mul_div_right_comm] at h₃
  have h₅ := (abs_nonneg _).trans h₃
  refine ⟨h₄, by simpa [Mark.restore] using h₂, state_le h₅ ?_⟩
  intro i
  by_cases hi : i = r
  · subst i
    simpa [restrict, Mark.restore, h₅] using And.intro h₅ h₃
  simp [restrict, Mark.restore, hi, h₅]

/-- Uniform energy ceiling at fixed `β,E` for all sufficiently small trial offsets. -/
def ceiling (β E : ℝ) : ℝ := E + 1 + β ^ 2

theorem restored_energy_le {r : ι} {y : Mark.Chart ι}
    (hB : 0 ≤ B) (hb : B ≤ β) (hG : G ≤ 1)
    (hm : 0 ≤ Mark.margin β E B G r y) :
    energy (β - B) (Mark.restore β E B G r y) ≤ ceiling β E := by
  rw [restored_energy hm, ceiling]
  nlinarith [mul_le_mul_of_nonneg_left hb (hB.trans hb), sq_nonneg B]

/-- Quantitative short-arc lemma starting with the trial chart rather than
a recovered state. The two frozen scalar errors are used to recover the
missing positive velocity. The only frozen estimate then needed along the
arc is for the position sum. -/
theorem restored_stop {ν v τ r : ℝ} {η : ↥A → ℝ} (p k : A)
    (y : Mark.Chart ι) (hA : A.card ≤ 3)
    (hB : 0 ≤ B) (hb : B ≤ β) (hG : G ≤ 1)
    (hH : 0 ≤ H) (hρ : ∀ i ∈ A, |ρ i| ≤ H)
    (hρη : ∀ i : A, |ρ i.val - η i| ≤ ε)
    (hm : 0 < m) (hmargin : m ^ 2 ≤ Mark.margin β E 0 0 p (fun i => y i.val))
    (hε : ε ≤ 1) (hsmall : (β + E + 3) * ε ≤ m ^ 2 / 2)
    (hx : |(∑ i ∈ Aᶜ, (y i).1 ^ 2) - B| ≤ ε)
    (hv : |(∑ i ∈ Aᶜ, (y i).2 ^ 2) - G| ≤ ε)
    (hfreeze : ∀ s ∈ Icc 0 D, |(∑ i ∈ Aᶜ,
      (flow (β - B) ρ (Mark.restore β E B G p.val y) s).1 i ^ 2) - B| ≤ ε)
    (hν : 0 < ν) (hνρ : ν ≤ ρ k.val) (hv₀ : 0 < v)
    (hr : 0 ≤ r) (hwin : Icc (τ-r) (τ+r) ⊆ Icc 0 D)
    (hclose : activeFactor β (ceiling β E) H D ((β + E + 3) / m) * ε ≤ v / 2)
    (hsm : activeFactor β (ceiling β E) H D ((β + E + 3) / m) * ε < ν * (v / 2) * r)
    (hg : (flow β η (Mark.restore β E 0 0 p (fun i => y i.val)) τ).1 k = 0)
    (hvel : ∀ s ∈ Icc (τ-r) (τ+r),
      v ≤ (flow β η (Mark.restore β E 0 0 p (fun i => y i.val)) s).2 k) :
    let f := flow (β - B) ρ (Mark.restore β E B G p.val y)
    let g := flow β η (Mark.restore β E 0 0 p (fun i => y i.val))
    let L := activeFactor β (ceiling β E) H D ((β + E + 3) / m)
    let Q := stopFactor β (ceiling β E) H D ((β + E + 3) / m) ν v
    0 < Mark.margin β E B G p.val y ∧
    ∃ s ∈ Ioo (τ-r) (τ+r), (f s).1 k.val = 0 ∧ v / 2 ≤ (f s).2 k.val ∧
      |s - τ| ≤ L * ε / (ν * (v / 2)) ∧ ‖restrict A (f s) - g τ‖ ≤ Q * ε ∧
      |coeff (β - B) (f s) - coeff β (g τ)| ≤ (6 * (ceiling β E + 2) * Q + 1) * ε ∧
      (∀ t ∈ Icc 0 D, |coeff (β - B) (f t) - coeff β (g t)| ≤
        (6 * (ceiling β E + 2) * L + 1) * ε) ∧
      ∀ u ∈ Icc (τ-r) (τ+r), (f u).1 k.val = 0 → u = s := by
  obtain ⟨hm', _, hstart⟩ := restore_bound p y (hB.trans hb) hm hmargin hε hsmall hx hv
  have he := restored_energy_le hB hb hG hm'.le
  have he' := (ideal_energy ((sq_nonneg m).trans hmargin)).le.trans
    (show E ≤ ceiling β E by unfold ceiling; linarith [sq_nonneg β])
  exact ⟨hm', active_stop hA hB hb he he' hH hρ ((abs_nonneg _).trans hx) hρη hfreeze
    hstart k hν hνρ hv₀ hr hwin hclose hsm hg hvel⟩

end Restoration

end Kirchhoff.Cascade.ShortArcs
