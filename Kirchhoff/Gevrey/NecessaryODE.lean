module

public import Kirchhoff.Gevrey.NecessaryIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Sharp lower bound on the integrated high energy

On a final interval where the integrated energy is positive, a power of
it has bounded derivative. Its continuous left limit at the breakdown
time is zero. Taking the endpoint limit in the mean value estimate
leaves the sharp constant after the growth coefficient decreases to
its threshold.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter
open scoped Topology

variable {X : Flow} {T s r k c : ℝ}

private theorem inverse_power_bound {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hk : 0 < k) (hg : v ≤ c * u ^ (1 + 1/k : ℝ)) :
    ‖v * (-(1/k)) * u ^ (-(1/k) - 1 : ℝ)‖ ≤ c / k := by
  have hp : 0 < u ^ (1 + 1/k : ℝ) := by positivity
  rw [show -(1 / k) - 1 = -(1 + 1 / k) by ring, Real.rpow_neg hu.le,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hv, abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  calc
    _ ≤ c * u ^ (1 + 1/k : ℝ) * (1/k) * (u ^ (1 + 1/k : ℝ))⁻¹ := by
      gcongr
    _ = _ := by field_simp

private theorem recover_integral {d u : ℝ} (hk : 0 < k) (hc : 0 < c) (hu : 0 < u)
    (hl : u ^ (-(1/k) : ℝ) ≤ c/k * d) : (k/c)^k ≤ d^k * u := by
  have hw : k/c * u ^ (-(1/k) : ℝ) ≤ d := by
    calc
      _ ≤ k/c * (c/k * d) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp
  have h := Real.rpow_le_rpow (by positivity) hw hk.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu.le,
    show -(1/k) * k = -1 by field_simp, Real.rpow_neg_one] at h
  exact (mul_inv_le_iff₀ hu).mp h

/-- The differential inequality may start at an arbitrary late time.
The constant is independent of the choice of this starting time. -/
theorem Valid.inverse_power (h : X.Valid T)
    (hk : 0 < k) (hc : 0 < c) (hf : Tendsto X.F (𝓝[<] T) atTop)
    (hg : ∀ᶠ t in 𝓝[<] T, X.M2 t ≤ c * (X.F t)^(1 + 1/k : ℝ)) :
    ∀ᶠ t in 𝓝[<] T, (k/c)^k ≤ (T-t)^k * X.F t := by
  have hs : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T ∧ 0 < X.F t ∧
      X.M2 t ≤ c * (X.F t)^(1 + 1/k : ℝ) :=
    (eventually_mem_set.mpr (Ico_mem_nhdsLT h.positive)).and
      ((hf.eventually (eventually_gt_atTop 0)).and hg)
  obtain ⟨a, ha, he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  have sub : Ioo a T ⊆ Ici 0 := fun _ ht => (he ht).1.1
  let f := fun t => (X.F t)^(-(1/k) : ℝ)
  let g := fun t => X.M2 t * (-(1/k)) * (X.F t) ^ (-(1/k) - 1 : ℝ)
  have der : ∀ y ∈ Ioo a T, HasDerivWithinAt f (g y) (Ioo a T) y :=
    fun _ hy => ((h.F_deriv (he hy).1).mono sub).rpow_const (Or.inl (he hy).2.1.ne')
  have bd : ∀ y ∈ Ioo a T, ‖g y‖ ≤ c/k :=
    fun _ hy => inverse_power_bound (he hy).2.1 (h.nonneg (he hy).1) hk (he hy).2.2
  have lim : Tendsto f (𝓝[<] T) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (one_div_pos.mpr hk)).comp hf
  have hid : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  apply recover_integral hk hc (he ht).2.1
  have hlim : ‖f t - (0:ℝ)‖ ≤ c/k * ‖t - T‖ := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub lim).norm
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hid).norm) ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with y hy
    exact (convex_Ioo a T).norm_image_sub_le_of_norm_hasDerivWithin_le der bd hy ht
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t T,
    abs_of_pos (sub_pos.mpr ht.2)] at hlim
  exact (le_abs_self (f t)).trans hlim

private theorem threshold_eq {E : ℝ} (hE : 0 < E) (hk : 0 < k) (hr : 0 < r) :
    (k / E) ^ k * (4*r) ^ (k + 1) =
      (k / (E / (4*r)^(1 + 1/k : ℝ))) ^ k := by
  rw [show k / (E / (4*r)^(1 + 1/k : ℝ)) = k/E * (4*r)^(1 + 1/k : ℝ) by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div],
    Real.mul_rpow (by positivity : 0 ≤ k / E) (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ 4 * r)]
  rw [show (1 + 1/k) * k = k + 1 by field_simp]

private theorem choose_coefficient {E b : ℝ} (hE : 0 < E) (hk : 0 < k) (hr : 0 < r)
    (hb : b < (k / E)^k * (4*r)^(k+1)) :
    ∃ c : ℝ, E / (4*r)^(1 + 1/k : ℝ) < c ∧ b < (k/c)^k := by
  let c₀ := E / (4*r)^(1 + 1/k : ℝ)
  have h₀ : 0 < c₀ := by unfold c₀; positivity
  have ht : ContinuousAt (fun c : ℝ => (k/c)^k) c₀ :=
    (continuousAt_const.div continuousAt_id h₀.ne').rpow_const (Or.inr hk.le)
  rw [threshold_eq hE hk hr] at hb
  have hs : ∀ᶠ c in 𝓝[>] c₀, c₀ < c := self_mem_nhdsWithin
  exact (hs.and (ht.continuousWithinAt.tendsto.eventually_const_lt hb)).exists

/-- Left lower limit stated by comparison against every strictly
smaller real constant. The statement covers an infinite lower limit. -/
theorem Valid.integral_threshold (h : X.Valid T) (hs : 1 < s) (hr : 0 < r) (hE : 0 < X.E)
    (hg : Tendsto X.F (𝓝[<] T) atTop ∧ ∀ c : ℝ,
      X.E / (4*r)^(1 + 1 / exponent s : ℝ) < c →
      ∀ᶠ t in 𝓝[<] T, X.M2 t ≤ c * (X.F t)^(1 + 1 / exponent s : ℝ)) :
    ∀ b : ℝ, b < threshold X.E s r → ∀ᶠ t in 𝓝[<] T, b ≤ (T-t)^exponent s * X.F t := by
  intro b hb
  have hp : 1 < power s := (one_lt_div (sub_pos.mpr hs)).mpr (by linarith)
  have hk : 0 < exponent s := by unfold exponent; linarith
  obtain ⟨c, hc, hb'⟩ := choose_coefficient hE hk hr hb
  have hc' : 0 < c := lt_trans (by positivity) hc
  filter_upwards [h.inverse_power hk hc' hg.1 (hg.2 c hc)] with t ht
  exact hb'.le.trans ht

#print axioms Valid.inverse_power
#print axioms Valid.integral_threshold

end Kirchhoff.Necessary.Flow
