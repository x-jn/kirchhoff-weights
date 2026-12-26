module

public import Damping.OsgoodRunning
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Splitting the first spectral moment -/
noncomputable section
open Set MeasureTheory
namespace Damping.Split
variable {η a t y c k x ω g e n n₀ r : ℝ}

theorem tail_exponent {φ γ : ℝ → ℝ}
    (hφ : MonotoneOn φ (Ici 1)) (hγ : MonotoneOn γ (Ici 1))
    (hφ₁ : 0 ≤ φ 1) (hγ₁ : 0 ≤ γ 1) (hx : 1 ≤ x) (hw : x ≤ ω)
    (hdom : γ ω ≤ g) (hg : η ≤ g)
    (ha : 0 < a) (hat : a ≤ t) (hc : 0 < c) (hk : 0 < k)
    (hcut : y ≤ min 1 (k*a) / c * ((φ x + γ x) - (φ 1 + γ 1))) :
    c*y - k*g*t ≤ φ ω - k*η*(t-a) := by
  have hp := hφ (mem_Ici.mpr le_rfl) hx hx
  have hd := hγ (mem_Ici.mpr le_rfl) hx hx
  have h₁ : min 1 (k*a) * φ x ≤ φ ω :=
    (mul_le_of_le_one_left (hφ₁.trans hp) (min_le_left _ _)).trans (hφ hx (hx.trans hw) hw)
  have h₂ : min 1 (k*a) * γ x ≤ k*a*g :=
    mul_le_mul (min_le_right _ _) ((hγ hx (hx.trans hw) hw).trans hdom)
      (hγ₁.trans hd) (mul_pos hk ha).le
  have h₃ := mul_nonneg (show 0 ≤ min 1 (k*a) by positivity) (add_nonneg hφ₁ hγ₁)
  have h₄ := mul_nonneg hk.le (mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hat))
  have h₅ := mul_le_mul_of_nonneg_left hcut hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

/-- Both the finite horizon and the positive spectral gap estimates. -/
theorem pointwise {d f : ℝ}
    (hn₀ : 0 < n₀) (hn : n₀ ≤ n) (hη : 0 ≤ η)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hf : 0 ≤ f) (hr : 0 ≤ r)
    (hmode : r = 1 ∨ (1 ≤ ω ∧ 0 < η ∧ η ≤ g))
    (hmid : 1 ≤ ω → ω ≤ x → ω ≤ n * (1 + g))
    (hdiss : 1 ≤ ω → d = g * e)
    (hhi : x < ω → ω * e ≤ 3 * r * f) :
    ω * e ≤ n * ((1 + n₀⁻¹) * r * e + (1 + η⁻¹) * d) + 3 * r * f := by
  have hn' := hn₀.trans_le hn
  rcases lt_or_ge x ω with h | h
  · exact (hhi h).trans (le_add_of_nonneg_left (by positivity))
  apply le_add_of_le_of_nonneg _ (by positivity)
  rcases hmode with rfl | ⟨hω, hp, hfloor⟩
  · rw [mul_one]
    rcases lt_or_ge ω 1 with hlo | hhi'
    · have hne : 1 ≤ n*n₀⁻¹ := by rwa [← div_eq_mul_inv, one_le_div hn₀]
      have hbound : ω ≤ n * (1 + n₀⁻¹) := by linarith only [hne,hlo,hn']
      exact (mul_le_mul_of_nonneg_right hbound he).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) hn'.le)
    · have hde := hdiss hhi'
      apply (mul_le_mul_of_nonneg_right (hmid hhi' h) he).trans
      rw [mul_assoc, add_mul, one_mul, ← hde]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_left he (le_add_of_nonneg_right (by positivity)))
        (le_mul_of_one_le_left hd (le_add_of_nonneg_right (by positivity)))) hn'.le
  · apply (mul_le_mul_of_nonneg_right (hmid hω h) he).trans
    rw [mul_assoc, add_mul, one_mul, hdiss hω]
    apply mul_le_mul_of_nonneg_left _ hn'.le
    have hde : e ≤ η⁻¹ * (g * e) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left he ((one_le_inv_mul₀ hp).mpr hfloor)
    have hz : 0 ≤ (1 + n₀⁻¹)*r*e := by positivity
    linarith only [hde,hz]


variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {w G E E₀ : Y → ℝ} {φ γ : ℝ → ℝ}

/-- First moment through the initial weighted tail and the actual
dissipation. This is an inequality of finite Bochner integrals. -/
theorem first_moment (hw : Measurable w)
    (hg : ∀ z, 0 ≤ G z)
    (he : ∀ z, 0 ≤ E z) (he₀ : ∀ z, 0 ≤ E₀ z)
    (hint : Integrable E ν) (hm : Integrable (fun z => w z * E z) ν)
    (hd : IntegrableOn (fun z => G z * E z) {z | 1 ≤ w z} ν)
    (hf : IntegrableOn (fun z => w z * Real.exp (φ (w z)) * E₀ z) {z | 1 ≤ w z} ν)
    (hφ : MonotoneOn φ (Ici 1)) (hγ : MonotoneOn γ (Ici 1))
    (hφ₁ : 0 ≤ φ 1) (hγ₀ : ∀ l ≥ 1, 0 ≤ γ l)
    (hdom : ∀ z, 1 ≤ w z → γ (w z) ≤ G z)
    (ha : 0 < a) (hat : a ≤ t) (hc : 0 < c) (hk : 0 < k)
    (hη : 0 ≤ η) (hgap : η = 0 ∨ ∀ᵐ z ∂ν, 1 ≤ w z ∧ η ≤ G z)
    (hone : ∀ᵐ z ∂ν, 1 ≤ w z → E z ≤ 3 * E₀ z * Real.exp (c*y - k*G z*t))
    (hx : 1 ≤ x)
    (hcut : y ≤ min 1 (k*a) / c * ((φ x + γ x) - (φ 1 + γ 1))) :
    let N := Osgood.running γ
    let R := Real.exp (-(k*η) * (t-a))
    (∫ z, w z * E z ∂ν) ≤
      N x * ((1 + (N 1)⁻¹) * R * (∫ z, E z ∂ν) +
        (1 + η⁻¹) * (∫ z in {z | 1 ≤ w z}, G z * E z ∂ν)) +
      3 * R * (∫ z in {z | 1 ≤ w z}, w z * Real.exp (φ (w z)) * E₀ z ∂ν) := by
  intro N R
  let S := {z | 1 ≤ w z}
  let d := S.indicator (fun z => G z * E z)
  let f := S.indicator (fun z => w z * Real.exp (φ (w z)) * E₀ z)
  have hS : MeasurableSet S := hw measurableSet_Ici
  have hd' : Integrable d ν := (integrable_indicator_iff hS).mpr hd
  have hf' : Integrable f ν := (integrable_indicator_iff hS).mpr hf
  have hR : 0 < R := Real.exp_pos _
  have hn₁ : 0 < N 1 := Osgood.running_pos hγ₀ le_rfl
  have hnx : N 1 ≤ N x := Osgood.running_mono hγ₀ (mem_Ici.mpr le_rfl) hx hx
  have hfloor : ∀ᵐ z ∂ν, η ≤ G z ∧ (R = 1 ∨ (1 ≤ w z ∧ 0 < η ∧ η ≤ G z)) := by
    rcases hη.eq_or_lt with heq | hp
    · subst η
      exact Filter.Eventually.of_forall fun z => ⟨hg z, Or.inl (by simp [R])⟩
    · filter_upwards [hgap.resolve_left hp.ne'] with z hz
      exact ⟨hz.2, Or.inr ⟨hz.1,hp,hz.2⟩⟩
  have bound : ∀ᵐ z ∂ν, w z * E z ≤
      N x * ((1 + (N 1)⁻¹) * R * E z + (1 + η⁻¹) * d z) + 3 * R * f z := by
    filter_upwards [hfloor, hone] with z hz hz'
    have hd₀ : 0 ≤ d z := Set.indicator_nonneg (fun u _ => mul_nonneg (hg u) (he u)) z
    have hf₀ : 0 ≤ f z := Set.indicator_nonneg (fun u hu =>
      mul_nonneg (mul_nonneg (zero_le_one.trans hu) (Real.exp_pos _).le) (he₀ u)) z
    apply pointwise (x := x) hn₁ hnx hη (he z) hd₀ hf₀ hR.le hz.2
    · intro h hwx
      have hratio := Osgood.ratio_le_running hγ₀ h hwx
      exact ((div_le_iff₀ (by linarith [hγ₀ _ h] : 0 < 1 + γ (w z))).mp hratio).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (hdom z h) _) (hn₁.le.trans hnx))
    · intro h
      exact Set.indicator_of_mem (show z ∈ S from h) _
    intro hwx
    have h := hx.trans hwx.le
    rw [show f z = w z * Real.exp (φ (w z)) * E₀ z from Set.indicator_of_mem
      (show z ∈ S from h) _]
    have hex := tail_exponent hφ hγ hφ₁ (hγ₀ _ le_rfl) hx hwx.le (hdom z h)
      hz.1 ha hat hc hk hcut
    have h₀ := zero_le_one.trans h
    have h₁ := mul_le_mul_of_nonneg_left (hz' h) h₀
    apply h₁.trans
    calc
      _ ≤ w z * (3 * E₀ z * Real.exp (φ (w z) - k*η*(t-a))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
          (mul_nonneg (by norm_num) (he₀ z))) h₀
      _ = _ := by unfold R; rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
  have A := hint.const_mul ((1 + (N 1)⁻¹) * R)
  have B := hd'.const_mul (1 + η⁻¹)
  have C := (A.add B).const_mul (N x)
  have D := hf'.const_mul (3 * R)
  have h := integral_mono_ae hm (C.add D) bound
  rw [integral_add' C D, integral_const_mul, integral_add' A B, integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  unfold d f at h
  rwa [integral_indicator hS, integral_indicator hS] at h

end Damping.Split
