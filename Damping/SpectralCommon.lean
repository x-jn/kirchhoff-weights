module

public import Damping.SpectralCommonGraph
public import Damping.SpectralCommonLimit
public import Damping.SpectralRetained

@[expose] public section

/-!
# Joint spectral support of the physical solution

Every Borel carrier of the initial displacement and velocity also
carries all their spectral multipliers, at every time. No bounded
carrier is possible. The assertions are intrinsic to the operator.
-/

noncomputable section
namespace Damping.Spectral.CommonOutcome

open MeasureTheory Set Filter
open Kirchhoff.Weights
open scoped Topology

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {hA : IsSelfAdjoint A} {hn : Nonnegative A}
    {T ε : ℝ} {P Q L D : ℝ → H}

variable (h : CommonOutcome hA hn γ φ ε T P Q L D)
include h

theorem multiplier_support {B : Set ℝ} (hB : MeasurableSet B)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    let π := frequencyProjection hA (nonnegative_iff.mp hn) hB
    π (P 0) = P 0 → π (Q 0) = Q 0 →
      ∀ {x z : H} {f : ℝ → ℝ}, (x = P t ∨ x = Q t) →
        HasFrequencyValue hA (nonnegative_iff.mp hn) f x z → π z = z := by
  intro π hp hq x z f hx hz
  have h' := (h.support_iff hB ht).mpr ⟨hp,hq⟩
  have hf : π x = x := hx.elim (fun e => e.symm ▸ h'.1) (fun e => e.symm ▸ h'.2)
  obtain ⟨_,_,_,_,he,_⟩ := h.model
  have hU := he.representation
  unfold π at hf ⊢
  rw [frequencyProjection_eq_model hA (nonnegative_iff.mp hn) hU,
    fixed_iff_zero_off hU.1 hB] at hf ⊢
  filter_upwards [hf,hz.multiplies hU] with y hy hy' hny
  rw [hy',hy hny,smul_zero]

omit h in
private theorem capped {B : ℝ} {x z : H} {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ}
    (hU : Represents A U ξ)
    (hp : frequencyProjection hA (nonnegative_iff.mp hn)
      (show MeasurableSet (Iic B) from measurableSet_Iic) x = x)
    (hz : Multiplies U ξ x z) : ‖z‖ ≤ B * ‖x‖ := by
  rw [frequencyProjection_eq_model hA (nonnegative_iff.mp hn) hU,
    fixed_iff_zero_off hU.1 measurableSet_Iic] at hp
  rw [← U.norm_map z,← U.norm_map x]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hp,hz] with y hy hz'
  by_cases hy' : ξ y ∈ Iic B
  · rw [hz',norm_smul,Real.norm_eq_abs,abs_of_nonneg (hU.2.1 y)]
    exact mul_le_mul_of_nonneg_right (mem_Iic.mp hy') (norm_nonneg _)
  simp [hz',hy hy']

private theorem cap_impossible (B : ℝ) :
    let π := frequencyProjection hA (nonnegative_iff.mp hn)
      (show MeasurableSet (Iic B) from measurableSet_Iic)
    ¬ (π (P 0) = P 0 ∧ π (Q 0) = Q 0) := by
  rintro π ⟨hp,hq⟩
  obtain ⟨s,_,_,U,hm,hb⟩ := h.model
  obtain ⟨X,V,hxv,hl⟩ := hb.2.2 (1/2) (by norm_num)
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT h.intrinsic.1
  obtain ⟨t,ht,hlarge⟩ := (hev.and
    (hl.eventually (eventually_gt_atTop (B^2 * physicalEnergy L Q 0)))).exists
  have hL := (h.multipliers hm.representation ht).1
  have hL' : π (L t) = L t :=
    h.multiplier_support measurableSet_Iic ht hp hq (Or.inl rfl)
      (show HasFrequencyValue hA (nonnegative_iff.mp hn) (fun w => w ^ (2*(1/2:ℝ))) _ _ from h.strain t ht)
  have hQ : π (Q t) = Q t := ((h.support_iff measurableSet_Iic ht).mpr ⟨hp,hq⟩).2
  obtain ⟨hx,hv⟩ := hxv t ht
  have hx' : Multiplies U (grid s) (L t) (X t) := by
    filter_upwards [hL,hx] with y hy hz
    rw [hy,hz,show (2:ℝ)*(1/2+1/2) = 2 by norm_num,Real.rpow_two,pow_two,mul_smul]
  have hv' : Multiplies U (grid s) (Q t) (V t) := by
    simpa only [show (2:ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] using hv
  have hbound := add_le_add (pow_le_pow_left₀ (norm_nonneg _)
    (capped (hn := hn) hm.representation hL' hx') 2) (pow_le_pow_left₀ (norm_nonneg _)
      (capped (hn := hn) hm.representation hQ hv') 2)
  rw [mul_pow,mul_pow,← mul_add] at hbound
  apply (not_le.mpr hlarge)
  refine hbound.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (h.balance.bounds ht).2) (sq_nonneg _))
  unfold physicalEnergy
  linarith only [sq_nonneg (‖L t‖^2)]

/-- At every time the joint spectral measure sees arbitrarily high frequencies. -/
theorem unbounded (B : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    let μ := frequencyMeasure hA (nonnegative_iff.mp hn)
    0 < (μ (P t) + μ (Q t)) (Ioi B) := by
  intro μ
  by_contra! hf
  have hzero := (h.same_null_sets measurableSet_Ioi ht).mp (le_antisymm hf bot_le)
  apply h.cap_impossible B
  have eq (x : H) :
      frequencyProjection hA (nonnegative_iff.mp hn)
        (show MeasurableSet (Iic B) from measurableSet_Iic) x = x ↔ μ x (Ioi B) = 0 := by
    rw [frequencyProjection_fixed_iff,ae_iff]
    change frequencyMeasure hA (nonnegative_iff.mp hn) x (Iic B)ᶜ = 0 ↔ _
    rw [compl_Iic]
  rw [eq,eq]
  simpa [μ] using hzero

end Damping.Spectral.CommonOutcome
