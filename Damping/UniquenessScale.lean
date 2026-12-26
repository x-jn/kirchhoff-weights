module

public import Damping.UniquenessOperator

@[expose] public section

/-!
# Changing physical time and amplitude in the terminal statements

The time and the two amplitudes can be scaled separately. For the
Kirchhoff normalization they are √β, 1/√β and 1/β respectively.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Spectral

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {u v : ℝ → H} {b k d T : ℝ}

/-- Exactly the conjunction obtained in the operator terminal theorem. -/
def OperatorBlowup (F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (T : ℝ)
    (u v : ℝ → H) : Prop :=
  0 < T ∧ (∃ X : ℝ → H, (∀ t ∈ Ico 0 T, Multiplies F ω (u t) (X t)) ∧
    ∀ P Q, ¬ (Tendsto X (𝓝[<] T) (𝓝 P) ∧ Tendsto v (𝓝[<] T) (𝓝 Q))) ∧
  ∀ b : ℝ, 0 < b → ∃ U V : ℝ → H,
    (∀ t ∈ Ico 0 T, Multiplies F (fun y => (ω y) ^ (2 * (1 / 2 + b))) (u t) (U t) ∧
      Multiplies F (fun y => (ω y) ^ (2 * b)) (v t) (V t)) ∧
    Tendsto (fun t => ‖U t‖ ^ 2 + ‖V t‖ ^ 2) (𝓝[<] T) atTop

lemma scaled_time_mem (hb : 0 < b) {t : ℝ} (ht : t ∈ Ico 0 (b * T)) :
    t / b ∈ Ico 0 T :=
  ⟨div_nonneg ht.1 hb.le, (div_lt_iff₀' hb).mpr ht.2⟩

lemma scaled_time_left (hb : 0 < b) (T : ℝ) :
    Tendsto (fun t : ℝ => t / b) (𝓝[<] (b * T)) (𝓝[<] T) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun t : ℝ => t / b) := continuous_id.div_const _
    simpa only [mul_div_cancel_left₀ _ hb.ne'] using
      (h.continuousWithinAt (x := b*T) (s := Iio (b*T))).tendsto
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (div_lt_iff₀' hb).mpr ht

lemma scale_multiplier {X Z : H} (h : Multiplies F ω X Z) (k : ℝ) :
    Multiplies F ω (k • X) (k • Z) := by
  unfold Multiplies
  rw [map_smul, map_smul]
  filter_upwards [h, Lp.coeFn_smul k (F Z), Lp.coeFn_smul k (F X)] with y hy h₁ h₂
  rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, hy, smul_comm]

private theorem limit_back {X : ℝ → H} {P : H}
    (hb : 0 < b) (hk : 0 < k)
    (h : Tendsto (fun t => k • X (t / b)) (𝓝[<] (b * T)) (𝓝 P)) :
    Tendsto X (𝓝[<] T) (𝓝 (k⁻¹ • P)) := by
  have ht : Tendsto (fun t => b * t) (𝓝[<] T) (𝓝[<] (b * T)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul continuous_id).continuousWithinAt.tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_lt_mul_of_pos_left ht hb
  have hc := (h.comp ht).const_smul k⁻¹
  simpa only [Function.comp_def, mul_div_cancel_left₀ _ hb.ne', inv_smul_smul₀ hk.ne'] using hc

theorem OperatorBlowup.rescale (h : OperatorBlowup F ω T u v)
    (hb : 0 < b) (hk : 0 < k) (hd : 0 < d) :
    OperatorBlowup F ω (b * T) (fun t => k • u (t / b)) (fun t => d • v (t / b)) := by
  obtain ⟨hT,⟨X,hX,htrace⟩,hh⟩ := h
  refine ⟨mul_pos hb hT, ⟨fun t => k • X (t / b),
    fun _ ht => scale_multiplier (hX _ (scaled_time_mem hb ht)) k, ?_⟩, ?_⟩
  · rintro P Q ⟨hP,hQ⟩
    exact htrace _ _ ⟨limit_back hb hk hP, limit_back hb hd hQ⟩
  · intro q hq
    obtain ⟨U,V,hUV,hl⟩ := hh q hq
    refine ⟨fun t => k • U (t / b), fun t => d • V (t / b), ?_, ?_⟩
    · intro t ht
      have hs := hUV _ (scaled_time_mem hb ht)
      exact ⟨scale_multiplier hs.1 k, scale_multiplier hs.2 d⟩
    have hm : 0 < min (k ^ 2) (d ^ 2) := by positivity
    refine tendsto_atTop_mono ?_ ((hl.comp (scaled_time_left hb T)).const_mul_atTop hm)
    intro t
    simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg hk.le,
      Real.norm_of_nonneg hd.le, mul_pow, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

theorem OperatorBlowup.normalization {β : ℝ} (h : OperatorBlowup F ω T u v)
    (hβ : 0 < β) :
    OperatorBlowup F ω (Real.sqrt β * T)
      (fun t => (Real.sqrt β)⁻¹ • u (t / Real.sqrt β))
      (fun t => β⁻¹ • v (t / Real.sqrt β)) :=
  h.rescale (Real.sqrt_pos.mpr hβ) (inv_pos.mpr (Real.sqrt_pos.mpr hβ)) (inv_pos.mpr hβ)

end Damping.SpectralTail
