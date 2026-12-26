module

public import Damping.EnergyLifetime
public import Damping.UniquenessNormalize

@[expose] public section

/-!
# Retention and the endpoint loss in physical variables

Any uniform bound on the energy drop passes to the improper endpoint.
The normalization multiplies the entire energy, including its quartic
term, by exactly 1 / β².
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Local Damping.Energy

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ}
  {u v : ℝ → Y → H} {u₀ v₀ : Y → H} {T β E G δ : ℝ}

theorem scaled_total (hβ : 0 < β) (ν : Measure Y) (ω : Y → ℝ) (p q : Y → H) :
    total ν ω (fun s => 1+s) (fun y => (Real.sqrt β)⁻¹ • p y) (fun y => β⁻¹ • q y) =
      total ν ω (fun s => β+s) p q / β ^ 2 := by
  have hvel : (∫ y, ‖β⁻¹ • q y‖ ^ 2 ∂ν) = (β⁻¹ ^ 2) * ∫ y, ‖q y‖ ^ 2 ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
  simp only [total, potential_affine, scaled_strain, hvel, inv_pow, Real.sq_sqrt hβ.le]
  field_simp

theorem loss_of_retention
    (h : IsSolution ν ω g (fun s => β+s) (Ico 0 T) 0 u₀ v₀ u v)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y)
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y)) (hβ : 0 < β)
    (hE : total ν ω (fun s => β+s) u₀ v₀ = E)
    (hret : ∀ t ∈ Ico 0 T, E - δ ≤ total ν ω (fun s => β+s) (u t) (v t)) :
    let P := fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν
    (∀ t ∈ Ico 0 T, 4 * (∫ r in (0 : ℝ)..t, P r) ≤ δ) ∧
    IntegrableOn P (Ico 0 T) ∧ 4 * (∫ r in Ico 0 T, P r) ≤ δ ∧
    Tendsto (fun t => total ν ω (fun s => β+s) (u t) (v t)) (𝓝[<] T)
      (𝓝 (E - 4 * (∫ r in Ico 0 T, P r))) := by
  have hm : ContinuousOn (fun s => β+s) (Ici 0) :=
    (continuous_const.add continuous_id).continuousOn
  obtain ⟨hi,hl⟩ := tendsto_total_left hω₀ hω hg₀ hg hG hgG hm hβ
    (fun _ hs => le_add_of_nonneg_right hs) h
  rw [hE] at hl
  refine ⟨?_, hi, ?_, hl⟩
  · intro t ht
    have he := balance h ordConnected_Ico hω₀ hω hg₀ hg hG hgG hm h.start ht ht.1
    rw [total_initial h, hE] at he
    linarith only [he, hret t ht]
  · have hb := ge_of_tendsto hl ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T from
      Ico_mem_nhdsLT h.start.2).mono hret)
    linarith only [hb]

theorem physical_retention
    (h : IsSolution ν ω (fun y => Real.sqrt β * g y) (fun s => β+s)
      (Ico 0 T) 0 u₀ v₀ u v)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y)
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y)) (hβ : 0 < β)
    (hE : total ν ω (fun s => β+s) u₀ v₀ = E)
    (hret : ∀ t ∈ Ico 0 T, E - δ ≤ total ν ω (fun s => β+s) (u t) (v t)) :
    let b := Real.sqrt β
    let U := fun t y => b⁻¹ • u (t / b) y
    let V := fun t y => β⁻¹ • v (t / b) y
    let P := fun r => ∫ y, g y * ‖V r y‖ ^ 2 ∂ν
    (∀ t ∈ Ico 0 (b*T), 4 * (∫ r in (0 : ℝ)..t, P r) ≤ δ / β ^ 2) ∧
    IntegrableOn P (Ico 0 (b*T)) ∧ 4 * (∫ r in Ico 0 (b*T), P r) ≤ δ / β ^ 2 ∧
    Tendsto (fun t => total ν ω (fun s => 1+s) (U t) (V t)) (𝓝[<] (b*T))
      (𝓝 (E / β ^ 2 - 4 * (∫ r in Ico 0 (b*T), P r))) := by
  have hs := h.normalization hβ hω hω₀
  refine loss_of_retention (δ := δ / β ^ 2) (E := E / β ^ 2)
    hs hω hω₀ hg hg₀ hG hgG zero_lt_one ?_ ?_
  · rw [scaled_total hβ, hE]
  · intro t ht
    have hb := Real.sqrt_pos.mpr hβ
    have ht' : t / Real.sqrt β ∈ Ico 0 T :=
      ⟨div_nonneg ht.1 hb.le, (div_lt_iff₀' hb).mpr ht.2⟩
    rw [← sub_div, scaled_total hβ]
    exact div_le_div_of_nonneg_right (hret _ ht') (sq_nonneg _)

end Damping.SpectralTail
