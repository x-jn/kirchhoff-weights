module

public import Damping.SpectralReadings
public import Weights.PhaseDamped

@[expose] public section

/-!
# A simultaneous shear budget for every point in every packet

The mark may depend on the label. The bound is chosen once for a
fixed waiting family. In particular the choice does not depend on the
support of a later finite trial.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Filter Set
open Kirchhoff.Cascade Kirchhoff.Unified.Stage
open Damping.Waits (freq ups short long tail)

variable {γ φ : ℝ → ℝ} {a R A L C G β : ℝ} {U S H : ℕ → ℝ} {d : Label → ℝ}

theorem tests_of_box (h : Sparse.FrequencyBox a R β A L C d γ U S H)
    (hG : max A L ≤ G) (hs : (G * total a R U H)^2 ≤ (2*1)⁻¹) (i : Label) :
    Passive.Test a R β (γ (d i)) (d i) G i.1 ∧
      freq R a i.1 ≤ G * d i ∧ 0 ≤ γ (d i) ∧ 1 + γ (d i) ≤ U i.1 := by
  have hx := h.labels i
  have hw := (h.boxes 0 0).schedule
  have hp := hx.pos hw
  have hg := zero_le_one.trans (hx.box.trans hG)
  have hl := hx.inverse.trans (mul_le_mul_of_nonneg_right hG hp.le)
  have hu := hx.upper.trans (mul_le_mul_of_nonneg_right hG
    (Waits.freq_pos hw.rpos hw.apos _).le)
  have hk := Damping.Transfer.shear_ratio_small hw hx.beta hg hp hl hx.sign hx.ceiling hs
  refine ⟨⟨hp,hu,Damping.Transfer.small_shear le_rfl hk,?_⟩,hl,hx.sign,hx.ceiling⟩
  have hx' := Damping.Transfer.shear_ratio_small hw (le_refl 1) hg hp hl hx.sign hx.ceiling hs
  rw [Real.sqrt_one,one_mul] at hx'
  have hn : 2 * (γ (d i) / d i)^2 ≤ 1 := by linarith only [hx']
  rw [mul_div_assoc,mul_pow,Real.sq_sqrt (h.boxes 0 0).beta.le,mul_left_comm]
  exact mul_le_of_le_one_right (h.boxes 0 0).beta.le hn

theorem shear_eventually {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ) (G : ℝ)
    {M : ℝ} (hM : 0 < M) :
    ∀ᶠ R in atTop, (G * total a R (𝒰 R) (ℋ R))^2 ≤ (2*M)⁻¹ := by
  have ht := (h.total_tendsto.const_mul G).pow 2
  rw [mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
  exact ht.eventually_le_const (by positivity)

namespace Narrow
variable {Y V : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
    {ω : Y → ℝ} {c r : Label → ℝ} {k : ℕ} {N : Narrow Label F ω γ c r}

theorem Readings.frequency_box (h : N.Readings φ a R A L k)
    (hd : ∀ i, d i ∈ N.windows.cell i) (hb : 0 < β) (hb' : β ≤ 1) :
    Sparse.FrequencyBox a R β A L (max β⁻¹ (A^2)) d γ
      (ups γ R a A) (short γ R a A) (long γ φ (tail γ φ) R a A k) :=
  (h d hd).2.2 _ _ hb hb'
    ((inv_mul_cancel₀ hb.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)) (le_max_right _ _)

theorem Readings.tests (h : N.Readings φ a R A L k)
    (hd : ∀ i, d i ∈ N.windows.cell i) (hb : 0 < β) (hb' : β ≤ 1)
    (hG : max A L ≤ G)
    (hs : (G * total a R (ups γ R a A) (long γ φ (tail γ φ) R a A k))^2 ≤ (2*1)⁻¹)
    (i : Label) :
    Passive.Test a R β (γ (d i)) (d i) G i.1 ∧
      freq R a i.1 ≤ G * d i ∧ 0 ≤ γ (d i) ∧ 1 + γ (d i) ≤ ups γ R a A i.1 :=
  tests_of_box (h.frequency_box hd hb hb') hG hs i

end Narrow
end Damping.Clusters
