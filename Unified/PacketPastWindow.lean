module

public import Damping.SparseBox
public import Damping.SpectralBounds

@[expose] public section

/-!
# Second moments on the selected spectral windows

The active square uses the active upper frequency bound. A passive
square is paid by its own scale. To bound the damping of a point in
the window, first compare its value with the marked point, then use
the ratio estimate from the frequency box.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Cascade Kirchhoff.Weights.Cluster
open Damping.Waits (freq ups one_le_freq le_freq)
open Kirchhoff.Unified.Stage (Schedule)

variable {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ}
  {a R H M L β : ℝ} {S W : ℕ → ℝ} {c d : Label → ℝ}
  (F : Narrow Label U ω γ c (fun i => freq R a i.1))
  (hβ : β ≤ 1) (hd : ∀ i, d i ∈ phaseWindow γ (c i) (freq R a i.1))

private theorem frequency_square {x : ℝ} {m : ℕ} {i : Label}
    (hR : 1 ≤ R) (ha : 1 ≤ a) (hMR : M ≤ R) (hH : 1 ≤ H) (hM : M^2 ≤ H)
    (hcap : |x| ≤ M * freq R a i.1)
    (hact : i ∈ activeAt m → |x| ≤ M * freq R a (m/4)) :
    (x * (freq R a (m/4))⁻¹)^2 ≤ H + (edgeWeight R a m i ^ 2 - 1) := by
  have hp := zero_lt_one.trans_le (one_le_freq hR ha (m/4))
  rw [← sq_abs,abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_mul_inv]

  by_cases hi : i ∈ activeAt m
  · rw [edgeWeight_active hi,one_pow,sub_self,add_zero]
    exact (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr (hact hi)) _).trans hM
  rw [edgeWeight,ite_eq_right hi]
  have hv : |x| / freq R a (m/4) ≤ freq R a i.1 := by
    rw [div_le_iff₀ hp,mul_comm]
    exact hcap.trans (mul_le_mul_of_nonneg_right (hMR.trans (le_freq (zero_le_one.trans hR) ha _))
      (zero_le_one.trans (one_le_freq hR ha i.1)))
  exact (pow_le_pow_left₀ (by positivity) hv _).trans (by linarith only [hH])

include F hd in
private theorem drag_of_window (hf : Sparse.FrequencyBox a R β M L H d γ (ups γ R a M) S W)
    (hsmall : Real.sqrt β ≤ 1/2) (I : Finset Label) (i : I) {x : ℝ}
    (hx : x ∈ phaseWindow γ (c i.val) (freq R a i.val.1)) :
    |2*Real.sqrt β*γ x| ≤ 2*|x| := by
  have hh := hf.boxes 0 0
  have h := hf.labels i.val
  have hs := hh.schedule
  have hw := phaseWindow_bounds (r := freq R a i.val.1) F.regular (F.high i.val)
  have h₁ : 1 ≤ x := hw.2.1 hx
  have hg := F.regular.2.1 x (zero_le_one.trans h₁)
  have h₂ := hw.2.2 x hx (d i.val) (hd i.val)
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (freq R a i.val.1)))
  have hp := Damping.Waits.freq_pos hs.rpos hs.apos i.val.1

  have ht := (mul_le_mul_of_nonneg_left (hs.err_le i.val.1)
    (zero_le_one.trans hh.dual)).trans hh.small
  rw [Damping.Waits.err,← mul_div_assoc,div_le_iff₀ hp,one_mul] at ht
  have hv := (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hh.dual)).mp
    (ht.trans ((inv_mul_le_iff₀ (zero_lt_one.trans_le hh.dual)).mp h.lower))
  have hc := h.ceiling.trans hv
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt β*γ x)]
  refine (mul_le_of_le_one_left hg (by linarith only [hsmall] : 2*Real.sqrt β ≤ 1)).trans ?_
  linarith only [hc,h₁,(abs_le.mp (h₂.1.trans he)).1,(abs_le.mp (h₂.2.trans he)).2,
    le_abs_self x]

theorem edge_moments (hf : Sparse.FrequencyBox a R β M L H d γ (ups γ R a M) S W)
    (hsmall : Real.sqrt β ≤ 1/2)
    (hcap : ∀ i, F.windows.hi i ≤ M * freq R a i.1)
    (hact : ∀ m i, i ∈ activeAt m → F.windows.hi i ≤ M * freq R a (m/4))
    (I : Finset Label) (m : ℕ) (i : I) :
    ∀ᵐ q ∂F.truncatedLaw hβ hd I i,
      (q.val.1 * (freq R a (m/4))⁻¹)^2 ≤ H + (edgeWeight R a m i.val ^ 2 - 1) ∧
      |q.val.2 * (freq R a (m/4))⁻¹| ≤ 2*|q.val.1 * (freq R a (m/4))⁻¹| := by

  have hh := hf.boxes 0 m
  have hdamp : ∀ᵐ q ∂F.windows.law (F.curve hβ hd) i.val, |q.val.2| ≤ 2 * |q.val.1| := by
    apply (ae_map_iff (F.curve hβ hd i.val).continuous.measurable.aemeasurable
      (measurableSet_le continuous_subtypeVal.snd.abs.measurable
        (measurable_const.mul continuous_subtypeVal.fst.abs.measurable))).mpr
    exact Eventually.of_forall fun y => drag_of_window F hd hf hsmall I i y.property
  filter_upwards [F.frequency_ae hβ hd i.val,hdamp] with y hy hv
  refine ⟨frequency_square hh.schedule.scale hh.schedule.growth.le hh.scale hh.one hh.size
    (hy.trans (hcap _)) (fun hi => hy.trans (hact _ _ hi)),?_⟩
  rw [abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

end Damping.Clusters.Narrow
