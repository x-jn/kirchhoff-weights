module

public import Damping.Powers

@[expose] public section

/-!
# Weights and quotient monotonicity for power damping

The test `x ^ θ / (1 + γ x)` is monotone precisely for `θ ≥ 2σ`.
At `σ = 1/2`, none of the strictly sublinear exponents work.
-/

noncomputable section

namespace Damping.Powers

open Filter Set MeasureTheory Real

variable {δ σ θ s x : ℝ}

/-- The zeroth power gives constant friction, including the zero mode. -/
theorem power_zero (δ x : ℝ) : power δ 0 x = δ := by
  simp [power]

theorem critical_zero : critical 0 = 1 := by
  norm_num [critical]

theorem power_quarter (δ x : ℝ) : power δ (1/4) x = δ * √x := by
  norm_num [power, Real.sqrt_eq_rpow]

theorem power_half (δ x : ℝ) : power δ (1/2) x = δ * x := by
  norm_num [power]

theorem power_quotient_mono (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hθ : 2*σ ≤ θ) :
    MonotoneOn (fun x => x ^ θ / (1 + power δ σ x)) (Ici 1) := by
  have hfac (x : ℝ) (hx : 1 ≤ x) :
      x ^ θ / (1 + power δ σ x) =
        x ^ (θ - 2*σ) * (x ^ (2*σ) / (1 + power δ σ x)) := by
    rw [← mul_div_assoc, ← Real.rpow_add (zero_lt_one.trans_le hx), sub_add_cancel]
  intro x hx y hy hxy
  have hx0 := zero_le_one.trans (mem_Ici.mp hx)
  have hy0 := hx0.trans hxy
  have hpx := power_nonneg hδ σ hx0
  have hpy := power_nonneg hδ σ hy0
  dsimp only
  rw [hfac x hx, hfac y hy]
  refine mul_le_mul (Real.rpow_le_rpow hx0 hxy (sub_nonneg.mpr hθ)) ?_
    (div_nonneg (Real.rpow_nonneg hx0 _) (by positivity)) (Real.rpow_nonneg hy0 _)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  unfold power
  linarith only [Real.rpow_le_rpow hx0 hxy (show 0 ≤ 2*σ by positivity)]

theorem power_quotient_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) :
    MonotoneOn (fun x => x ^ θ / (1 + power δ σ x)) (Ici 1) ↔ 2*σ ≤ θ := by
  refine ⟨fun h => ?_, power_quotient_mono hδ.le hσ⟩
  by_contra! hlt
  obtain ⟨x, hx, hbig⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hlt)).eventually
      (eventually_gt_atTop ((1+δ)/δ)))).exists
  have hx0 := zero_lt_one.trans_le hx
  have hpx := power_nonneg hδ.le σ hx0.le
  have h' := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at h'
  rw [one_rpow, power, one_rpow, mul_one] at h'
  have he := (div_le_div_iff₀ (by positivity) (by positivity)).mp h'
  unfold power at he
  change (1+δ)/δ < x ^ (2*σ - θ) at hbig
  rw [Real.rpow_sub hx0] at hbig
  have hb := (div_lt_div_iff₀ hδ (Real.rpow_pos_of_pos hx0 _)).mp hbig
  linarith only [he, hb]

theorem no_sublinear_at_half (hδ : 0 < δ) (hθ : θ < 1) :
    ¬ MonotoneOn (fun x => x ^ θ / (1 + power δ (1/2) x)) (Ici 1) := by
  rw [power_quotient_iff hδ (by norm_num)]
  linarith

theorem subcritical_quotient (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    MonotoneOn (fun x => x ^ (1/2 : ℝ) / (1 + power δ σ x)) (Ici 1) :=
  power_quotient_mono hδ hσ (by linarith)

/-- The strict inequality places the critical order on the divergent side. -/
theorem power_gevrey_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) :
    IntegrableOn (fun x => (1+power δ σ x)*(x^(1/s)+power δ σ x)/x^2) (Ioi 1) ↔
      critical σ < s := by
  have hpos : 0 < 1-2*σ := by linarith
  have hm : MonotoneOn (fun x : ℝ => x^(1/s)) (Ici 1) :=
    fun x hx _ _ hxy => Real.rpow_le_rpow (zero_le_one.trans hx) hxy (by positivity)
  rw [subcritical_iff hδ hσ hlt hm (fun x hx => Real.rpow_nonneg (zero_le_one.trans hx) _)]
  calc
    _ ↔ IntegrableOn (fun x : ℝ => x ^ (1/s + (2*σ-2))) (Ioi 1) volume :=
      integrableOn_congr_fun (fun x hx =>
        (Real.rpow_add (zero_lt_one.trans (mem_Ioi.mp hx)) _ _).symm) measurableSet_Ioi
    _ ↔ 1/s + (2*σ-2) < -1 := integrableOn_Ioi_rpow_iff zero_lt_one
    _ ↔ 1/s < 1-2*σ := by constructor <;> intro h <;> linarith
    _ ↔ critical σ < s := by
      rw [critical, div_lt_iff₀ hs, div_lt_iff₀ hpos, mul_comm (1-2*σ)]

theorem critical_range (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    1 ≤ critical σ ∧ critical σ < 2 := by
  have hpos : 0 < 1-2*σ := by linarith
  rw [critical, le_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith

theorem critical_diverges (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    ¬ IntegrableOn (fun x => (1+power δ σ x)*(x^(1/critical σ)+power δ σ x)/x^2)
      (Ioi 1) := by
  rw [power_gevrey_iff hδ hσ hlt (zero_lt_one.trans_le (critical_range hσ hlt).1)]
  exact lt_irrefl _

theorem smooth_diverges_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) :
    (¬ IntegrableOn (fun x => (1+power δ σ x)*(0+power δ σ x)/x^2) (Ioi 1)) ↔
      1/4 ≤ σ := by
  rw [power_smooth_iff hδ hσ, not_lt]

theorem smooth_at_zero (hδ : 0 < δ) :
    IntegrableOn (fun x : ℝ => (1+δ)*(0+δ)/x^2) (Ioi 1) := by
  simpa only [power_zero] using (power_smooth_iff hδ (show (0 : ℝ) ≤ 0 by rfl)).mpr
    (by norm_num)

theorem smooth_at_quarter (hδ : 0 < δ) :
    ¬ IntegrableOn (fun x => (1+power δ (1/4) x)*(0+power δ (1/4) x)/x^2) (Ioi 1) :=
  (smooth_diverges_iff hδ (by norm_num)).mpr le_rfl

theorem smooth_at_half (hδ : 0 < δ) :
    ¬ IntegrableOn (fun x => (1+power δ (1/2) x)*(0+power δ (1/2) x)/x^2) (Ioi 1) :=
  (smooth_diverges_iff hδ (by norm_num)).mpr (by norm_num)

end Damping.Powers
