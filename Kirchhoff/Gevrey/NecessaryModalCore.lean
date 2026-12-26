module

public import Kirchhoff.Gevrey.NecessaryIntegral
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Modal energy and coefficient derivatives for smooth solutions

A short-time estimate is used both at the end of the time interval
and to identify the modes on which logarithmic differentiation is safe.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter
open scoped Topology

variable {X : Flow} {T t s : ℝ}

namespace Valid

theorem short (h : X.Valid T) (n : ℕ) (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) (hst : s ≤ t) :
    X.e n t ≤ X.e n s * exp ((X.C - 1) * freq n * (t - s)) := by
  let g (u : ℝ) := (1 - X.c u) * freq n * (2 * X.p n u * (freq n * X.q n u))
  have hsub : Icc s t ⊆ Ico 0 T := fun _ hu => ⟨hs.1.trans hu.1, hu.2.trans_lt ht.2⟩
  have hd (u : ℝ) (hu : u ∈ Icc s t) : HasDerivWithinAt (X.e n) (g u) (Ici 0) u := by
    apply (((h.dp n _ (hsub hu)).fun_pow 2).fun_add
      (((h.dq n _ (hsub hu)).fun_pow 2).const_mul (freq n ^ 2))).congr_deriv
    unfold g
    push_cast
    ring
  have hc : ContinuousOn (X.e n) (Icc s t) := fun _ hu =>
    (hd _ hu).continuousWithinAt.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs.1))
  have hdr (u : ℝ) (hu : u ∈ Ico s t) : HasDerivWithinAt (X.e n) (g u) (Ici u) u :=
    (hd _ (Ico_subset_Icc_self hu)).mono (Ici_subset_Ici.mpr (hs.1.trans hu.1))
  have hb (u : ℝ) (hu : u ∈ Ico s t) :
      ‖g u‖ ≤ (X.C - 1) * freq n * ‖X.e n u‖ + 0 := by
    have hx := hsub (Ico_subset_Icc_self hu)
    have hp := freq_pos n
    have hcp := h.C_ge
    unfold g
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (X.e_nonneg n u), add_zero,
      abs_mul, abs_mul, abs_of_pos hp, abs_of_nonpos (sub_nonpos.mpr (h.lower _ hx))]
    apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [h.upper _ hx]) hp.le) _
      (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hcp) hp.le)
    rw [abs_le, e]
    constructor <;> linarith only [sq_nonneg (X.p n u + freq n * X.q n u),
      sq_nonneg (X.p n u - freq n * X.q n u)]
  have he := norm_le_gronwallBound_of_norm_deriv_right_le hc hdr (le_refl _) hb t
    (right_mem_Icc.mpr hst)
  rwa [gronwallBound_ε0, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (X.e_nonneg n t),
    abs_of_nonneg (X.e_nonneg n s)] at he

theorem c_pos (h : X.Valid T) (ht : t ∈ Ico 0 T) : 0 < X.c t :=
  zero_lt_one.trans_le (h.lower _ ht)

theorem sqrt_ge (h : X.Valid T) (ht : t ∈ Ico 0 T) : 1 ≤ √(X.c t) := by
  simpa using Real.sqrt_le_sqrt (h.lower _ ht)

theorem z_sq (h : X.Valid T) (ht : t ∈ Ico 0 T) :
    X.z t ^ 2 ≤ X.c t ^ 2 * X.K t := by
  apply (h.grad _ ht).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (X.c t - 2)]) (h.kn _ ht)

theorem endpoint_bound (h : X.Valid T) (ht : t ∈ Ico 0 T) : |X.b t| ≤ X.M t := by
  have hc := h.c_pos ht
  have hx := h.sqrt_ge ht
  have hm : 0 ≤ X.M t := Real.sqrt_nonneg _
  have he : |X.z t| ≤ X.c t * X.M t := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, h.sq ht]
    exact (h.z_sq ht).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (h.vn _ ht)) (sq_nonneg _))
  rw [b, abs_div, abs_of_pos (by positivity : 0 < 2 * X.c t * √(X.c t)),
    div_le_iff₀ (by positivity), mul_comm (X.M t)]
  apply he.trans
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hx, hc]) hm

end Valid

/-- At zero angular parameter, this is the derivative of the endpoint term.
For the actual oscillator angle it gives the corrected logarithmic slope
after removing the factor q p / D. -/
def correction (X : Flow) (θ u : ℝ) : ℝ :=
  (X.K u - X.c u * X.V u - (3 - θ) * X.z u ^ 2 / (4 * X.c u)) /
    (X.c u * √(X.c u))

theorem Valid.b_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt X.b (X.correction 0 t) (Ici 0) t := by
  have hc := h.c_pos ht
  have hd := h.dc _ ht
  apply ((h.dz _ ht).div ((hd.const_mul 2).mul (hd.sqrt hc.ne'))
    (by dsimp; positivity)).congr_deriv
  unfold correction
  simp only [Pi.mul_apply]
  field_simp
  simp only [Real.sq_sqrt hc.le]
  ring

theorem Valid.correction_bound (h : X.Valid T) (ht : t ∈ Ico 0 T) {θ : ℝ} (hθ : |θ| ≤ 1) :
    |X.correction θ t| ≤ X.M2 t := by
  have hc := h.c_pos ht
  have hv := h.vn _ ht
  have hk := h.kn _ ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp hθ
  have he : (3 - θ) * X.z t ^ 2 / (4 * X.c t) ≤ X.c t * X.K t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.z_sq ht, mul_le_mul_of_nonneg_right (show 3 - θ ≤ 4 by linarith) (sq_nonneg (X.z t))]
  have hf : 0 ≤ (3 - θ) * X.z t ^ 2 / (4 * X.c t) :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
  rw [correction, abs_div, abs_of_pos (by positivity : 0 < X.c t * √(X.c t)),
    div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hc.le (h.sqrt_ge ht)) (h.nonneg ht))
  rw [M2, abs_le]
  constructor <;> linarith only [he, hf, hk, le_mul_of_one_le_left hk (h.lower _ ht),
    mul_nonneg hc.le hv]

end Kirchhoff.Necessary.Flow
