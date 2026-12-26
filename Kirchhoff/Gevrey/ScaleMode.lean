module

public import Kirchhoff.Gevrey.ScaleRate
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# One oscillator on a preterminal generation

The derivative of the actual coefficient is bounded by the first
spectral moment. The packet estimate gives an upper bound proportional
to the active frequency, uniformly in the frequency of the oscillator
being followed. No derivative control at the terminal time is used.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Duration (generation start)
open Terminal (packet)
open FixedTerminal (Approximation)
open scoped Topology

variable {β E a U D t : ℝ} {P : Approximation β E} {w : P.Trajectory}
  {d : ℕ → ℝ} {j : ℕ}

def mode (w : P.Trajectory) (n : ℕ) (t : ℝ) : ℝ :=
  w.v t n ^ 2 + (β + modalStrain w.x t) * w.x t n ^ 2

def slope (w : P.Trajectory) (t : ℝ) : ℝ :=
  ∑' n, 2 * w.x t n * (freq n * w.v t n)

theorem mode_nonneg (w : P.Trajectory) (n : ℕ) (t : ℝ) : 0 ≤ mode w n t :=
  add_nonneg (sq_nonneg _) (mul_nonneg (add_nonneg P.hβ.1.le
    (Approximation.strain_nonneg _ _)) (sq_nonneg _))

theorem mode_lower (w : P.Trajectory) (n : ℕ) (t : ℝ) :
    β * (w.x t n ^ 2 + w.v t n ^ 2) ≤ mode w n t := by
  have hv := mul_le_mul_of_nonneg_right P.hβ.2 (sq_nonneg (w.v t n))
  have hx := mul_nonneg (Approximation.strain_nonneg w.x t) (sq_nonneg (w.x t n))
  unfold mode
  linarith only [hv, hx, sq_nonneg (w.v t n)]

theorem mode_upper (w : P.Trajectory) (n : ℕ) (ht : t ∈ Ico 0 w.T) :
    mode w n t ≤ 3 * (w.x t n ^ 2 + w.v t n ^ 2) := by
  have hs : modalStrain w.x t ≤ 2 := by
    have he := w.energy t ht
    unfold modalEnergy at he
    nlinarith only [he, P.hE.2, Approximation.strain_nonneg w.v t,
      mul_nonneg P.hβ.1.le (Approximation.strain_nonneg w.x t),
      sq_nonneg (modalStrain w.x t - 1)]
  have hc : β + modalStrain w.x t ≤ 3 := by linarith only [P.hβ.2, hs]
  unfold mode
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (w.x t n)), sq_nonneg (w.v t n)]

theorem mode_derivative (w : P.Trajectory) (n : ℕ) (ht : t ∈ Ico 0 w.T) :
    HasDerivWithinAt (mode w n) (slope w t * w.x t n ^ 2) (Ici 0) t := by
  have hs := w.solution.rapidX.hasDerivWithinAt_modalStrain w.solution.rapidV.mul_freq
    w.solution.dx _ ht
  apply (((w.solution.dv _ ht n).pow 2).add
    ((hs.const_add β).mul ((w.solution.dx _ ht n).pow 2))).congr_deriv
  unfold slope
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem Timed.slope_bound (h : Timed w d) (ha : 1 < a) (hU : 0 < U)
    (hf : ∀ j n, n ∈ packet P.slot j → freq n ≤ U * a^j) :
    ∃ D > 0, ∀ t ∈ Ico 0 w.T, |slope w t| ≤ D * a^(generation d t) := by
  have ha' := zero_lt_one.trans ha
  let Y (n : ℕ) := 2 * P.A n ^ 2
  have hY (n : ℕ) : 0 ≤ Y n := by unfold Y; positivity
  have hsum : Summable (fun n => freq n ^ (1:ℝ) * Y n) := by
    have hA : Summable P.A := by simpa using P.rapid 0
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by unfold freq; positivity) (hY n)) _
      ((P.rapid 1).mul_right (2 * ∑' n, P.A n))
    intro n
    have hn := hA.le_tsum n (fun j _ => P.nonneg j)
    have hw := freq_pos n
    rw [Real.rpow_one, pow_one]
    unfold Y
    linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg hw.le (P.nonneg n))]
  let S := ∑' n, freq n ^ (1:ℝ) * Y n
  have hS : 0 ≤ S := tsum_nonneg (fun n => mul_nonneg (by unfold freq; positivity) (hY n))
  refine ⟨4*U+S, by positivity, ?_⟩
  intro t ht
  let j := generation d t
  have hb (n : ℕ) (hn : n ∉ packet P.slot j) : w.x t n ^ 2 + w.v t n ^ 2 ≤ Y n := by
    obtain ⟨hx, hv⟩ := h.passive t ht n hn
    rw [show Y n = P.A n ^ 2 + P.A n ^ 2 by unfold Y; ring]
    exact add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _))) (sq_le_sq.mpr (hv.trans
      (le_abs_self _)))
  obtain ⟨hm, hupper⟩ := Rate.moment_upper (p := 1) (by norm_num)
    (show 0 ≤ U * a^j by positivity) (hf j) (h.mass ht).2 hY hsum hb
  have hs := (((w.solution.rapidX.const_mul 2).mul w.solution.rapidV.mul_freq).summable ht).norm
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply le_trans _ (hupper.trans (show (U * a^j) ^ (1:ℝ) * 4 + S ≤ (4*U+S) * a^j by
    rw [Real.rpow_one]
    linarith only [le_mul_of_one_le_right hS (one_le_pow₀ (n := j) ha.le)]))
  apply hs.tsum_le_tsum _ hm
  intro n
  rw [Real.norm_eq_abs, Real.rpow_one, abs_le]
  have hn := (freq_pos n).le
  constructor <;> linarith only [mul_nonneg hn (sq_nonneg (w.x t n + w.v t n)),
    mul_nonneg hn (sq_nonneg (w.x t n - w.v t n))]

theorem Timed.start_mem (h : Timed w d) (j : ℕ) : start d j ∈ Ico 0 w.T := by
  have hp (j : ℕ) := (P.lo_pos j).trans_le (h.bounds j).1
  rw [h.terminal]
  exact ⟨by simpa using (Duration.strictMono_start hp).monotone (Nat.zero_le j),
    Duration.start_lt_tsum hp h.sum j⟩

/-- Forward estimate from any point of a generation up to its right endpoint. -/
theorem Timed.step_growth (h : Timed w d) (ha : 1 < a) (hD : 0 < D)
    (hslope : ∀ t ∈ Ico 0 w.T, |slope w t| ≤ D * a^(generation d t))
    (n : ℕ) (ht : t ∈ Icc (start d j) (start d (j+1))) :
    mode w n (start d (j+1)) ≤ mode w n t * exp (D/β * a^j * d j) := by
  have ha' := zero_lt_one.trans ha
  have hβ := P.hβ.1
  have hp (i : ℕ) := (P.lo_pos i).trans_le (h.bounds i).1
  have ht' := (h.start_mem j).1.trans ht.1
  have hsub : Icc t (start d (j+1)) ⊆ Ico 0 w.T :=
    fun _ hu => ⟨ht'.trans hu.1, hu.2.trans_lt (h.start_mem (j+1)).2⟩
  have hc : ContinuousOn (mode w n) (Icc t (start d (j+1))) := fun _ hu =>
    (mode_derivative w n (hsub hu)).continuousWithinAt.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht'))
  have hd (s : ℝ) (hs : s ∈ Ico t (start d (j+1))) :
      HasDerivWithinAt (mode w n) (slope w s * w.x s n ^ 2) (Ici s) s := by
    have hu := hsub (Ico_subset_Icc_self hs)
    exact (mode_derivative w n hu).mono (Ici_subset_Ici.mpr hu.1)
  have hb (s : ℝ) (hs : s ∈ Ico t (start d (j+1))) :
      ‖slope w s * w.x s n ^ 2‖ ≤ D/β * a^j * ‖mode w n s‖ + 0 := by
    have hu := hslope s (hsub (Ico_subset_Icc_self hs))
    rw [Duration.generation_eq hp (show s ∈ Ico (start d j) (start d (j+1)) from
      ⟨ht.1.trans hs.1, hs.2⟩)] at hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (w.x s n)),
      abs_of_nonneg (mode_nonneg ..), add_zero]
    have hx : β * w.x s n ^ 2 ≤ mode w n s :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (w.v s n))) hβ.le).trans
        (mode_lower ..)
    apply (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ D/β * a^j))
    exact le_of_eq (by field_simp)
  have hv := norm_le_gronwallBound_of_norm_deriv_right_le hc hd (le_refl _) hb
    (start d (j+1)) (right_mem_Icc.mpr ht.2)
  rw [gronwallBound_ε0, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mode_nonneg ..), abs_of_nonneg (mode_nonneg ..)] at hv
  have hs : start d (j+1) - t ≤ d j := by rw [Duration.start_succ]; linarith only [ht.1]
  exact hv.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by positivity))) (mode_nonneg ..))

#print axioms Timed.slope_bound
#print axioms Timed.step_growth

end Kirchhoff.Gevrey.Scale
