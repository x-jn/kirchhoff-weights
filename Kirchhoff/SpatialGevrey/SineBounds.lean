module

public import Kirchhoff.SpatialGevrey.Moments
public import Kirchhoff.PDE.Sobolev
public import Kirchhoff.PDE.Parseval
public import Kirchhoff.PDE.Parts
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Spatial derivative bounds for an odd sine expansion

All derivatives are estimated on the whole line. The representatives
are independent of the order and the radius.
-/

noncomputable section

namespace Kirchhoff.SpatialGevrey

open MeasureTheory Real Set Filter
open scoped ContDiff

/-- Dirichlet compatibility of the full even jet, including the value. -/
def Compatible (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, iteratedDeriv (2*k) f 0 = 0 ∧ iteratedDeriv (2*k) f π = 0

/-- Gevrey derivative bounds with a fixed base on a specified set. -/
def Bounds (s D : ℝ) (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x ∈ S, |iteratedDeriv k f x| ≤ C * growth s D k

/-- A real odd and periodic representative of a function on the Dirichlet string. -/
structure Extension (f F : ℝ → ℝ) : Prop where
  agrees : F =ᵐ[stringMeasure] f
  smooth : ContDiff ℝ ∞ F
  odd : ∀ x, F (-x) = -F x
  periodic : Function.Periodic F (2*π)

variable {f F : ℝ → ℝ} {a : ℕ → ℝ} {s r b : ℝ}

theorem Extension.compatible (h : Extension f F) : Compatible F := by
  intro k
  have hodd : (fun x => F (-x)) = -F := funext h.odd
  have ho (x : ℝ) := iteratedDeriv_comp_neg (2*k) F x
  simp only [hodd, iteratedDeriv_neg, pow_mul, neg_one_sq, one_pow, one_smul] at ho
  have hper : (fun x => F (x+2*π)) = F := funext h.periodic
  have he := congrFun (iteratedDeriv_comp_add_const (2*k) F (2*π)) (-π)
  rw [hper] at he
  change iteratedDeriv (2*k) F (-π) = iteratedDeriv (2*k) F (-π + 2*π) at he
  rw [show -π + 2*π = π by ring] at he
  constructor
  · have hz := ho 0
    rw [neg_zero] at hz
    linarith
  · linarith only [ho π, he]

theorem sine_odd (a : ℕ → ℝ) (x : ℝ) : sineSeries a (-x) = -sineSeries a x := by
  simp only [sineSeries, sine, mul_neg, Real.sin_neg, tsum_neg]

theorem sine_periodic (a : ℕ → ℝ) : Function.Periodic (sineSeries a) (2*π) := by
  intro x
  unfold sineSeries
  apply tsum_congr
  intro n
  rw [sine, sine, mul_add]
  have he : freq n = ((n+1 : ℕ) : ℝ) := by simp [freq]
  rw [he, sin_add_nat_mul_two_pi]

def Moments (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Summable (fun n => freq n ^ k * |a n|)

theorem Moments.summable (ha : Moments a) : Summable a := by
  have h := ha 0
  simpa only [pow_zero, one_mul, ← Real.norm_eq_abs, summable_norm_iff] using h

theorem Moments.shift (ha : Moments a) : Moments (fun n => freq n * a n) := by
  intro k
  simpa only [abs_mul, abs_of_pos (freq_pos _), pow_succ, mul_assoc] using ha (k+1)

theorem Moments.smooth (ha : Moments a) : ContDiff ℝ ∞ (sineSeries a) := by
  have hr : RapidOn 1 (fun _ => a) := fun _ _ k =>
    ⟨_, ha k, fun _ _ _ => le_rfl⟩
  exact hr.smooth_sineSeries (t := 0) ⟨le_rfl,zero_lt_one⟩

/-- Both trigonometric families use the same absolute majorant. -/
private theorem trig_bound (ha : Summable a) (e : ℕ → ℝ)
    (h : ∀ n, |e n| ≤ √(2/π)) :
    |∑' n, a n * e n| ≤ (∑' n, |a n|) * √(2/π) := by
  have hm := ha.abs.mul_right (√(2/π))
  have hb (n : ℕ) : ‖a n * e n‖ ≤ |a n| * √(2/π) := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h n) (abs_nonneg _)
  have hu : Summable (fun n => a n * e n) := hm.of_norm_bounded hb
  rw [← Real.norm_eq_abs, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hu.norm).trans (hu.norm.tsum_le_tsum hb hm)

theorem Moments.derivatives (ha : Moments a) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (sineSeries a) x| ≤ (∑' n, freq n ^ k * |a n|) * √(2/π) ∧
    |iteratedDeriv k (cosineSeries a) x| ≤ (∑' n, freq n ^ k * |a n|) * √(2/π) := by
  induction k generalizing a with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    exact ⟨trig_bound ha.summable _ (fun n => abs_sine_le n x),
      trig_bound ha.summable _ (fun n => abs_cosine_le n x)⟩
  | succ k ih =>
    obtain ⟨hs, hc⟩ := ih ha.shift
    have hfa := ha.shift.summable
    have hd : deriv (sineSeries a) = cosineSeries (fun n => freq n * a n) := by
      have he : sineSeries a = displacement (fun n => freq n * a n) := by
        unfold displacement
        congr 1
        funext n
        exact (mul_div_cancel_left₀ _ (freq_ne_zero n)).symm
      rw [he, deriv_displacement hfa]
    have hd' : deriv (cosineSeries a) = -sineSeries (fun n => freq n * a n) :=
      funext fun y => (hasDerivAt_cosineSeries ha.summable hfa y).deriv
    simp only [iteratedDeriv_succ', hd, hd', iteratedDeriv_neg, abs_neg]
    simpa only [abs_mul, abs_of_pos (freq_pos _), pow_succ, mul_assoc] using And.intro hc hs

theorem Moments.extension (hf : MemLp f 2 stringMeasure) (ha : Moments (coeff f)) :
    Extension f (sineSeries (coeff f)) := by
  refine ⟨?_,ha.smooth,sine_odd _,sine_periodic _⟩
  have hg : MemLp (sineSeries (coeff f)) 2 stringMeasure := memLp_sineSeries ha.summable
  have he : hg.toLp _ = hf.toLp _ := by
    apply HasSum.unique (hasSum_sineSeries hg)
    simpa only [coeff_sineSeries ha.summable] using hasSum_sineSeries hf
  have h₀ := hg.coeFn_toLp
  rw [he] at h₀
  exact h₀.symm.trans hf.coeFn_toLp

theorem Decay.bounds (h : Decay s r a) (hs : 0 < s) (hr : 0 < r)
    (hb : 0 < b) (hb' : s / b < r) : Bounds s (b^s) univ (sineSeries a) := by
  let w (n : ℕ) := |a n| * exp (s/b * weight s n)
  have hw : Summable w := h.absolute hs hb'
  have hw₀ : 0 ≤ ∑' n, w n := tsum_nonneg fun n => mul_nonneg (abs_nonneg _) (exp_pos _).le
  have ha : Moments a := h.moment_sum hs hr
  refine ⟨(∑' n, w n) * √(2/π) + 1, by positivity, fun k x _ => ?_⟩
  have hG := growth_pos s (rpow_pos_of_pos hb s) k
  have hle : (∑' n, freq n ^ k * |a n|) ≤ (∑' n, w n) * growth s (b^s) k := by
    rw [← tsum_mul_right]
    apply (ha k).tsum_le_tsum _ (hw.mul_right _)
    intro n
    refine (mul_le_mul_of_nonneg_right (moment hs hb n k) (abs_nonneg _)).trans_eq ?_
    unfold w
    ring
  refine (ha.derivatives k x).1.trans ?_
  refine (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans ?_
  nlinarith only [hG]

end Kirchhoff.SpatialGevrey
