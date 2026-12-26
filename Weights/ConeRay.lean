module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Endpoint and weighted estimates on a unit interval

The first estimate controls the apex. Each application of the second
estimate gains a power of the radial parameter. After d applications the
weight suffices to absorb the d-dimensional Jacobian.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.Cone

open Set MeasureTheory

variable {f g : ℝ → ℝ}

private theorem ftc (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s)
    (hc : ContinuousOn g (Icc (0:ℝ) 1)) :
    (∫ s in Icc (0:ℝ) 1, g s) = f 1 - f 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [uIcc_of_le zero_le_one]) (hc.intervalIntegrable_of_Icc zero_le_one)

theorem ray_start (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s)
    (hc : ContinuousOn g (Icc (0:ℝ) 1)) :
    f 0 ^ 2 ≤ 2 * (∫ s in Icc (0:ℝ) 1, f s ^ 2) + ∫ s in Icc (0:ℝ) 1, g s ^ 2 := by
  have hf := HasDerivAt.continuousOn hd
  let D := fun s => f s ^ 2 + 2 * (s-1) * f s * g s
  have hD : ContinuousOn D (Icc 0 1) :=
    (hf.pow 2).add (((continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)).mul hf).mul hc)
  have hder : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => (t-1) * f t ^ 2) (D s) s := by
    intro s hs
    convert! ((hasDerivAt_id' s).sub_const 1).mul ((hd s hs).pow 2) using 1
    unfold D
    norm_num
    ring
  have eq := ftc hder hD
  simp only [sub_self,zero_mul,zero_sub,neg_one_mul,neg_neg] at eq
  have hF : ContinuousOn (fun s => f s ^ 2) (Icc (0:ℝ) 1) := hf.pow 2
  have hG : ContinuousOn (fun s => g s ^ 2) (Icc (0:ℝ) 1) := hc.pow 2
  rw [← eq,← integral_const_mul,← integral_add
    (hF.const_mul (2:ℝ)).integrableOn_Icc hG.integrableOn_Icc]
  refine setIntegral_mono_on hD.integrableOn_Icc
    (((hF.const_mul (2:ℝ)).add hG).integrableOn_Icc)
    measurableSet_Icc ?_
  intro s hs
  unfold D
  have hsq : 0 ≤ 1 - (s-1)^2 := by nlinarith [hs.1,hs.2]
  nlinarith [sq_nonneg (f s - (s - 1) * g s),mul_nonneg hsq (sq_nonneg (g s))]

private theorem ray_algebra (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    s ^ k * a ^ 2 ≤ 2 * (((k:ℝ)+1) * s ^ k * a ^ 2 + 2 * s ^ (k+1) * a * b)
      + 4 * (s ^ (k+1) * b ^ 2) := by
  have h : a ^ 2 ≤ 2 * (((k:ℝ)+1) * a ^ 2 + 2 * s * a * b) + 4 * (s * b ^ 2) := by
    nlinarith [mul_nonneg hs.1 (sq_nonneg (a + 2*b)),
      mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg a),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg a)]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hs.1 k)).trans_eq ?_
  ring

theorem ray_step (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s)
    (hc : ContinuousOn g (Icc (0:ℝ) 1)) (k : ℕ) :
    (∫ s in Icc (0:ℝ) 1, s ^ k * f s ^ 2) ≤
      2 * f 1 ^ 2 + 4 * (∫ s in Icc (0:ℝ) 1, s ^ (k+1) * g s ^ 2) := by
  have hf := HasDerivAt.continuousOn hd
  let D := fun s => ((k:ℝ)+1) * s ^ k * f s ^ 2 + 2 * s ^ (k+1) * f s * g s
  have hD : ContinuousOn D (Icc 0 1) :=
    ((continuousOn_const.mul (continuousOn_id.pow k)).mul (hf.pow 2)).add
      (((continuousOn_const.mul (continuousOn_id.pow (k+1))).mul hf).mul hc)
  have hder : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => t ^ (k+1) * f t ^ 2) (D s) s := by
    intro s hs
    convert! ((hasDerivAt_id' s).pow (k+1)).mul ((hd s hs).pow 2) using 1
    unfold D
    norm_num
    ring
  have eq := ftc hder hD
  simp only [one_pow,one_mul,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero] at eq
  have ha : ContinuousOn (fun s => s ^ k * f s ^ 2) (Icc (0:ℝ) 1) :=
    (continuousOn_id.pow k).mul (hf.pow 2)
  have hb : ContinuousOn (fun s => s ^ (k+1) * g s ^ 2) (Icc (0:ℝ) 1) :=
    (continuousOn_id.pow (k+1)).mul (hc.pow 2)
  rw [← eq,← integral_const_mul,← integral_const_mul,← integral_add
    (hD.const_mul (2:ℝ)).integrableOn_Icc (hb.const_mul (4:ℝ)).integrableOn_Icc]
  exact setIntegral_mono_on ha.integrableOn_Icc
    (((hD.const_mul (2:ℝ)).add (hb.const_mul (4:ℝ))).integrableOn_Icc)
    measurableSet_Icc (fun s hs => ray_algebra k hs (f s) (g s))

end Kirchhoff.Weights.Domains.Cone
