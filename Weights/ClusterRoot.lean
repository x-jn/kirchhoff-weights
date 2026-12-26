module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The low velocity in a spectral cluster

Here `m` is the average deviation of that velocity and `b` is the
full energy after replacing only the central low velocity by zero.
The defining polynomial is `b + v² + 2mv`. The sign is selected at
the reference section. Transversality supplies a uniform positive
margin there.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Real

def lowRoot (θ E m b : ℝ) : ℝ := θ * √(E - b + m^2) - m

variable {θ E m b m' b' v δ : ℝ}

theorem lowRoot_shift (hθ : θ^2 = 1) (E m b : ℝ) :
    θ * (lowRoot θ E m b + m) = √(E-b+m^2) := by
  rw [lowRoot, sub_add_cancel, ← mul_assoc, ← sq, hθ, one_mul]

theorem lowRoot_energy (hθ : θ^2 = 1) (h : 0 ≤ E - b + m^2) :
    b + (lowRoot θ E m b)^2 + 2*m*lowRoot θ E m b = E := by
  have hs := congrArg (fun a : ℝ => a^2) (lowRoot_shift hθ E m b)
  simp only [mul_pow, hθ, one_mul, sq_sqrt h] at hs
  linarith

theorem lowRoot_unique (hθ : θ^2 = 1) (hv : 0 ≤ θ * (v+m))
    (h : b + v^2 + 2*m*v = E) : v = lowRoot θ E m b := by
  have hs : E-b+m^2 = (θ*(v+m))^2 := by rw [mul_pow, hθ]; linarith
  rw [lowRoot, hs, Real.sqrt_sq hv, ← mul_assoc, ← sq, hθ, one_mul, add_sub_cancel_right]

theorem lowRoot_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : F} {n : WithTop ℕ∞} {m b : F → ℝ} (θ : ℝ)
    (hm : ContDiffAt ℝ n m x) (hb : ContDiffAt ℝ n b x) (h : 0 < E - b x + (m x)^2) :
    ContDiffAt ℝ n (fun y => lowRoot θ E (m y) (b y)) x := by
  have hd : ContDiffAt ℝ n (fun y => E - b y + (m y)^2) x :=
    (contDiffAt_const.sub hb).add (hm.pow 2)
  exact (contDiffAt_const.mul (hd.sqrt h.ne')).sub hm

theorem lowRoot_continuous {X : Type*} [TopologicalSpace X] {m b : X → ℝ} (θ E : ℝ)
    (hm : Continuous m) (hb : Continuous b) :
    Continuous (fun x => lowRoot θ E (m x) (b x)) := by
  unfold lowRoot
  fun_prop

/-- Difference estimate on the chosen branch, independent of the
number of passive frequencies. -/
theorem lowRoot_stable (hθ : θ^2 = 1) (hδ : 0 < δ)
    (h : δ^2 ≤ E - b + m^2) (h' : 0 ≤ E - b' + m'^2) :
    |lowRoot θ E m b - lowRoot θ E m' b'| ≤
      |m-m'| + (|b-b'| + (|m|+|m'|)*|m-m'|) / δ := by
  let x := E-b+m^2
  let y := E-b'+m'^2
  have hx : 0 ≤ x := (sq_nonneg _).trans h
  have hy : 0 ≤ y := h'
  have hxy : δ ≤ √x + √y := by
    have hle := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq hδ.le] at hle
    exact hle.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hθ' : |θ| = 1 := by rw [← Real.sqrt_sq_eq_abs, hθ, Real.sqrt_one]
  have hb : |x-y| ≤ |b-b'| + (|m|+|m'|)*|m-m'| := by
    rw [show x-y = -(b-b') + (m+m')*(m-m') by unfold x y; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _))
  have hr : |√x-√y| ≤ (|b-b'| + (|m|+|m'|)*|m-m'|) / δ := by
    rw [le_div_iff₀ hδ]
    refine (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg (hδ.le.trans hxy), ← abs_mul, mul_comm, ← sq_sub_sq,
      Real.sq_sqrt hx, Real.sq_sqrt hy]
    exact hb
  rw [show lowRoot θ E m b - lowRoot θ E m' b' =
      -(m-m') + θ*(√x-√y) by unfold lowRoot x y; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, hθ', one_mul]
  exact add_le_add le_rfl hr

/-- The reference velocity has the sign `θ` and stays away from zero.
The same sign persists for the actual central low velocity. -/
theorem lowRoot_near (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hv : 2*δ ≤ θ*v) (hm : |m| ≤ δ/2) (hb : |E-b-v^2| ≤ δ^2) :
    δ^2 ≤ E - b + m^2 ∧ δ/2 ≤ θ * lowRoot θ E m b ∧
      |lowRoot θ E m b - v| ≤ |m| + (|b-(E-v^2)| + |m| * |m|)/δ := by
  have hv2 := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow, mul_pow θ, hθ, one_mul] at hv2
  have hx : δ^2 ≤ E - b + m^2 := by
    linarith [(abs_le.mp hb).1, sq_nonneg m, sq_nonneg δ]
  refine ⟨hx, ?_, ?_⟩
  · have hr := sqrt_le_sqrt hx
    rw [sqrt_sq hδ.le, ← lowRoot_shift hθ, mul_add] at hr
    have hθ' : |θ| = 1 := by rw [← Real.sqrt_sq_eq_abs, hθ, Real.sqrt_one]
    have hh : θ*m ≤ δ/2 := (le_abs_self _).trans (by rw [abs_mul, hθ', one_mul]; exact hm)
    linarith
  · have hroot : v = lowRoot θ E 0 (E-v^2) :=
      lowRoot_unique hθ (by rw [add_zero]; linarith) (by ring)
    have h := lowRoot_stable (m' := 0) (b' := E-v^2) hθ hδ hx (by linarith [sq_nonneg v])
    simpa only [← hroot, sub_zero, abs_zero, add_zero] using h

end Kirchhoff.Weights.Cluster
