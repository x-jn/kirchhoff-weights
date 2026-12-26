module

public import Unified.StagePeriodicNative
public import Kirchhoff.Dynamics.Lift

@[expose] public section

/-!
# The sign convention for a moving mark

The sign on the high coordinate can change between generations.
The reference trajectory has the signed initial point, while its
coefficient and the absolute values of both velocities are independent
of that convention.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade Modal
open Stage.Loss (pad)

variable {z : Pair} {q : Data} {D : ℝ} {e : Fin 2 → ℝ}

theorem signed_low (h₀ : e 0 = 1) (z : Pair) :
    (reflectPairs e z).2 0 = z.2 0 := by
  simp only [reflectPairs,h₀,one_mul]

theorem signed_mark (he : ∀ i, e i ^ 2 = 1) (h₀ : e 0 = 1)
    (hs : z ∈ Mark.sectionSet q.1.1 q.1.2 0)
    (hd : flow q.1.1 q.2 z D = z) :
    reflectPairs e z ∈ Mark.sectionSet q.1.1 q.1.2 0 ∧
    flow q.1.1 q.2 (reflectPairs e z) D = reflectPairs e z := by
  refine ⟨⟨?_,?_,(energy_reflect he ..).trans hs.2.2⟩,?_⟩
  · simp only [reflectPairs,hs.1,mul_zero]
  · rw [signed_low h₀]
    exact hs.2.1
  · rw [flow_reflect he,hd]

theorem signed_coeff (he : ∀ i, e i ^ 2 = 1) (n : ℕ) (q : Data) (z : Pair) (D χ t : ℝ) :
    ((orbit n q (reflectPairs e z) D).readAt χ).coeff t =
    ((orbit n q z D).readAt χ).coeff t := by
  simp only [Orbit.readAt,orbit,Hill.profile,flow_reflect he,coeff_reflect he]

theorem signed_v (he : ∀ i, e i ^ 2 = 1) (n : ℕ) (q : Data) (z : Pair)
    (D χ t : ℝ) (i : Label) :
    |pad (supportAt n) ((orbit n q (reflectPairs e z) D).readAt χ).v i t| =
    |pad (supportAt n) ((orbit n q z D).readAt χ).v i t| := by
  have hu : |e (index i)| = 1 := by
    nlinarith only [sq_abs (e (index i)),he (index i),abs_nonneg (e (index i))]
  by_cases h : i ∈ supportAt n
  · simp only [pad,ite_eq_left h,Orbit.readAt,orbit,flow_reflect he]
    simp only [reflectPairs,abs_mul,hu,one_mul]
  · simp only [pad,ite_eq_right h]

end Kirchhoff.Unified.Forecast.Native
