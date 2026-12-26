module

public import Kirchhoff.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section

/-!
# Partial derivatives on the closed spatial interval

We use derivatives within the time-space strip, including its boundary. This gives
continuous representatives up to the two endpoints, even when the values outside
the string are arbitrary. In the spatial interior the representatives agree with
the unqualified derivatives used in the wave equation.
-/

noncomputable section
namespace Kirchhoff

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Strip

abbrev rect (T : ℝ) : Set (ℝ × ℝ) := Ico 0 T ×ˢ Icc 0 Real.pi

/-- Directional derivative within the time-space strip. -/
def diff (T : ℝ) (d : ℝ × ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry u) (rect T) (t, x) d

/-- A representative of the spatial derivative, continuous up to both ends. -/
abbrev dx (T : ℝ) := diff T (0, 1)

variable {u : ℝ → ℝ → ℝ} {T t x : ℝ}

theorem uniqueDiffOn : UniqueDiffOn ℝ (rect T) :=
  UniqueDiffOn.prod (uniqueDiffOn_Ico 0 T) (uniqueDiffOn_Icc Real.pi_pos)

theorem smooth_diff (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T)) (d : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (diff T d u)) (rect T) :=
  (hu.fderivWithin uniqueDiffOn (by simp)).clm_apply contDiffOn_const

theorem hasDerivWithinAt_time
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (ht : t ∈ Ico 0 T) (hx : x ∈ Icc 0 Real.pi) :
    HasDerivWithinAt (fun s => u s x) (diff T (1, 0) u t x) (Ici 0) t := by
  have h := (hu.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hs := (hasDerivWithinAt_id t (Ico 0 T)).prodMk
    (hasDerivWithinAt_const t _ x)
  have hc := h.comp_hasDerivWithinAt (t := rect T) t hs (fun _ hy => ⟨hy, hx⟩)
  exact hc.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2))

theorem hasDerivWithinAt_space
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (ht : t ∈ Ico 0 T) (hx : x ∈ Icc 0 Real.pi) :
    HasDerivWithinAt (u t) (dx T u t x) (Icc 0 Real.pi) x := by
  have h := (hu.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hs := (hasDerivWithinAt_const x (Icc 0 Real.pi) t).prodMk
    (hasDerivWithinAt_id x _)
  exact h.comp_hasDerivWithinAt x hs (fun _ hy => ⟨ht, hy⟩)

theorem hasDerivAt_space
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (ht : t ∈ Ico 0 T) (hx : x ∈ Ioo 0 Real.pi) :
    HasDerivAt (u t) (dx T u t x) x :=
  (hasDerivWithinAt_space hu ht (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

theorem velocity_eq_diff
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (ht : t ∈ Ico 0 T) (hx : x ∈ Icc 0 Real.pi) :
    velocity u t x = diff T (1, 0) u t x :=
  (hasDerivWithinAt_time hu ht hx).derivWithin (uniqueDiffOn_Ici 0 t ht.1)

theorem smooth_velocity (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T)) :
    ContDiffOn ℝ ∞ (Function.uncurry (velocity u)) (rect T) :=
  (smooth_diff hu (1, 0)).congr fun _ h => velocity_eq_diff hu h.1 h.2


theorem second_diff (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (ht : t ∈ Ico 0 T) (hx : x ∈ Icc 0 Real.pi) (d e : ℝ × ℝ) :
    diff T d (diff T e u) t x =
      fderivWithin ℝ (fderivWithin ℝ (Function.uncurry u) (rect T)) (rect T) (t, x) d e := by
  have h := (hu.fderivWithin uniqueDiffOn (m := ∞) (by simp)).differentiableOn
    (by simp) (t, x) ⟨ht, hx⟩
  change fderivWithin ℝ (fun p => fderivWithin ℝ (Function.uncurry u) (rect T) p e)
    (rect T) (t, x) d = _
  rw [fderivWithin_clm_apply (uniqueDiffOn _ ⟨ht, hx⟩) h (differentiableWithinAt_const e)]
  simp

/-- Equality of mixed derivatives also holds at the initial time and the endpoints. -/
theorem diff_comm (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (ht : t ∈ Ico 0 T) (hx : x ∈ Icc 0 Real.pi) (d e : ℝ × ℝ) :
    diff T d (diff T e u) t x = diff T e (diff T d u) t x := by
  have hp : (t, x) ∈ closure (interior (rect T)) := by
    rw [rect, interior_prod_eq, interior_Ico, interior_Icc, closure_prod_eq,
      closure_Ioo (ne_of_lt (ht.1.trans_lt ht.2)), closure_Ioo Real.pi_pos.ne]
    exact ⟨⟨ht.1, ht.2.le⟩, hx⟩
  rw [second_diff hu ht hx d e, second_diff hu ht hx e d]
  exact (hu _ ⟨ht, hx⟩).isSymmSndFDerivWithinAt
    (by simp [minSmoothness_of_isRCLikeNormedField]) uniqueDiffOn hp ⟨ht, hx⟩ d e

theorem hasDerivWithinAt_dx_time
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (ht : t ∈ Ico 0 T) (hx : x ∈ Icc 0 Real.pi) :
    HasDerivWithinAt (fun s => dx T u s x) (dx T (velocity u) t x) (Ici 0) t := by
  have hv : EqOn (Function.uncurry (velocity u)) (Function.uncurry (diff T (1, 0) u))
      (rect T) := fun _ h => velocity_eq_diff hu h.1 h.2
  apply (hasDerivWithinAt_time (smooth_diff hu (0, 1)) ht hx).congr_deriv
  rw [diff_comm hu ht hx]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
    (fderivWithin_congr' hv.symm (show (t, x) ∈ rect T from ⟨ht, hx⟩))

theorem laplacian_eq_neg_dx_dx
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T))
    (ht : t ∈ Ico 0 T) (hx : x ∈ Ioo 0 Real.pi) :
    laplacian (u t) x = -dx T (dx T u) t x := by
  have he : deriv (u t) =ᶠ[𝓝 x] dx T u t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_space hu ht hy).deriv
  exact congrArg Neg.neg
    ((hasDerivAt_space (smooth_diff hu (0, 1)) ht hx).congr_of_eventuallyEq he).deriv

theorem strain_eq_integral_dx_sq
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T)) (ht : t ∈ Ico 0 T) :
    strain (u t) = ∫ x in Ioo 0 Real.pi, dx T u t x ^ 2 := by
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun _ hx => congrArg (fun y : ℝ => y ^ 2) (hasDerivAt_space hu ht hx).deriv)

end Strip

namespace SmoothSolution

variable {T : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem continuousOn_velocity (hu : SmoothSolution u T u₀ u₁) :
    ContinuousOn (Function.uncurry (velocity u)) (Ico 0 T ×ˢ Icc 0 Real.pi) :=
  (Strip.smooth_velocity hu.smooth).continuousOn

theorem continuousOn_acceleration (hu : SmoothSolution u T u₀ u₁) :
    ContinuousOn (Function.uncurry (acceleration u)) (Ico 0 T ×ˢ Icc 0 Real.pi) :=
  (Strip.smooth_velocity (Strip.smooth_velocity hu.smooth)).continuousOn


/-- The endpoint values are constant in time. -/
theorem velocity_boundary (hu : SmoothSolution u T u₀ u₁) {t : ℝ} (ht : t ∈ Ico 0 T) :
    velocity u t 0 = 0 ∧ velocity u t Real.pi = 0 := by
  have h (x : ℝ) (he : ∀ r ∈ Ico 0 T, u r x = 0) : velocity u t x = 0 := by
    have hd : HasDerivWithinAt (fun r => u r x) 0 (Ico 0 T) t :=
      (hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_mem he ht
    exact (hd.mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2))).derivWithin
        (uniqueDiffOn_Ici 0 t ht.1)
  exact ⟨h _ fun _ hr => (hu.boundary _ hr).1, h _ fun _ hr => (hu.boundary _ hr).2⟩

end SmoothSolution
end Kirchhoff
