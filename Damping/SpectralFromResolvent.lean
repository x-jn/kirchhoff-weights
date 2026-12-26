module

public import Damping.SpectralModel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-!
# Restoring the frequency from the bounded resolvent

With r the multiplier of (1 + A)⁻¹, the frequency is √(r⁻¹ − 1).
The point r = 1 corresponds to the zero mode and must be retained.
-/
noncomputable section
open Set MeasureTheory Filter
namespace Damping.Spectral
variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [MeasurableSpace Y] {ν : Measure Y}

def frequency (r : ℝ) : ℝ := Real.sqrt (r⁻¹ - 1)

@[simp] theorem frequency_one : frequency 1 = 0 := by simp [frequency]

theorem frequency_sq {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    frequency r ^ 2 = r⁻¹ - 1 := by
  apply Real.sq_sqrt
  exact sub_nonneg.mpr ((one_le_inv₀ hr).mpr hr')

theorem frequency_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (x z : E) :
    r • (x + z) = x ↔ z = frequency r ^ 2 • x := by
  rw [frequency_sq hr hr', sub_smul, one_smul]
  constructor
  · intro h
    have hp := congrArg (fun w : E => r⁻¹ • w) h
    rw [inv_smul_smul₀ hr.ne'] at hp
    rw [← hp, add_sub_cancel_left]
  · intro h
    rw [h, add_comm x, sub_add_cancel, smul_inv_smul₀ hr.ne']

/-- Restoring the entire unbounded multiplication graph from the resolvent. -/
theorem from_resolvent {A : H →ₗ.[𝕜] H} {R : H →L[𝕜] H}
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {r : Y → ℝ}
    (hR : ∀ x z : H, (x,z) ∈ A.graph ↔ R (x+z) = x)
    (hU : ∀ x : H, ∀ᵐ y ∂ν, U (R x) y = r y • U x y)
    (hm : Measurable r) (hb : ∀ᵐ y ∂ν, r y ∈ Ioc 0 1) :
    Represents A U (fun y => frequency (r y)) := by
  refine ⟨(hm.inv.sub measurable_const).sqrt, fun y => Real.sqrt_nonneg _, ?_⟩
  intro x z
  have hf : ∀ᵐ y ∂ν, U (R (x+z)) y = r y • (U x y + U z y) := by
    filter_upwards [hU (x+z), Lp.coeFn_add (U x) (U z)] with y he ha
    rw [he, map_add, ha]
    rfl
  rw [hR]
  constructor
  · intro he
    filter_upwards [hf, hb] with y hy hby
    exact (frequency_iff hby.1 hby.2 _ _).mp (hy.symm.trans (by rw [he]))
  · intro he
    apply U.injective
    apply Lp.ext
    filter_upwards [hf, hb, he] with y hy hby hey
    exact hy.trans ((frequency_iff hby.1 hby.2 _ _).mpr hey)

end Damping.Spectral
