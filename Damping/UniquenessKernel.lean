module

public import Damping.LocalModes
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Displacement on the nullspace

The weighted energy cannot detect a displacement at zero frequency.
Recovering it explicitly also shows why we retain the equation for the
unscaled displacement in the definition of a modal solution.
-/

noncomputable section

open Set MeasureTheory

namespace Damping.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b g : ℝ} {u₀ v₀ : E} {u v : ℝ → E} {c : ℝ → ℝ} {J : Set ℝ}

/-- Exact motion on the kernel. The primitive form includes zero damping
and has no division by the damping rate. -/
theorem IsModal.kernel (h : IsModal J a 0 g c u₀ v₀ u v)
    (hJ : J.OrdConnected) (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    u b = u₀ + (∫ s in a..b, Real.exp (-(2 * g) * (s - a))) • v₀ ∧
    v b = Real.exp (-(2 * g) * (b - a)) • v₀ := by
  let f := fun s => Real.exp (-(2 * g) * (s - a))
  let U := fun t => u₀ + (∫ s in a..t, f s) • v₀
  let V := fun t => f t • v₀
  have hs : Icc a b ⊆ J := hJ.out ha hb
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ : IsModal (Icc a b) a 0 g (fun _ => 0) u₀ v₀ u v := by
    refine ⟨h.initialU,h.initialV,fun t ht => (h.du t (hs ht)).mono hs,?_⟩
    intro t ht
    simpa using (h.dv t (hs ht)).mono hs
  have h₂ : IsModal (Icc a b) a 0 g (fun _ => 0) u₀ v₀ U V := by
    refine ⟨by simp [U], by simp [V, f], ?_, ?_⟩
    · intro t _
      have hF : HasDerivAt (fun s => ∫ r in a..s, f r) (f t) t :=
        intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
          hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
      exact ((hF.smul_const v₀).const_add u₀).hasDerivWithinAt
    · intro t _
      have hV := ((((hasDerivAt_id t).sub_const a).const_mul (-(2 * g))).exp).smul_const v₀
      simpa [V, f, smul_smul, mul_comm] using
        (hV.hasDerivWithinAt (s := Icc a b))
  exact h₁.unique h₂ continuousOn_const b (right_mem_Icc.mpr hab)

/-- For zero damping the displacement is affine on the kernel. -/
theorem IsModal.free_kernel (h : IsModal J a 0 0 c u₀ v₀ u v)
    (hJ : J.OrdConnected) (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    u b = u₀ + (b - a) • v₀ ∧ v b = v₀ := by
  simpa using h.kernel hJ ha hb hab

/-- The same pointwise reconstruction holds outside a fixed null set for
every spectral solution. -/
theorem IsSolution.kernel {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {ω g : Y → ℝ} {m : ℝ → ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}
    (h : IsSolution ν ω g m J a u₀ v₀ u v) (hJ : J.OrdConnected) :
    ∀ᵐ y ∂ν, ω y = 0 → ∀ t ∈ J, a ≤ t →
      u t y = u₀ y + (∫ s in a..t, Real.exp (-(2 * g y) * (s - a))) • v₀ y ∧
      v t y = Real.exp (-(2 * g y) * (t - a)) • v₀ y := by
  filter_upwards [h.modes] with y hy hω t ht hat
  rw [hω] at hy
  exact hy.kernel hJ h.start ht hat

end Damping.Local
