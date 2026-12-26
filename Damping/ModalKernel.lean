module

public import Damping.LocalDefs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Recovery of the displacement on the spectral kernel

The displacement is recovered by integration at every frequency, including
zero. On the kernel one can solve the velocity equation with an integrating
factor. No division by the damping coefficient is needed. All times use
one exceptional set of spectral measure zero.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Modal

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Y]
    {J : Set ℝ} {a b g ω : ℝ} {c : ℝ → ℝ} {u₀ v₀ : E} {u v : ℝ → E}

/-- The integrated velocity recovers the displacement also when the
differentiated displacement vanishes identically. -/
theorem displacement (h : Local.IsModal J a ω g c u₀ v₀ u v)
    (hab : a ≤ b) (hsub : Icc a b ⊆ J) :
    IntervalIntegrable v volume a b ∧ u b = u₀ + ∫ t in a..b, v t := by
  have hv : ContinuousOn v (Icc a b) :=
    fun t ht => (h.dv t (hsub ht)).continuousWithinAt.mono hsub
  have hu : ContinuousOn u (Icc a b) :=
    fun t ht => (h.du t (hsub ht)).continuousWithinAt.mono hsub
  have hint := hv.intervalIntegrable_of_Icc (μ := volume) hab
  have heq : (∫ t in a..b, v t) = u b - u a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hu ?_ hint
    intro t ht
    exact (h.du t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
  exact ⟨hint, by rw [heq, h.initialU, add_sub_cancel]⟩

/-- Exact velocity at zero frequency, allowing zero damping. -/
theorem kernel_velocity (h : Local.IsModal J a 0 g c u₀ v₀ u v)
    (hab : a ≤ b) (hsub : Icc a b ⊆ J) :
    v b = Real.exp (-(2 * g * (b - a))) • v₀ := by
  let p (t : ℝ) := Real.exp (2 * g * (t - a))
  let w (t : ℝ) := p t • v t
  have hd (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt w 0 J t := by
    have hp : HasDerivWithinAt p (p t * (2 * g)) J t := by
      simpa only [p, mul_one] using
        ((((hasDerivAt_id' t).sub_const a).const_mul (2 * g)).exp.hasDerivWithinAt
          (s := J))
    have hv : HasDerivWithinAt v (-((2 * g) • v t)) J t := by
      simpa only [zero_smul, smul_zero, zero_sub] using h.dv t ht
    simpa only [w, Pi.smul_apply, smul_neg, smul_smul, neg_add_cancel] using! hp.smul hv
  have hc : ContinuousOn w (Icc a b) :=
    fun t ht => (hd t (hsub ht)).continuousWithinAt.mono hsub
  have hconst : (∫ _t in a..b, (0 : E)) = w b - w a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc ?_
      intervalIntegrable_const
    intro t ht
    exact (hd t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
  have hw : p b • v b = v₀ := by
    have hba : w b = w a := sub_eq_zero.mp (hconst.symm.trans (by simp))
    calc
      p b • v b = w a := hba
      _ = v₀ := by simp [w, p, h.initialV]
  rw [← hw, smul_smul]
  simp [p, ← Real.exp_add]

variable {ν : Measure Y} {freq γ : Y → ℝ} {m : ℝ → ℝ}
    {U₀ V₀ : Y → E} {U V : ℝ → Y → E}

/-- Kernel and displacement formulas on the whole forward trajectory,
with one exceptional set for all times. -/
theorem displacement_ae (hs : Local.IsSolution ν freq γ m J a U₀ V₀ U V)
    (hJ : J.OrdConnected) :
    ∀ᵐ y ∂ν, ∀ t ∈ J, a ≤ t →
      IntervalIntegrable (fun s => V s y) volume a t ∧
      U t y = U₀ y + (∫ s in a..t, V s y) ∧
      (freq y = 0 → V t y = Real.exp (-(2 * γ y * (t - a))) • V₀ y) := by
  refine hs.modes.mono ?_
  intro y hy t ht hat
  have hsub := hJ.out hs.start ht
  obtain ⟨hint, hdisp⟩ := displacement hy hat hsub
  refine ⟨hint, hdisp, ?_⟩
  intro hz
  rw [hz] at hy
  exact kernel_velocity hy hat hsub

end Damping.Modal
