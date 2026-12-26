module

public import Damping.ArcsComparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Comparison for a forced scalar differential inequality

On [0,t] add the remaining forcing B (G(t) - G(s)) to the unknown.
The resulting function is a subsolution of the unforced inequality.
-/

noncomputable section

namespace Damping.Arcs

open Set MeasureTheory

variable {P Q G g : ℝ → ℝ} {A B t T : ℝ}

theorem forced_growth_bound
    (hP : ∀ s ∈ Icc 0 T, HasDerivWithinAt P (Q s) (Icc 0 T) s)
    (hG : ∀ s ∈ Icc 0 T, HasDerivWithinAt G (g s) (Icc 0 T) s)
    (hG₀ : G 0 = 0) (hmono : MonotoneOn G (Icc 0 T))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hQ : ∀ s ∈ Icc 0 T, Q s ≤ A * P s + B * g s)
    (ht : t ∈ Icc 0 T) : P t ≤ Real.exp (A*t) * (P 0 + B * G t) := by
  let f := fun s => P s + B * (G t - G s)
  let k := fun s => Q s - B * g s
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hf : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (k s) (Icc 0 t) s := by
    intro s hs
    have h := (hasDerivWithinAt_const s (Icc 0 T) (G t)).sub (hG s (hsub hs))
    refine (((hP s (hsub hs)).add (h.const_mul B)).mono hsub).congr_deriv ?_
    unfold k
    ring
  have hk : ∀ s ∈ Icc 0 t, k s ≤ A * f s := by
    intro s hs
    have hle := hmono (hsub hs) ht hs.2
    have hpos := mul_nonneg hB (sub_nonneg.mpr hle)
    exact (sub_le_iff_le_add.mpr (hQ s (hsub hs))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpos) hA)
  simpa only [f,hG₀,sub_self,mul_zero,add_zero,sub_zero] using
    growth_bound hf hk (right_mem_Icc.mpr ht.1)

theorem affine_growth_bound
    (hP : ∀ s ∈ Icc 0 T, HasDerivWithinAt P (Q s) (Icc 0 T) s)
    (hzero : P 0 = 0) (h₀ : ∀ s ∈ Icc 0 T, 0 ≤ P s)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hQ : ∀ s ∈ Icc 0 T, Q s ≤ A * P s + B)
    (ht : t ∈ Icc 0 T) : P t ≤ Real.exp ((A+1)*T) * B := by
  let f := fun s => P s + B
  have hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (Q s) (Icc 0 T) s := by
    intro s hs
    exact ((hP s hs).add (hasDerivWithinAt_const s (Icc 0 T) B)).congr_deriv (add_zero _)
  have hg : ∀ s ∈ Icc 0 T, Q s ≤ (A+1) * f s := by
    intro s hs
    unfold f
    linarith [hQ s hs,h₀ s hs,mul_nonneg hA hB]
  have h := growth_bound hf hg ht
  simp only [f,hzero,zero_add] at h
  refine ((le_add_of_nonneg_right hB).trans h).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))) hB

/-- A continuous nonnegative function on [0,T] has a monotone primitive
with a derivative relative to [0,T], including both endpoints. -/
theorem exists_monotone_primitive (hT : 0 ≤ T) (hc : ContinuousOn g (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ g t) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧ MonotoneOn G (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt G (g t) (Icc 0 T) t := by
  let p := fun t : ℝ => max 0 (min t T)
  let k := g ∘ p
  have hk : Continuous k := by
    refine hc.comp_continuous (f := p) (by unfold p; fun_prop) ?_
    exact fun t => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  let F := fun t => ∫ s in (0:ℝ)..t, k s
  have hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (g t) (Icc 0 T) t := by
    intro t ht
    have he : k t = g t := by simp [k,p,min_eq_left ht.2,max_eq_right ht.1]
    rw [← he]
    exact (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
      hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).hasDerivWithinAt
  refine ⟨F, by simp [F], ?_, hF⟩
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
  · exact fun t ht => (hF t ht).continuousWithinAt
  · exact fun t ht => (hF t (interior_subset ht)).mono interior_subset
  · exact fun t ht => hpos t (interior_subset ht)

end Damping.Arcs
