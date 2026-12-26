module

public import Damping.SpectralScale
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# Exact invariance of the dissipation integral

Time is shortened by b, while the original damping vector is the
dilated one divided by b. The cancellation holds on the full half-open
lifespan and requires no terminal values.
-/

noncomputable section
namespace Damping.Spectral.Dilation

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} {f : ℝ → ℝ} {D Q : ℝ → H}

theorem rate_integral (hb : 0 < b) (hi : IntegrableOn f (Ico 0 T)) :
    IntegrableOn (fun t => b⁻¹ * f (t/b)) (Ico 0 (b*T)) ∧
    (∫ t in Ico 0 (b*T), b⁻¹ * f (t/b)) = ∫ t in Ico 0 T, f t := by
  let G := (Ico 0 T).indicator f
  have he : (fun t => G (t/b)) =
      (Ico 0 (b*T)).indicator (fun t => f (t/b)) := by
    funext t
    have ht : t/b ∈ Ico (0:ℝ) T ↔ t ∈ Ico (0:ℝ) (b*T) := by
      rw [mem_Ico,mem_Ico,le_div_iff₀ hb,zero_mul,div_lt_iff₀' hb]
    simp only [G,indicator,ht]
  have hg : Integrable G := (integrable_indicator_iff measurableSet_Ico).mpr hi
  have hgi := hg.comp_div hb.ne'
  have heq := Measure.integral_comp_div G b
  rw [he,integrable_indicator_iff measurableSet_Ico] at hgi
  rw [he,integral_indicator measurableSet_Ico,abs_of_pos hb,smul_eq_mul] at heq
  refine ⟨hgi.const_mul _,?_⟩
  rw [integral_const_mul,heq,inv_mul_cancel_left₀ hb.ne']
  exact integral_indicator measurableSet_Ico

theorem loss (hb : 0 < b) (hD : ContDiffOn ℝ ∞ D (Ico 0 T))
    (hi : IntegrableOn (fun t => ⟪D t,Q t⟫_ℝ) (Ico 0 T)) :
    ContDiffOn ℝ ∞ (fun t => b⁻¹ • D (t/b)) (Ico 0 (b*T)) ∧
    IntegrableOn (fun t => ⟪b⁻¹ • D (t/b),Q (t/b)⟫_ℝ) (Ico 0 (b*T)) ∧
    (∫ t in Ico 0 (b*T), ⟪b⁻¹ • D (t/b),Q (t/b)⟫_ℝ) = ∫ t in Ico 0 T, ⟪D t,Q t⟫_ℝ := by
  refine ⟨contDiffOn_const.smul
    (hD.comp (contDiffOn_id.div_const b) (fun _ ht => SpectralTail.scaled_time_mem hb ht)),?_⟩
  simpa only [real_inner_smul_left] using rate_integral hb hi

end Damping.Spectral.Dilation
