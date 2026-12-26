module

public import Damping.UniquenessNormalize

@[expose] public section

/-!
# Changing the frequency scale in the full graph topology

The shift of the frequency by a positive factor b is reversed by
multiplying displacement by b and evaluating at t/b. Velocity has
no amplitude factor. The graph estimate works for b and its inverse
and retains the undifferentiated displacement, including at zero.
-/

noncomputable section
namespace Damping.Local

open Set MeasureTheory Filter
open scoped Topology

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J K : Set ℝ} {b : ℝ} {p q r s : Y → E}
  {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

def dilationBound (b : ℝ) := b^2 + 1 + b⁻¹

theorem dilation_density (hb : 0 < b) {w : ℝ} (hw : 0 ≤ w) (x z : E) :
    density w (b • x) z ≤ dilationBound b * density (b*w) x z := by
  have h₁ : 1 ≤ dilationBound b := by
    unfold dilationBound
    linarith only [sq_nonneg b, (inv_pos.mpr hb).le]
  have h₂ : b⁻¹ ≤ dilationBound b :=
    le_add_of_nonneg_left (add_nonneg (sq_nonneg _) zero_le_one)
  rw [density,density,smul_comm w b,mul_smul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_add,mul_one]
  refine add_le_add h₁ ?_
  exact (inv_mul_cancel_left₀ hb.ne' w).symm.le.trans
    (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hb.le hw))

theorem InDomain.dilate (h : InDomain ν (fun y => b * ω y) p q)
    (hb : 0 < b) (hm : Measurable ω) (hw : ∀ y, 0 ≤ ω y) :
    InDomain ν ω (fun y => b • p y) q := by
  have hx : AEStronglyMeasurable (fun y => b • p y) ν :=
    aestronglyMeasurable_const.smul h.measU
  refine ⟨hx,h.measV,?_,?_⟩
  · simpa only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] using h.disp.const_mul (b^2)
  have hv : AEStronglyMeasurable (fun y => 1 + ω y) ν :=
    aestronglyMeasurable_const.add hm.aestronglyMeasurable
  exact (h.weighted.const_mul (dilationBound b)).mono_nonneg
    (hv.mul (((hm.aestronglyMeasurable.smul hx).norm.pow 2).add (h.measV.norm.pow 2)))
    (Eventually.of_forall fun y => Regularity.density_nonneg (hw y) _ _)
    (Eventually.of_forall fun y => dilation_density hb (hw y) _ _)

theorem dilation_graph (hp : InDomain ν (fun y => b * ω y) p q)
    (hr : InDomain ν (fun y => b * ω y) r s)
    (hb : 0 < b) (hm : Measurable ω) (hw : ∀ y, 0 ≤ ω y) :
    (∫ y, ‖b • p y - b • r y‖ ^ 2 +
      density (ω y) (b • p y - b • r y) (q y - s y) ∂ν) ≤
      dilationBound b * ∫ y, ‖p y - r y‖ ^ 2 +
        density (b * ω y) (p y - r y) (q y - s y) ∂ν := by
  rw [← integral_const_mul]
  apply integral_mono
    (Regularity.integrable_graph_diff (hp.dilate hb hm hw) (hr.dilate hb hm hw) hw hm)
    ((Regularity.integrable_graph_diff hp hr (fun y => mul_nonneg hb.le (hw y))
      (measurable_const.mul hm)).const_mul _)
  intro y
  dsimp only
  rw [← smul_sub,mul_add,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hd : b^2 ≤ dilationBound b := by
    unfold dilationBound
    linarith only [(inv_pos.mpr hb).le]
  exact add_le_add (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
    (dilation_density hb (hw y) _ _)

theorem dilation_strain (ν : Measure Y) (ω : Y → ℝ) (p : Y → E) (b : ℝ) :
    strain ν ω (fun y => b • p y) = strain ν (fun y => b * ω y) p := by
  unfold strain
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_comm (ω y) b,mul_smul]

private theorem dilation_modal {w r : ℝ} {c : ℝ → ℝ} {X Z : E} {x z : ℝ → E}
    (h : IsModal J 0 (b*w) (b*r) c X Z x z) (hb : 0 < b)
    (htime : MapsTo (fun t => t / b) K J) :
    IsModal K 0 w r (fun t => c (t/b)) (b • X) Z
      (fun t => b • x (t/b)) (fun t => z (t/b)) := by
  have hd (t : ℝ) : HasDerivWithinAt (fun t => t / b) b⁻¹ K t := by
    simpa using (hasDerivWithinAt_id t K).div_const b
  refine ⟨by simp [h.initialU], by simp [h.initialV], ?_, ?_⟩
  · intro t ht
    have hx := ((h.du _ (htime ht)).scomp_of_eq
      (h := fun u : ℝ => u / b) t (hd t) htime rfl).const_smul b
    rw [smul_inv_smul₀ hb.ne'] at hx
    exact hx
  intro t ht
  have hz := (h.dv _ (htime ht)).scomp_of_eq
    (h := fun u : ℝ => u / b) t (hd t) htime rfl
  refine hz.congr_deriv ?_
  simp only [smul_sub,smul_smul]
  congr 2 <;> field_simp

theorem IsSolution.dilate (h : IsSolution ν (fun y => b * ω y) (fun y => b * g y)
    m J 0 u₀ v₀ u v) (hb : 0 < b) (hm : Measurable ω) (hw : ∀ y, 0 ≤ ω y)
    (hK : 0 ∈ K) (htime : MapsTo (fun t => t / b) K J) :
    IsSolution ν ω g m K 0 (fun y => b • u₀ y) v₀
      (fun t y => b • u (t/b) y) (fun t => v (t/b)) := by
  refine ⟨hK,fun t ht => (h.domain _ (htime ht)).dilate hb hm hw,?_,?_⟩
  · intro t ht
    have hc : Continuous (fun t : ℝ => t / b) := continuous_id.div_const _
    have hs := (hc.continuousWithinAt (x := t)).tendsto_nhdsWithin htime
    have ht' := ((h.cont _ (htime ht)).comp hs).const_mul (dilationBound b)
    rw [mul_zero] at ht'
    apply squeeze_zero' _ _ ht'
    · exact Eventually.of_forall fun _ => integral_nonneg fun y =>
        add_nonneg (sq_nonneg _) (Regularity.density_nonneg (hw y) _ _)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact dilation_graph (h.domain _ (htime hs)) (h.domain _ (htime ht)) hb hm hw
  filter_upwards [h.modes] with y hy
  simp only [dilation_strain]
  exact dilation_modal hy hb htime

end Damping.Local
