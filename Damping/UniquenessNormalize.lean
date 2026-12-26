module

public import Damping.UniquenessTerminal
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Normalizing a spectral solution in the full graph topology

The argument uses the first-order equations for both u and v. No
division by the frequency occurs, even for the displacement at zero.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J K : Set ℝ} {b k d T : ℝ} {p q r s : Y → E}
  {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

private theorem scaled_density {w : ℝ} (hw : 0 ≤ w) (k d : ℝ) (x z : E) :
    density w (k • x) (d • z) ≤ (k ^ 2 + d ^ 2) * density w x z := by
  unfold density
  rw [smul_comm w k, norm_smul, norm_smul d, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, mul_left_comm (k ^ 2 + d ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith only [mul_nonneg (sq_nonneg k) (sq_nonneg ‖z‖),
    mul_nonneg (sq_nonneg d) (sq_nonneg ‖w • x‖)]

theorem InDomain.smul_pair (h : InDomain ν ω p q)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (k d : ℝ) :
    InDomain ν ω (fun y => k • p y) (fun y => d • q y) := by
  have hx : AEStronglyMeasurable (fun y => k • p y) ν :=
    aestronglyMeasurable_const.smul h.measU
  have hz : AEStronglyMeasurable (fun y => d • q y) ν :=
    aestronglyMeasurable_const.smul h.measV
  refine ⟨hx, hz, ?_, ?_⟩
  · simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h.disp.const_mul (k ^ 2)
  · have hh : AEStronglyMeasurable (fun y => 1 + ω y) ν :=
      aestronglyMeasurable_const.add hmω.aestronglyMeasurable
    refine (h.weighted.const_mul (k ^ 2 + d ^ 2)).mono_nonneg
      (hh.mul (((hmω.aestronglyMeasurable.smul hx).norm.pow 2).add (hz.norm.pow 2)))
      (Eventually.of_forall fun y => Regularity.density_nonneg (hω y) _ _)
      (Eventually.of_forall fun y => scaled_density (hω y) k d _ _)

private theorem scaled_graph (hp : InDomain ν ω p q) (hr : InDomain ν ω r s)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (k d : ℝ) :
    (∫ y, ‖k • p y - k • r y‖ ^ 2 +
      density (ω y) (k • p y - k • r y) (d • q y - d • s y) ∂ν) ≤
    (k ^ 2 + d ^ 2) * ∫ y, ‖p y - r y‖ ^ 2 +
      density (ω y) (p y - r y) (q y - s y) ∂ν := by
  rw [← integral_const_mul]
  apply integral_mono
    (Regularity.integrable_graph_diff (hp.smul_pair hmω hω k d) (hr.smul_pair hmω hω k d) hω hmω)
    ((Regularity.integrable_graph_diff hp hr hω hmω).const_mul _)
  intro y
  dsimp only
  rw [← smul_sub, ← smul_sub, mul_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg d)) (sq_nonneg _))
    (scaled_density (hω y) k d _ _)

theorem scaled_strain (ν : Measure Y) (ω : Y → ℝ) (p : Y → E) (k : ℝ) :
    strain ν ω (fun y => k • p y) = k ^ 2 * strain ν ω p := by
  unfold strain
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_comm (ω y) k, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem scaled_acceleration (w g c k b : ℝ) (X Z : E) :
    (k * b⁻¹) • b⁻¹ • ((-(w * c)) • (w • X) - (2 * g) • Z) =
    (-(w * ((b ^ 2)⁻¹ * c))) • (w • k • X) - (2 * (b⁻¹ * g)) • ((k * b⁻¹) • Z) := by
  simp only [smul_sub, smul_smul]
  congr 2 <;> ring

private theorem scale_modal {w r : ℝ} {c : ℝ → ℝ} {X Z : E} {x z : ℝ → E}
    (h : IsModal J 0 w r c X Z x z) (htime : MapsTo (fun t => t / b) K J) (k : ℝ) :
    IsModal K 0 w (b⁻¹ * r) (fun t => (b ^ 2)⁻¹ * c (t / b))
      (k • X) ((k * b⁻¹) • Z) (fun t => k • x (t / b))
      (fun t => (k * b⁻¹) • z (t / b)) := by
  have hd (t : ℝ) : HasDerivWithinAt (fun r => r / b) b⁻¹ K t := by
    simpa using (hasDerivWithinAt_id t K).div_const b
  refine ⟨by simp [h.initialU], by simp [h.initialV], ?_, ?_⟩
  · intro t ht
    have hd₁ := h.du (t / b) (htime ht)
    have hx := (hd₁.scomp_of_eq (h := fun r : ℝ => r / b) t (hd t) htime rfl).const_smul k
    rw [smul_smul] at hx
    exact hx
  · intro t ht
    have hd₂ := h.dv (t / b) (htime ht)
    have hz := (hd₂.scomp_of_eq (h := fun r : ℝ => r / b) t (hd t) htime rfl).const_smul (k * b⁻¹)
    rw [scaled_acceleration] at hz
    exact hz

/-- A linear change of clock and amplitude for the original coefficient
law, valid on every interval mapped into the source interval. -/
theorem IsSolution.rescale_pair (h : IsSolution ν ω g m J 0 u₀ v₀ u v)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hk : k ≠ 0)
    (hK : 0 ∈ K) (htime : MapsTo (fun t => t / b) K J) :
    IsSolution ν ω (fun y => b⁻¹ * g y) (fun x => (b ^ 2)⁻¹ * m (x / k ^ 2)) K 0
      (fun y => k • u₀ y) (fun y => (k * b⁻¹) • v₀ y)
      (fun t y => k • u (t / b) y) (fun t y => (k * b⁻¹) • v (t / b) y) := by
  refine ⟨hK, fun t ht => (h.domain _ (htime ht)).smul_pair hmω hω _ _, ?_, ?_⟩
  · intro t ht
    have hc : Continuous (fun t : ℝ => t / b) := continuous_id.div_const _
    have hs := (hc.continuousWithinAt (x := t)).tendsto_nhdsWithin htime
    have ht' := ((h.cont _ (htime ht)).comp hs).const_mul (k ^ 2 + (k * b⁻¹) ^ 2)
    rw [mul_zero] at ht'
    apply squeeze_zero' _ _ ht'
    · exact Eventually.of_forall fun s => integral_nonneg fun y =>
        add_nonneg (sq_nonneg _) (Regularity.density_nonneg (hω y) _ _)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact scaled_graph (h.domain _ (htime hs)) (h.domain _ (htime ht)) hmω hω _ _
  · have he : (fun t => (b ^ 2)⁻¹ * m (strain ν ω (fun y => k • u (t / b) y) / k ^ 2)) =
        fun t => (b ^ 2)⁻¹ * m (strain ν ω (u (t / b))) := by
      funext t
      rw [scaled_strain, mul_div_cancel_left₀ _ (pow_ne_zero 2 hk)]
    filter_upwards [h.modes] with y hy
    rw [he]
    exact scale_modal hy htime k

/-- In particular the normalized problem with elastic term β + strain
and damping √β γ produces the original one with elastic term 1 + strain. -/
theorem IsSolution.normalization {β : ℝ} (hβ : 0 < β)
    (h : IsSolution ν ω (fun y => Real.sqrt β * g y) (fun x => β + x)
      (Ico 0 T) 0 u₀ v₀ u v)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) :
    IsSolution ν ω g (fun x => 1 + x) (Ico 0 (Real.sqrt β * T)) 0
      (fun y => (Real.sqrt β)⁻¹ • u₀ y) (fun y => β⁻¹ • v₀ y)
      (fun t y => (Real.sqrt β)⁻¹ • u (t / Real.sqrt β) y)
      (fun t y => β⁻¹ • v (t / Real.sqrt β) y) := by
  have hb := Real.sqrt_pos.mpr hβ
  have ht : MapsTo (fun t => t / Real.sqrt β) (Ico 0 (Real.sqrt β * T)) (Ico 0 T) :=
    fun _ h => ⟨div_nonneg h.1 hb.le, (div_lt_iff₀' hb).mpr h.2⟩
  have ha : (Real.sqrt β)⁻¹ * (Real.sqrt β)⁻¹ = β⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt hβ.le]
  have hg : (fun y => (Real.sqrt β)⁻¹ * (Real.sqrt β * g y)) = g := by
    funext y
    rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  have hm : (fun x : ℝ => (Real.sqrt β ^ 2)⁻¹ * (β + x / ((Real.sqrt β)⁻¹ ^ 2))) =
      (fun x => 1 + x) := by
    funext x
    rw [inv_pow, Real.sq_sqrt hβ.le, div_inv_eq_mul]
    field_simp
  have hs := h.rescale_pair hmω hω (inv_ne_zero hb.ne')
    (left_mem_Ico.mpr (mul_pos hb h.start.2)) ht
  rw [hg, hm, ha] at hs
  exact hs

end Damping.Local
