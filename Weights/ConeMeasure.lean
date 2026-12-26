module

public import Weights.ConeGeometry
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrals on an inward cone

The compact set of velocities is fixed as the apex moves. The positive
part of each ray lies in the local L² patch U. The apex itself only has
to lie in the open domain Ω. This lets us use ordinary differentiation
at the apex without imposing any regularity at a boundary point.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.Cone

open Set MeasureTheory Filter Metric
open scoped Pointwise

variable {d : ℕ} {x : Space d} {D Ω U : Set (Space d)} {f : Space d → ℝ}

/-- A compact family of inward rays. -/
structure Rays (x : Space d) (D Ω U : Set (Space d)) : Prop where
  compact : IsCompact D
  sub : U ⊆ Ω
  apex : x ∈ Ω
  inside : ∀ v ∈ D, ∀ s ∈ Ioc (0:ℝ) 1, x + s • v ∈ U

/-- Squared integral with radial weight. -/
def moment (x : Space d) (D : Set (Space d)) (k : ℕ) (f : Space d → ℝ) : ℝ :=
  ∫ v in D, ∫ s in Icc (0:ℝ) 1, s ^ k * f (x + s • v) ^ 2

namespace Rays

theorem mem (h : Rays x D Ω U) {v : Space d} (hv : v ∈ D) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    x + s • v ∈ Ω := by
  rcases hs.1.eq_or_lt with he|he
  · rw [← he,zero_smul,add_zero]
    exact h.apex
  · exact h.sub (h.inside v hv s ⟨he,hs.2⟩)

/-- Dilation and translation of Lebesgue measure give the factor s^d. -/
theorem slice (h : Rays x D Ω U) {a : H U} (ha : f =ᵐ[μ U] a) {s : ℝ}
    (hs : s ∈ Ioc (0:ℝ) 1) :
    s ^ d * (∫ v in D, f (x + s • v) ^ 2) ≤ ‖a‖ ^ 2 := by
  have hsub : (x + ·) '' (s • D) ⊆ U := by
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact h.inside _ hv _ hs
  have ha' : (fun z => f z ^ 2) =ᵐ[μ U] (fun z => a z ^ 2) :=
    ha.mono fun _ he => congrArg (· ^ 2) he
  have hi : IntegrableOn (fun z => f z ^ 2) U :=
    (Lp.memLp a).integrable_sq.congr ha'.symm
  have ht := (measurePreserving_add_left volume x).setIntegral_image_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding (fun z => f z ^ 2) (s • D)
  have hnorm : (∫ z in U, f z ^ 2) = ‖a‖ ^ 2 := by
    rw [integral_congr_ae ha',← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [RCLike.inner_apply,conj_trivial,sq]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => f (x + z) ^ 2) D hs.1,
    finrank_euclideanSpace_fin,smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero d hs.1.ne'),
    ← ht,← hnorm]
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => @hsub _)

/-- The terminal slice. -/
theorem last (h : Rays x D Ω U) {a : H U} (ha : f =ᵐ[μ U] a) :
    (∫ v in D, f (x + v) ^ 2) ≤ ‖a‖ ^ 2 := by
  simpa only [one_pow,one_mul,one_smul] using
    h.slice ha (s := 1) ⟨zero_lt_one,le_rfl⟩

theorem integrable (h : Rays x D Ω U) (hf : ContinuousOn f Ω) (k : ℕ) :
    Integrable (fun p : Space d × ℝ => p.2 ^ k * f (x + p.2 • p.1) ^ 2)
      ((volume.restrict D).prod (volume.restrict (Icc 0 1))) := by
  rw [Measure.prod_restrict]
  apply ContinuousOn.integrableOn_compact (h.compact.prod isCompact_Icc)
  have hl : Continuous (fun p : Space d × ℝ => x + p.2 • p.1) :=
    continuous_const.add (continuous_snd.smul continuous_fst)
  have hm : MapsTo (fun p : Space d × ℝ => x + p.2 • p.1) (D ×ˢ Icc 0 1) Ω :=
    fun _ hp => h.mem hp.1 hp.2
  exact (continuous_snd.pow k).continuousOn.mul ((hf.comp hl.continuousOn hm).pow 2)

/-- After d gains in the radial weight one can bound the whole moment
by the local L² norm, independently of the apex. -/
theorem high (h : Rays x D Ω U) (hf : ContinuousOn f Ω) {a : H U}
    (ha : f =ᵐ[μ U] a) {k : ℕ} (hk : d ≤ k) :
    moment x D k f ≤ ‖a‖ ^ 2 := by
  have hi := h.integrable hf k
  unfold moment
  rw [integral_integral_swap (f := fun v s => s ^ k * f (x + s • v) ^ 2) hi,
    integral_Icc_eq_integral_Ioc]
  have hir : IntegrableOn (fun s : ℝ => ∫ v in D, s ^ k * f (x + s • v) ^ 2) (Icc 0 1) :=
    hi.integral_prod_right
  calc
    _ ≤ ∫ _ in Ioc (0:ℝ) 1, ‖a‖ ^ 2 := by
      refine setIntegral_mono_on (hir.mono_set Ioc_subset_Icc_self) (integrableOn_const)
        measurableSet_Ioc ?_
      intro s hs
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs.1.le hs.2 hk)
        (integral_nonneg fun _ => sq_nonneg _)).trans (h.slice ha hs)
    _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul]

end Rays
end Kirchhoff.Weights.Domains.Cone
