module

public import Weights.ConeRay
public import Weights.BoundaryRegularSpatial
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Coordinate bounds for a directional derivative along a ray
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.Cone

open Set MeasureTheory
open scoped ContDiff Topology

variable {d : ℕ} {x v : Space d} {Ω : Set (Space d)} {f : Space d → ℝ}

theorem sum_dir (v : Space d) : ∑ i, v i • dir i = v := by
  simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,dir] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

theorem slope_sq (f : Space d → ℝ) (x v : Space d) {K : ℝ} (hv : ‖v‖ ^ 2 ≤ K) :
    (fderiv ℝ f x v) ^ 2 ≤ K * ∑ i, partialD i f x ^ 2 := by
  have he : fderiv ℝ f x v = ∑ i, v i * partialD i f x := by
    calc
      _ = fderiv ℝ f x (∑ i, v i • dir i) := by rw [sum_dir]
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,partialD]
  rw [he]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i)
    (fun i => partialD i f x)).trans ?_
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact mul_le_mul_of_nonneg_right hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem slope (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (h : ∀ s ∈ Icc (0:ℝ) 1, x + s • v ∈ Ω) :
    (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => f (x + t • v))
      (fderiv ℝ f (x + s • v) v) s) ∧
    ContinuousOn (fun s : ℝ => fderiv ℝ f (x + s • v) v) (Icc 0 1) := by
  refine ⟨?_,?_⟩
  · intro s hs
    have hF := ((hf.contDiffAt (ho.mem_nhds (h s hs))).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
    exact hF.comp_hasDerivAt s hline
  · refine ((hf.fderiv_of_isOpen (m := ∞) ho (by simp)).continuousOn.clm_apply
      (continuousOn_const (c := v))).comp ?_ ?_
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    · exact fun _ hs => h _ hs

theorem slope_moment_le (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (h : ∀ s ∈ Icc (0:ℝ) 1, x + s • v ∈ Ω) {K : ℝ} (hv : ‖v‖ ^ 2 ≤ K) (k : ℕ) :
    (∫ s in Icc (0:ℝ) 1, s ^ k * (fderiv ℝ f (x + s • v) v) ^ 2) ≤
    K * ∑ i, ∫ s in Icc (0:ℝ) 1, s ^ k * partialD i f (x + s • v) ^ 2 := by
  have hF : ContinuousOn (fun s : ℝ => s ^ k * (fderiv ℝ f (x + s • v) v) ^ 2)
      (Icc 0 1) := (continuousOn_id.pow k).mul ((slope ho hf h).2.pow 2)
  have hi : ∀ i ∈ Finset.univ, Integrable (fun s : ℝ => s ^ k * partialD i f (x + s • v) ^ 2)
      (volume.restrict (Icc 0 1)) := by
    intro i _
    apply ContinuousOn.integrableOn_Icc
    have hl : Continuous (fun s : ℝ => x + s • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (continuousOn_id.pow k).mul
      ((((BoundaryJet.partialD_smooth ho hf i).continuousOn.comp
        hl.continuousOn (fun _ hs => h _ hs))).pow 2)
  rw [← integral_finsetSum _ hi,← integral_const_mul]
  refine setIntegral_mono_on hF.integrableOn_Icc
    ((integrable_finsetSum _ hi).const_mul K) measurableSet_Icc ?_
  intro s hs
  rw [← Finset.mul_sum,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (slope_sq f _ v hv) (pow_nonneg hs.1 k)

end Kirchhoff.Weights.Domains.Cone
