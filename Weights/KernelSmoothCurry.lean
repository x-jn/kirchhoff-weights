module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth parameter dependence in the uniform norm

Continuous restriction to an arbitrary compact parameter space preserves
every finite order of differentiability in the remaining variables.
The first derivative estimate uses the same ball for all parameters.
-/

@[expose] public section

noncomputable section
namespace Kirchhoff.Weights.KernelSmooth

open Set Filter Metric
open scoped ContDiff Topology ENat

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Evaluation of a family of linear maps in a common direction. -/
def applyFamily : C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K, F) := by
  let B : C(K, E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(K, F) :=
    LinearMap.mk₂ ℝ
      (fun (g : C(K, E →L[ℝ] F)) (v : E) =>
        (⟨fun k => g k v, g.continuous.clm_apply continuous_const⟩ : C(K, F)))
      (by intros; ext1; rfl)
      (by intros; ext1; rfl)
      (by intro g x y; ext1 k; exact map_add (g k) x y)
      (by intro a g x; ext1 k; exact map_smul (g k) a x)
  refine LinearMap.mkContinuous₂ (E := C(K, E →L[ℝ] F)) (F := E) (G := C(K, F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) B 1 ?_
  intro g v
  rw [one_mul]
  refine (ContinuousMap.norm_le (B g v) (mul_nonneg (norm_nonneg g) (norm_nonneg v))).mpr ?_
  intro k
  exact ((g k).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (g.norm_coe_le_norm k) (norm_nonneg _))

@[simp] theorem applyFamily_apply (g : C(K, E →L[ℝ] F)) (v : E) (k : K) :
    applyFamily g v k = g k v := rfl

/-- A continuous family of pointwise derivatives differentiates a map
into the continuous functions with their supremum norm. -/
theorem hasFDerivAt_family {f : E → C(K, F)} {g : E → C(K, E →L[ℝ] F)}
    (hg : Continuous g) (hfg : ∀ x k, HasFDerivAt (fun y => f y k) (g x k) x) (x : E) :
    HasFDerivAt f (applyFamily (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt (x := x) (ball_mem_nhds (g x) hε))
  filter_upwards [ball_mem_nhds x hr] with z hz
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro k
  have hb : ∀ y ∈ ball x r, ‖g y k - g x k‖ ≤ ε := by
    intro y hy
    have he : dist (g y) (g x) ≤ ε := (mem_ball.mp (hr' hy)).le
    have hk := (ContinuousMap.dist_apply_le_dist (f := g y) (g := g x) k).trans he
    simpa only [dist_eq_norm] using! hk
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun y => f y k) (f' := fun y => g y k) (φ := g x k)
    (fun y _ => (hfg y k).hasFDerivWithinAt) hb (mem_ball_self hr) hz

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Restrict the second variable along a continuous map from K. -/
def compactCurry {f : E × D → F} (hf : Continuous f) (ι : C(K, D)) (x : E) : C(K, F) :=
  ⟨fun k => f (x, ι k), hf.comp (continuous_const.prodMk ι.continuous)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompactSpace K] [NormedSpace ℝ D] in
@[simp] theorem compactCurry_apply {f : E × D → F} (hf : Continuous f)
    (ι : C(K, D)) (x : E) (k : K) : compactCurry hf ι x k = f (x, ι k) := rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompactSpace K] [NormedSpace ℝ D] in
theorem continuous_compactCurry {f : E × D → F} (hf : Continuous f) (ι : C(K, D)) :
    Continuous (compactCurry hf ι) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (hf.comp
    (continuous_fst.prodMk (ι.continuous.comp continuous_snd)))

private theorem contDiff_compactCurry_nat (n : ℕ) {f : E × D → F}
    (hf : ContDiff ℝ n f) (ι : C(K, D)) :
    ContDiff ℝ n (compactCurry hf.continuous ι) := by
  induction n generalizing F with
  | zero =>
    generalize he : compactCurry hf.continuous ι = b
    rw [Nat.cast_zero, contDiff_zero, ← he]
    exact continuous_compactCurry _ _
  | succ n ih =>
    generalize he : compactCurry hf.continuous ι = b
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt, ← he]
    obtain ⟨g, hg, hd⟩ := contDiff_succ_iff_hasFDerivAt.mp
      (show ContDiff ℝ (↑n + 1) f from by simpa only [Nat.cast_succ] using hf)
    let d : E × D → E →L[ℝ] F := fun p => (g p).comp (ContinuousLinearMap.inl ℝ E D)
    have hdc : ContDiff ℝ n d := hg.clm_comp contDiff_const
    have hG := ih hdc
    refine ⟨applyFamily ∘ compactCurry hdc.continuous ι,
      applyFamily.contDiff.comp hG, ?_⟩
    intro x
    refine hasFDerivAt_family hG.continuous ?_ x
    intro y k
    exact (hd (y, ι k)).comp y (hasFDerivAt_prodMk_left y (ι k))

/-- Uniform differentiability up to any finite order or smoothness. -/
theorem contDiff_compactCurry {n : ℕ∞} {f : E × D → F}
    (hf : ContDiff ℝ n f) (ι : C(K, D)) :
    ContDiff ℝ n (compactCurry hf.continuous ι) := by
  rw [contDiff_iff_forall_nat_le]
  exact fun m hm => contDiff_compactCurry_nat m ((contDiff_iff_forall_nat_le.mp hf) m hm) ι

end Kirchhoff.Weights.KernelSmooth
