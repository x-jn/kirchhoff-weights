module

public import Weights.InverseInterpolation

@[expose] public section

/-!
# Uniform projection of a smooth family of sequences

A single ball of parameters and a single cost work at every index.
The proof starts with ordinary unweighted differentiability.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Filter Metric BoundedContinuousFunction
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℤ →ᵇ F} {p : E} {C : ℝ} {good : ℤ → Prop} {θ : ℤ → ℝ}

def constPath : F →L[ℝ] (ℤ →ᵇ F) where
  toFun := BoundedContinuousFunction.const ℤ
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  cont := by
    have hi : Isometry (BoundedContinuousFunction.const ℤ (β := F)) := by
      apply Isometry.of_dist_eq
      intro y z
      rw [_root_.dist_eq_norm,_root_.dist_eq_norm]
      exact norm_const_eq (α := ℤ) (y-z)
    exact hi.continuous

def Projected (f : E → ℤ →ᵇ F) (good : ℤ → Prop) (θ : ℤ → ℝ)
    (p : E) (r M : ℝ) : Prop :=
  ∀ n, good n → ∀ q ∈ closedBall p r,
    ‖fderiv ℝ (fun z => f z n) q‖ ≤ M * θ n ∧
    ∀ u ∈ closedBall p r, ‖f q n - f u n‖ ≤ M * θ n * ‖q-u‖


theorem projection (hf : ContDiffAt ℝ 2 f p) (hC : 0 ≤ C)
    (hθ : ∀ i, 0 < θ i) (hθ' : ∀ i, θ i ≤ 1)
    (hs : ∀ᶠ q in 𝓝 p, ∀ i, good i → ‖f q i‖ ≤ C * θ i ^ 2) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ Projected f good θ p r M := by
  let H := ‖fderiv ℝ (fderiv ℝ f) p‖ + 1
  have hH : 0 ≤ H := by unfold H; positivity
  have hc : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p :=
    ((hf.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuousAt
  have he : ∀ᶠ q in 𝓝 p, ‖fderiv ℝ (fderiv ℝ f) q‖ < H := by
    let D := fderiv ℝ (fderiv ℝ f)
    have ht : ∀ᶠ q in 𝓝 p, dist (D q) (D p) < 1 :=
      hc.preimage_mem_nhds (ball_mem_nhds (D p) one_pos)
    filter_upwards [ht] with q hq
    change ‖D q‖ < ‖D p‖ + 1
    have hq' : ‖D q - D p‖ < 1 := (_root_.dist_eq_norm (D q) (D p)).symm.trans_lt hq
    exact (norm_le_norm_sub_add (D q) (D p)).trans_lt
      ((add_lt_add_left hq' _).trans_eq (add_comm ..))
  obtain ⟨d,hd,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hf.eventually (by simp)).and (he.and hs))
  let r := d/2
  have hr : 0 < r := half_pos hd
  have hrd : d = 2*r := by unfold r; ring
  rw [hrd] at hball
  have hsmooth : ∀ q ∈ closedBall p (2*r), ContDiffAt ℝ 2 f q :=
    fun _ hq => (hball hq).1
  have hder : ∀ q ∈ closedBall p (2*r), ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ H :=
    fun _ hq => (hball hq).2.1.le
  refine ⟨r,interpolationCost r C H,hr,by unfold interpolationCost; positivity,?_⟩
  intro i hi q hq
  let L : (ℤ →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ i
  have hL (y : ℤ →ᵇ F) : ‖L y‖ ≤ ‖y‖ := y.norm_coe_le_norm i
  have hi' : ∀ u ∈ closedBall p (2*r), ‖L (f u)‖ ≤ C * θ i ^ 2 :=
    fun _ hu => (hball hu).2.2 i hi
  have heq : fderiv ℝ (fun z => f z i) q = L.comp (fderiv ℝ f q) :=
    (L.hasFDerivAt.comp q ((hsmooth _ (closedBall_subset_closedBall
      (show r ≤ 2*r by linarith) hq)).differentiableAt (by decide)).hasFDerivAt).fderiv
  rw [heq]
  exact ⟨interpolate_derivative hr hC hH hsmooth hder hL (hθ i) (hθ' i) hi' hq,
    fun _ hu => interpolate_change hr hC hH hsmooth hder hL (hθ i) (hθ' i) hi' hq hu⟩

end Kirchhoff.Weights.Inverse
