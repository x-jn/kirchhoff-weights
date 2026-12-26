module

public import Weights.InverseTail
public import Kirchhoff.Cascade.SignedCut

@[expose] public section

/-!
# Both sides of a cut can be signed before continuation

The signs on the right act in the target frame. The change of axes and
each of the two sign actions preserve the norm. This keeps the same
parameter radius, both exponential rates and the same bound.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Modal Modal.Mark Cascade Cascade.Cut Metric BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {e : ι → ℝ}
    {p : Base ι} {μ M d : ℝ}
    {f : Base ι → ℤ →ᵇ Coords r} {l u : Base ι → Coords r}

theorem involution_derivative {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] F) (hL : ∀ x, L (L x) = x) (hn : ∀ x, ‖L x‖ = ‖x‖)
    (g : E → F) (q : E) : ‖fderiv ℝ (L ∘ g) q‖ ≤ ‖fderiv ℝ g q‖ := by
  by_cases hs : DifferentiableAt ℝ (L ∘ g) q
  · have he : L ∘ (L ∘ g) = g := funext fun x => hL (g x)
    have hg := L.differentiableAt.comp q hs
    rw [he] at hg
    rw [(L.hasFDerivAt.comp q hg.hasFDerivAt).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    rw [ContinuousLinearMap.comp_apply,hn]
    exact ContinuousLinearMap.le_opNorm _ _
  · rw [fderiv_zero_of_not_differentiableAt hs,norm_zero]
    exact norm_nonneg _

theorem TailControl.signed (h : TailControl f l u p d μ M) (b : Cut r k)
    (he : ∀ i, e i ^ 2 = 1) (hf : ∀ z, ‖b.frame z‖ = ‖z‖) :
    TailControl (b.signedPath he hf ∘ f) (b.coordSign e false ∘ l)
      (b.coordSign e true ∘ u) p d μ M := by
  have hs (n : ℤ) :
      tailAt (b.signedPath he hf ∘ f) (b.coordSign e false ∘ l) (b.coordSign e true ∘ u) n =
        b.coordSign e (atNode n) ∘ tailAt f l u n := by
    funext q
    by_cases hn : n ≤ 0
    · simp only [tailAt,markAt,ite_eq_left hn,Function.comp_apply,b.signedPath_apply,
        show atNode n = false by simp [atNode,hn],map_sub]
    · simp only [tailAt,markAt,ite_eq_right hn,Function.comp_apply,b.signedPath_apply,
        show atNode n = true by simp [atNode,lt_of_not_ge hn],map_sub]
  refine ⟨fun q hq => (h.size q hq).signed he hf,?_,?_,?_⟩
  · intro q hq q' hq'
    simp only [Function.comp_apply,← _root_.dist_eq_norm,(b.signedPath_isometry he hf).dist_eq]
    simp only [_root_.dist_eq_norm]
    exact h.ordinary q hq q' hq'
  · intro n q hq
    rw [hs]
    exact (involution_derivative _ (b.coordSign_twice he _) (b.norm_coordSign he hf _)
      _ _).trans (h.derivative n q hq)
  · intro n q hq q' hq'
    rw [hs]
    simp only [Function.comp_apply,← map_sub,b.norm_coordSign he hf]
    exact h.change n q hq q' hq'

end Kirchhoff.Weights.Inverse
