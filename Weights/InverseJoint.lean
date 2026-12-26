module

public import Weights.InverseSource
public import Kirchhoff.Dynamics.ParameterBounds

@[expose] public section

/-!
# Joint estimates in the energy, frequency and section variables

Only the ideal map needs differentiability. For a perturbed map the
inputs are the differences of four values with the passive variables
and energy fixed in the two actual trajectories.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Set Filter Metric ParameterBounds
open scoped Topology ContDiff

variable {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A common compact set for the reference sections, with a uniform
joint neighborhood on which to evaluate the trial trajectories. -/
structure Joint (K : Set (P × E)) (R C : ℝ) (f : P → E → F) : Prop where
  value : Bound K R C (Function.uncurry f)
  first : Bound K R C (Function.uncurry (D f))

variable {K : Set (P × E)} {f : P → E → F} {g : E → F} {R C r η δ : ℝ}
    {p q q' : P} {z x y : E}

theorem Joint.mono {R' C' : ℝ} (h : Joint K R C f)
    (hR : R' ≤ R) (hC : C ≤ C') : Joint K R' C' f :=
  ⟨h.value.mono hR hC,h.first.mono hR hC⟩

theorem joint_finite [ProperSpace (P × E)] {J : Type*} [Finite J]
    {K : J → Set (P × E)} {f : J → P → E → F} (hk : ∀ j, IsCompact (K j))
    (hs : ∀ j, ∀ w ∈ K j, ContDiffAt ℝ ∞ (Function.uncurry (f j)) w) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ j, Joint (K j) R C (f j) := by
  let G (j : J) (w : P × E) := (f j w.1 w.2, D (f j) w.1 w.2)
  obtain ⟨R,C,hr,hc,h⟩ := finite_bounds (F := G) hk
    (fun j w hw => (hs j w hw).prodMk (smooth_D (hs j w hw)))
  exact ⟨R,C,hr,hc,fun j => ⟨(h j).fst,(h j).snd⟩⟩


omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem joint_dist (hq : ‖q-p‖ ≤ r) (hx : ‖x-z‖ ≤ r) :
    ‖(q,x) - (p,z)‖ ≤ r := by
  rw [Prod.norm_def]
  exact max_le hq hx

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem joint_mem (hz : (p,z) ∈ K) (hr : r ≤ R)
    (hq : ‖q-p‖ ≤ r) (hx : ‖x-z‖ ≤ r) : (q,x) ∈ cthickening R K := by
  apply closedBall_subset_cthickening hz
  rw [mem_closedBall,dist_eq_norm]
  exact (joint_dist hq hx).trans hr

theorem Joint.smooth (h : Joint K R C f) (hw : (q,x) ∈ cthickening R K) :
    DifferentiableAt ℝ (f q) x :=
  ((h.value.smooth _ hw).differentiableAt (by decide)).comp x
    ((differentiableAt_const q).prodMk differentiableAt_id)

theorem Joint.parameter (h : Joint K R C f)
    (h₁ : (q,x) ∈ cthickening R K) (h₂ : (q',x) ∈ cthickening R K) :
    ‖f q x - f q' x‖ ≤ C * ‖q-q'‖ := by
  have hx := h.value.change _ h₁ _ h₂
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub] at hx
  change ‖f q x - f q' x‖ ≤ C * max ‖q-q'‖ ‖x-x‖ at hx
  rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)] at hx
  exact hx

theorem Joint.variation (h : Joint K R C f) (hC : 0 ≤ C)
    (hz : (p,z) ∈ K) (hr : r ≤ R) (hq : ‖q-p‖ ≤ r) (hx : ‖x-z‖ ≤ r) (hy : ‖y-z‖ ≤ r)
    (hm : ‖(g y-g x)-(f q y-f q x)‖ ≤ η * ‖y-x‖) (hδ : C*r+η ≤ δ) :
    Variation g x y (fderiv ℝ (f p) z) δ := by
  have hx' : x ∈ closedBall z r := by rwa [mem_closedBall,dist_eq_norm]
  have hy' : y ∈ closedBall z r := by rwa [mem_closedBall,dist_eq_norm]
  have hz' : (p,z) ∈ cthickening R K := self_subset_cthickening K hz
  have hs (v : E) (hv : v ∈ segment ℝ x y) : ‖v-z‖ ≤ r := by
    rw [← dist_eq_norm,← mem_closedBall]
    exact (convex_closedBall z r).segment_subset hx' hy' hv
  refine ⟨f q,C*r,η,hδ,fun v hv => h.smooth (joint_mem hz hr hq (hs v hv)),?_,hm⟩
  intro v hv
  exact (h.first.change _ (joint_mem hz hr hq (hs v hv)) _ hz').trans
    (mul_le_mul_of_nonneg_left (joint_dist hq (hs v hv)) hC)

end Kirchhoff.Weights.Inverse
