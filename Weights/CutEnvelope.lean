module

public import Weights.CutDecay
public import Weights.CutCommon

@[expose] public section

/-!
# Section dependence and exponential bounds in physical parameters

The scalar pair varies independently of the four factor coordinates.
The same exponential bound controls values and derivatives at the
incoming and outgoing ends, with the central return included in both
bounds.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Metric Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology ContDiff BoundedContinuousFunction

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ D : ℝ}

private theorem first_norm {A Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : (ℝ × ℝ) × A → Y} {q : ℝ × ℝ} {h : A} (hc : DifferentiableAt ℝ F (q,h)) :
    ‖fderiv ℝ (fun x => F (x,h)) q‖ ≤ ‖fderiv ℝ F (q,h)‖ := by
  have he := (hc.hasFDerivAt.comp q (hasFDerivAt_prodMk_left q h)).fderiv
  change fderiv ℝ (fun x => F (x,h)) q = _ at he
  rw [he]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  change ‖(fderiv ℝ F (q,h)) (x,0)‖ ≤ ‖fderiv ℝ F (q,h)‖ * ‖x‖
  have heq : ‖(x,(0 : A))‖ = ‖x‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact ((fderiv ℝ F (q,h)).le_opNorm (x,0)).trans_eq (by rw [heq])

/-- All flight durations, including the middle one, vary smoothly in
the joint six-dimensional parameter. -/
theorem Room.smooth (H : Room X δ D) (r : Fin 4) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ) :
    let j := input a f g r
    let h := nominalRates a f g r
    ContDiffAt ℝ 2 ((X r).x ∘ j) (q,z) ∧
    ContDiffAt ℝ 2 (m.left (P r) h ∘ j) (q,z) ∧
    ContDiffAt ℝ 2 (m.right (P r) h ∘ j) (q,z) ∧
    ∀ i : ℤ, ContDiffAt ℝ 2 (fun s => (P r).b.time (Cut.tag i) (j s,(X r).x (j s) i))
      (q,z) := by
  intro j h
  have hp := closedBall_subset_closedBall (half_le_self (X r).radius.le) (H.inside r _ hq _ hz)
  have hj : ContDiffAt ℝ 2 j (q,z) := (input_smooth a f g r).contDiffAt.of_le (by simp)
  obtain ⟨hx,hl,hu⟩ := (X r).smooth _ hp
  have hc := hx.comp (q,z) hj
  refine ⟨hc,hl.comp _ hj,hu.comp _ hj,?_⟩
  intro i
  have hw := ((X r).continued _ hp).mem i
  have ht := (P r).b.smooth_time (j := Cut.tag i) hw.1
  have hi : ContDiffAt ℝ 2 (fun s => (X r).x (j s) i) (q,z) :=
    (BoundedContinuousFunction.evalCLM ℝ i : (ℤ →ᵇ Chart r) →L[ℝ] Chart r).contDiff.contDiffAt.comp _ hc
  exact (ht.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp
    (f := fun s => (j s,(X r).x (j s) i)) (q,z) (hj.prodMk hi)

/-- This is the return-index estimate in the scalar parameters. The
argument of the exponential is exactly minus the rate times the index. -/
theorem Room.decay (H : Room X δ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r, ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ, ∀ d n,
        let F := fun u => (X r).deviation d n (input a f g r (u,z))
        ‖F q‖ + ‖fderiv ℝ F q‖ ≤ C * Real.exp (-δ * n) := by
  choose C hC hdec using fun r => (X r).decay
  have hc : ∀ᶠ A in atTop, ∀ r, C r ≤ A := eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨A,hA,hA'⟩ := ((eventually_gt_atTop 0).and hc).exists
  refine ⟨A,hA,?_⟩
  intro r q hq z hz d n F
  let p := input a f g r (q,z)
  have hp := closedBall_subset_closedBall (half_le_self (X r).radius.le) (H.inside r _ hq _ hz)
  have hs := ((X r).deviation_smooth d n hp).differentiableAt (by decide)
  have he := first_norm (q := q) (h := CutReference.rates a f g r z) hs
  have hl : ‖F q‖ + ‖fderiv ℝ F q‖ ≤ (X r).size d n p :=
    add_le_add le_rfl he
  refine (hl.trans (hdec r _ hp d n)).trans ?_
  exact mul_le_mul (hA' r) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (H.rates r)) (Nat.cast_nonneg _))) (Real.exp_pos _).le hA.le

end Kirchhoff.Weights.CutReference
