module

public import Weights.CutJointGap

@[expose] public section

/-!
# Common domains for the entire family of section maps

One may center every chart at the unperturbed section point, or at the
point with the same frequencies and the original scalar parameters.
Every chart admits both choices of center for the entire smaller box.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Metric Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ D : ℝ}

def CommonDomains (X : Four m P) (η D : ℝ) : Prop :=
  ∀ r, ∀ s ∈ closedBall (center β E) η, ∀ u ∈ closedBall (center β E) η,
    (P r).b.Windows (input a f g r s) ((X r).x (input a f g r u)) D η η η η

theorem Room.common_domains (H : Room X δ D) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ CommonDomains X η D := by
  let Y := fun r s => (X r).x (input a f g r s)
  let c := center β E
  have hc (r) : ContinuousAt (Y r) c :=
    ((X r).smooth _ (mem_closedBall_self (X r).radius.le)).1.continuousAt.comp_of_eq
      (input_smooth a f g r).continuous.continuousAt rfl
  have hδ := H.positive
  have hnear : ∀ᶠ s in 𝓝 c, ∀ r, dist (Y r s) (Y r c) < δ/4 :=
    eventually_all.mpr fun r => (hc r).eventually (ball_mem_nhds (Y r c) (by positivity : 0 < δ/4))
  obtain ⟨d,hd,hs⟩ := nhds_basis_closedBall.eventually_iff.mp hnear
  let η := min d (δ/2)
  have hη : 0 < η := lt_min hd (half_pos hδ)
  have hη' : η ≤ δ := (min_le_right _ _).trans (half_le_self hδ.le)
  have close (s) (h : s ∈ closedBall c η) (r) : dist (Y r s) (Y r c) < δ/4 :=
    hs (closedBall_subset_closedBall (min_le_left _ _) h) r
  refine ⟨η,hη,hη',?_⟩
  intro r s hs' u hu
  have hsu : ‖Y r u - Y r s‖ ≤ δ/2 := by
    rw [← _root_.dist_eq_norm]
    exact (dist_triangle_right _ _ (Y r c)).trans
      ((add_le_add (close _ hu r).le (close _ hs' r).le).trans (by linarith))
  have hsplit := mem_closedBall.mp hs'
  rw [Prod.dist_eq] at hsplit
  have hq : s.1 ∈ closedBall (β,E) δ := mem_closedBall.mpr ((le_max_left _ _).trans (hsplit.trans hη'))
  have hz : s.2 ∈ closedBall (1 : Profile.Quad) δ :=
    mem_closedBall.mpr ((le_max_right _ _).trans (hsplit.trans hη'))
  have hw := (H.windows r _ hq _ hz).mono le_rfl hη.le hη' hη' hη' le_rfl
  have hdist (i : ℤ) (v : Chart r) (hv : ‖v - Y r u i‖ ≤ η) : ‖v - Y r s i‖ ≤ δ := by
    have hi := ((Y r u - Y r s).norm_coe_le_norm i).trans hsu
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Y r u i) _).trans
      ((add_le_add (hv.trans (min_le_right _ _)) hi).trans (add_halves _).le)
  exact ⟨fun i hi v hv => hw.left i hi v (hdist i v hv),
    fun v hv => hw.middle v (hdist 0 v hv),
    fun i hi v hv => hw.right i hi v (hdist i v hv)⟩

end Kirchhoff.Weights.CutReference
