module

public import Weights.BoundaryRegular
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# From dense scalar tests to strong derivatives

We test the difference from a proposed linear approximation on a dense
set. A continuous Hilbert-space-valued differential gives a common
modulus for all unit tests in the scalar mean value inequality.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set Filter Metric
open scoped Topology RealInnerProductSpace ContDiff

variable {d : ℕ} {Ω : Set (Space d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {F : E → H Ω} {D : E → E →L[ℝ] H Ω}

/-- Evaluation against a test function, in the argument order used in the form. -/
def probe (η : Test Ω) : H Ω →L[ℝ] ℝ := innerSL ℝ η.val

theorem probe_apply (η : Test Ω) (u : H Ω) : probe η u = ⟪u,η.val⟫ :=
  real_inner_comm u η.val

theorem probe_norm (η : Test Ω) : ‖probe η‖ = ‖η.val‖ := innerSL_apply_norm ℝ η.val

theorem norm_bound_of_probes (ho : IsOpen Ω) {u : H Ω} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ η : Test Ω, ‖probe η u‖ ≤ C * ‖η.val‖) : ‖u‖ ≤ C := by
  by_cases hu : u = 0
  · simpa [hu] using hC
  have h' : ‖⟪u,u⟫‖ ≤ C * ‖u‖ := by
    refine (Test.denseRange_val ho).induction_on (p := fun v => ‖⟪u,v⟫‖ ≤ C * ‖v‖) u
      (isClosed_le ((continuous_const.inner continuous_id).norm)
        (continuous_const.mul continuous_id.norm)) ?_
    intro η
    rw [← probe_apply]
    exact h η
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq] at h'
  exact le_of_mul_le_mul_right h' (norm_pos_iff.mpr hu)

omit [NormedSpace ℝ E] in
/-- Continuity follows from continuity of the squared norm and all scalar
test pairings. This avoids operator-norm continuity of translations. -/
theorem continuousOn_of_sq_and_probes (ho : IsOpen Ω)
    (hs : ContinuousOn (fun p => ‖F p‖ ^ 2) S)
    (h : ∀ η : Test Ω, ContinuousOn (fun p => ⟪F p,η.val⟫) S) :
    ContinuousOn F S := by
  have hd (η : Test Ω) : ContinuousOn (fun p => dist (F p) η.val) S := by
    have hc : ContinuousOn
        (fun p => ‖F p‖ ^ 2 - 2 * ⟪F p,η.val⟫ + ‖η.val‖ ^ 2) S :=
      (hs.sub (continuousOn_const.mul (h η))).add continuousOn_const
    refine hc.sqrt.congr ?_
    intro p _
    dsimp only
    rw [← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  intro p hp
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨η,hη⟩ := (Test.denseRange_val ho).exists_dist_lt (F p) (half_pos hε)
  filter_upwards [(hd η p hp).eventually (gt_mem_nhds hη)] with q hq
  exact (dist_triangle_right (F q) (F p) η.val).trans_lt
    (add_halves ε ▸ add_lt_add hq hη)

theorem hasFDerivWithinAt_of_probes (ho : IsOpen Ω) (hs : Convex ℝ S)
    (hd : ContinuousOn D S) (h : ∀ y ∈ S, ∀ η : Test Ω,
      HasFDerivWithinAt (fun z => ⟪F z,η.val⟫) ((probe η).comp (D y)) S y)
    {p : E} (hp : p ∈ S) : HasFDerivWithinAt F (D p) S p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hbound⟩ := Metric.continuousWithinAt_iff.mp (hd p hp) ε hε
  let V := S ∩ ball p δ
  have hv : Convex ℝ V := hs.inter (convex_ball p δ)
  have hpV : p ∈ V := ⟨hp, mem_ball_self hδ⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ)]
    with q hq hq'
  refine norm_bound_of_probes ho (mul_nonneg hε.le (norm_nonneg _)) (fun η => ?_)
  have ht (y : E) (hy : y ∈ V) := (h y hy.1 η).mono (show V ⊆ S from inter_subset_left)
  have hb (y : E) (hy : y ∈ V) :
      ‖(probe η).comp (D y) - (probe η).comp (D p)‖ ≤ ‖η.val‖ * ε := by
    rw [← ContinuousLinearMap.comp_sub, ← probe_norm]
    have hi : ‖D y - D p‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hbound hy.1 hy.2).le
    exact ((probe η).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  have hm := hv.norm_image_sub_le_of_norm_hasFDerivWithin_le' ht hb hpV ⟨hq,hq'⟩
  rw [map_sub, map_sub, probe_apply η (F q), probe_apply η (F p)]
  rw [mul_comm _ ‖η.val‖, ← mul_assoc]
  exact hm


variable [FiniteDimensional ℝ E]

private theorem linear_of_probes (ho : IsOpen Ω) (g : E → H Ω)
    (hg : ∀ η : Test Ω, ∃ L : E →L[ℝ] ℝ, ∀ v, ⟪g v,η.val⟫ = L v) :
    ∃ L : E →L[ℝ] H Ω, ∀ v, L v = g v := by
  let M : E →ₗ[ℝ] H Ω :=
    { toFun := g
      map_add' := by
        intro u v
        apply sub_eq_zero.mp
        apply eq_zero_of_inner_test ho
        intro η
        obtain ⟨L,hL⟩ := hg η
        rw [inner_sub_left, inner_add_left, hL, hL, hL, map_add, sub_self]
      map_smul' := by
        intro r u
        apply sub_eq_zero.mp
        apply eq_zero_of_inner_test ho
        intro η
        obtain ⟨L,hL⟩ := hg η
        change ⟪g (r • u) - r • g u,η.val⟫ = 0
        rw [inner_sub_left, real_inner_smul_left, hL, hL, map_smul, smul_eq_mul, sub_self] }
  exact ⟨M.toContinuousLinearMap, fun _ => rfl⟩

/-- A derivative formula specified weakly in each direction yields one
more order of smoothness whenever the formula itself is smooth. -/
theorem smooth_succ_of_probes (ho : IsOpen Ω) (hs : Convex ℝ S)
    (hu : UniqueDiffOn ℝ S) {n : ℕ} {G : E → E → H Ω}
    (hg : ∀ v, ContDiffOn ℝ n (fun p => G p v) S)
    (h : ∀ p ∈ S, ∀ η : Test Ω, ∃ L : E →L[ℝ] ℝ,
      HasFDerivWithinAt (fun z => ⟪F z,η.val⟫) L S p ∧ ∀ v, ⟪G p v,η.val⟫ = L v) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) F S := by
  classical
  have he (p : E) : ∃ L : E →L[ℝ] H Ω, p ∈ S → ∀ v, L v = G p v := by
    by_cases hp : p ∈ S
    · have h' (η : Test Ω) : ∃ L : E →L[ℝ] ℝ, ∀ v, ⟪G p v,η.val⟫ = L v := by
        obtain ⟨L,-,hL⟩ := h p hp η
        exact ⟨L,hL⟩
      obtain ⟨M,hM⟩ := linear_of_probes ho _ h'
      exact ⟨M,fun _ => hM⟩
    · exact ⟨0,fun hp' => (hp hp').elim⟩
  choose D hD using he
  have hc : ContDiffOn ℝ n D S :=
    contDiffOn_clm_apply.mpr fun v => (hg v).congr (fun p hp => hD p hp v)
  have hd (p : E) (hp : p ∈ S) : HasFDerivWithinAt F (D p) S p := by
    refine hasFDerivWithinAt_of_probes ho hs hc.continuousOn ?_ hp
    intro y hy η
    obtain ⟨L,hL,hl⟩ := h y hy η
    have h' : (probe η).comp (D y) = L := by
      ext1 v
      rw [ContinuousLinearMap.comp_apply, probe_apply, hD y hy, hl]
    rw [h']
    exact hL
  refine contDiffOn_succ_of_fderivWithin (fun p hp => (hd p hp).differentiableWithinAt)
    (by simp) ?_
  exact hc.congr fun p hp => (hd p hp).fderivWithin (hu p hp)

end Kirchhoff.Weights.Domains.BoundaryJet
