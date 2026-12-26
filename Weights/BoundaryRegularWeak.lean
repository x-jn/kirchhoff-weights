module

public import Weights.BoundaryRegularTransport

/-!
# Pullback in both energy spaces

The divergence identity for transformed test fields follows by testing
against compactly supported smooth functions twice. This avoids any
density assertion for smooth functions in the Neumann energy space.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet.Change

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} (c : Change Ω)

/-- A row of the pulled-back gradient. -/
def row (g : Grad Ω) (i : Fin d) : H Ω :=
  ∑ j, mult Ω (dx c.φ i j) (c.R (g j))

theorem row_continuous (i : Fin d) : Continuous (fun g => c.row g i) :=
  continuous_finsetSum _ fun j _ =>
    (mult Ω (dx c.φ i j)).continuous.comp
      (c.R.continuous.comp (PiLp.continuous_apply _ _ j))

theorem row_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (η : Test Ω) (i : Fin d) : c.row η.grad i = ((c.pullTest η).der i).val := by
  have h (j : Fin d) : mult Ω (dx c.φ i j) (c.R (η.grad j)) =ᵐ[μ Ω]
      fun x => dx c.φ i j x * partialD j η.f (c.φ x) := by
    refine (mult_ae ho hb (smooth_dx c.smooth i j).continuous _).trans ?_
    filter_upwards [c.R_rep ho hb (η.grad_ae j)] with x hx
    exact congrArg (dx c.φ i j x * ·) hx
  apply Lp.ext
  unfold row
  refine (Lp.coeFn_fun_finsetSum _ _).trans <| EventuallyEq.trans ?_
    ((c.pullTest η).der i).val_ae.symm
  filter_upwards [ae_all_iff.mpr h] with x hx
  refine (Finset.sum_congr rfl (fun j _ => hx j)).trans ?_
  exact (partialD_comp (η.smooth.differentiable (by simp) (c.φ x))
    (c.smooth.differentiable (by simp) x) i).symm

def rowTest (η : Test Ω) (i j : Fin d) : Test Ω :=
  c.pushTest (multTest (smooth_dx c.smooth i j) η)

theorem row_adjoint (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (g : Grad Ω) (η : Test Ω) (i : Fin d) :
    ⟪c.row g i, η.val⟫ = ∑ j, ⟪g j, (c.rowTest η i j).val⟫ := by
  unfold row
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rowTest
  rw [← c.adjoint_test ho hb, multTest_val ho hb,
    mult_symmetric ho hb (smooth_dx c.smooth i j).continuous]

/-- The divergence rule as an L² identity, obtained by duality. -/
theorem divergence_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (η : Test Ω) (i : Fin d) :
    ∑ j, ((c.rowTest η i j).der j).val = (c.pushTest (η.der i)).val := by
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_test ho
  intro θ
  rw [inner_sub_left, sub_eq_zero, real_inner_comm, real_inner_comm θ.val (c.pushTest _).val,
    ← c.adjoint_test ho hb, ← c.pullTest_val ho hb, inner_sum]
  have h := c.row_adjoint ho hb θ.grad η i
  rw [c.row_test ho hb, Test.by_parts] at h
  have h' (j : Fin d) : ⟪θ.grad j, (c.rowTest η i j).val⟫ =
      -⟪θ.val, ((c.rowTest η i j).der j).val⟫ :=
    θ.by_parts (c.rowTest η i j) j
  simp only [h', Finset.sum_neg_distrib, neg_inj] at h
  exact h.symm

theorem row_weak (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : H Ω} {g : Grad Ω} (h : IsWeakGradient u g) :
    IsWeakGradient (c.R u) (WithLp.toLp 2 (c.row g)) := by
  intro η i
  change ⟪c.row g i, η.val⟫ = _
  rw [c.row_adjoint ho hb, c.adjoint_test ho hb, ← c.divergence_test ho hb, inner_sum]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => h (c.rowTest η i j) j

def pullPair (w : Pair Ω) : Pair Ω :=
  WithLp.toLp 2 (c.R (valueMap Ω w), WithLp.toLp 2 (c.row (gradientMap Ω w)))

theorem pullPair_continuous : Continuous c.pullPair := by
  have hg : Continuous (fun w => c.row (gradientMap Ω w)) :=
    continuous_pi fun i => (c.row_continuous i).comp (gradientMap Ω).continuous
  exact (WithLp.prod_continuous_toLp 2 _ _).comp <|
    (c.R.continuous.comp (valueMap Ω).continuous).prodMk
      ((PiLp.continuous_toLp 2 _).comp hg)

theorem pullPair_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (η : Test Ω) :
    c.pullPair η.pair = (c.pullTest η).pair := by
  refine (WithLp.ext_iff 2).mpr (Prod.ext (c.pullTest_val ho hb η).symm ?_)
  apply PiLp.ext
  exact c.row_test ho hb η

theorem pullPair_mem (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {b : Boundary} {w : Pair Ω} (h : w ∈ gradientSpace Ω b) :
    c.pullPair w ∈ gradientSpace Ω b := by
  cases b with
  | neumann =>
    rw [gradientSpace_neumann] at h ⊢
    exact c.row_weak ho hb h
  | dirichlet =>
    rw [gradientSpace_dirichlet] at h ⊢
    have hc : IsClosed (c.pullPair ⁻¹' ((testGraph Ω).topologicalClosure : Set (Pair Ω))) :=
      (testGraph Ω).isClosed_topologicalClosure.preimage c.pullPair_continuous
    refine closure_minimal (s := (testGraph Ω : Set (Pair Ω))) ?_ hc h
    rintro _ ⟨η,rfl⟩
    exact (testGraph Ω).le_topologicalClosure ⟨c.pullTest η,(c.pullPair_test ho hb η).symm⟩

variable {b : Boundary}

/-- Both realizations of the form domain are preserved by the same formula. -/
def action (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : EnergySpace Ω b) : EnergySpace Ω b :=
  ⟨c.pullPair u, c.pullPair_mem ho hb u.property⟩

theorem embedding_action (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : EnergySpace Ω b) :
    embedding Ω b (c.action ho hb u) = c.R (embedding Ω b u) := rfl

theorem gradient_action (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : EnergySpace Ω b) (i : Fin d) :
    gradient Ω b (c.action ho hb u) i = c.row (gradient Ω b u) i := rfl

theorem action_left (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : EnergySpace Ω b) : c.symm.action ho hb (c.action ho hb u) = u := by
  apply embedding_injective ho b
  exact c.R_left ho hb (embedding Ω b u)

theorem R_mult (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {a : Space d → ℝ} (ha : Continuous a) (u : H Ω) :
    c.R (mult Ω a u) = mult Ω (a ∘ c.φ) (c.R u) := by
  apply Lp.ext
  refine (c.R_rep ho hb (mult_ae ho hb ha u)).trans <| EventuallyEq.trans ?_
    (mult_ae ho hb (ha.comp c.smooth.continuous) (c.R u)).symm
  filter_upwards [c.R_ae ho hb u] with x hx
  exact congrArg (a (c.φ x) * ·) hx.symm

theorem R_gradient_inv (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : EnergySpace Ω b) (i : Fin d) :
    c.R (gradient Ω b (c.symm.action ho hb u) i) =
      ∑ j, mult Ω (dx c.ψ i j ∘ c.φ) (gradient Ω b u j) := by
  rw [c.symm.gradient_action ho hb, row, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [c.R_mult ho hb (smooth_dx c.symm.smooth i j).continuous, c.R_right ho hb]
  rfl

end Kirchhoff.Weights.Domains.BoundaryJet.Change
