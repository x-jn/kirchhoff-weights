module

public import Weights.DomainWeakChart
public import Weights.DomainGradient

/-!
# The two first-order form domains on a manifold

Use the full graph of the distributional Riemannian gradient for the
variational Neumann condition. For the Dirichlet condition use the
graph-norm closure of the compactly supported smooth functions.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

abbrev FieldPair (d : ℕ) {M : Type*} [MeasurableSpace M] (ν : Measure M) :=
  WithLp 2 (Lp ℝ 2 ν × Fields d ν)

def scalarPart (d : ℕ) {M : Type*} [MeasurableSpace M] (ν : Measure M) :
    FieldPair d ν →L[ℝ] Lp ℝ 2 ν := WithLp.fstL 2 ℝ _ _

def fieldPart (d : ℕ) {M : Type*} [MeasurableSpace M] (ν : Measure M) :
    FieldPair d ν →L[ℝ] Fields d ν := WithLp.sndL 2 ℝ _ _

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (g : Cometric d M)
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]

def weakGraph : Submodule ℝ (FieldPair d ν) where
  carrier := {p | g.Weak ν (scalarPart d ν p) (fieldPart d ν p)}
  zero_mem' := by intro i j φ; simp
  add_mem' := by
    intro p q hp hq i j φ
    simp only [map_add,inner_add_left,hp i j φ,hq i j φ,neg_add]
  smul_mem' := by
    intro c p hp i j φ
    simp only [map_smul,real_inner_smul_left,hp i j φ,mul_neg]

theorem weakGraph_closed : IsClosed (g.weakGraph ν : Set (FieldPair d ν)) := by
  change IsClosed {p : FieldPair d ν | ∀ i j, ∀ φ : Test (coords d i).target,
    ⟪fieldPart d ν p,g.testField ν i j φ⟫ =
      -⟪scalarPart d ν p,testVal (coords d i) ν (g.divTest i j φ)⟫}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((fieldPart d ν).continuous.inner continuous_const)
    ((scalarPart d ν).continuous.inner continuous_const).neg

def compactValues (d : ℕ) [ChartedSpace (Space d) M] [IsManifold 𝓘(ℝ, Space d) ∞ M] :
    Submodule ℝ (Lp ℝ 2 ν) where
  carrier := {u | ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F ∧
    HasCompactSupport F ∧ F =ᵐ[ν] u}
  zero_mem' := ⟨0,contMDiff_const,HasCompactSupport.zero,(Lp.coeFn_zero _ _ _).symm⟩
  add_mem' := by
    rintro u v ⟨F,hF,hc,he⟩ ⟨G,hG,hc',he'⟩
    refine ⟨F+G, smooth_iff_inCoords.mpr (fun i => (smooth_inCoords hF i).add
      (smooth_inCoords hG i)), hc.add hc', ?_⟩
    filter_upwards [he,he',Lp.coeFn_add u v] with p hp hp' hv
    rw [hv,Pi.add_apply,Pi.add_apply,hp,hp']
  smul_mem' := by
    rintro c u ⟨F,hF,hc,he⟩
    refine ⟨c • F,smooth_iff_inCoords.mpr (fun i =>
      (contDiffOn_const (c := c)).smul (smooth_inCoords hF i)),
      hc.smul_left (f := fun _ => c),?_⟩
    filter_upwards [he,Lp.coeFn_smul c u] with p hp hv
    rw [hv,Pi.smul_apply,Pi.smul_apply,hp]

def testGraph : Submodule ℝ (FieldPair d ν) :=
  g.weakGraph ν ⊓ (compactValues ν d).comap (scalarPart d ν).toLinearMap

def core : Boundary → Submodule ℝ (FieldPair d ν)
  | .dirichlet => g.testGraph ν
  | .neumann => g.weakGraph ν

def form (b : Boundary) : Submodule ℝ (FieldPair d ν) :=
  (g.core ν b).topologicalClosure

theorem form_dirichlet : g.form ν .dirichlet = (g.testGraph ν).topologicalClosure := rfl

theorem form_neumann : g.form ν .neumann = g.weakGraph ν := by
  apply le_antisymm
  · exact (g.weakGraph ν).topologicalClosure_minimal le_rfl (g.weakGraph_closed ν)
  · exact (g.weakGraph ν).le_topologicalClosure

theorem form_le_weakGraph (b : Boundary) : g.form ν b ≤ g.weakGraph ν := by
  cases b
  · exact (g.testGraph ν).topologicalClosure_minimal inf_le_left (g.weakGraph_closed ν)
  · exact (g.form_neumann ν).le

theorem testGraph_le_form (b : Boundary) : g.testGraph ν ≤ g.form ν b := by
  cases b
  · exact (g.testGraph ν).le_topologicalClosure
  · rw [g.form_neumann]
    exact inf_le_left

abbrev Energy (b : Boundary) := ↥(g.form ν b)

instance energyComplete (b : Boundary) : CompleteSpace (g.Energy ν b) :=
  (g.core ν b).isClosed_topologicalClosure.completeSpace_coe

def inclusion (b : Boundary) : g.Energy ν b →L[ℝ] Lp ℝ 2 ν :=
  (scalarPart d ν).comp (g.form ν b).subtypeL

def gradient (b : Boundary) : g.Energy ν b →L[ℝ] Fields d ν :=
  (fieldPart d ν).comp (g.form ν b).subtypeL

variable {g ν} {b : Boundary}

theorem gradient_weak (u : g.Energy ν b) : g.Weak ν (g.inclusion ν b u) (g.gradient ν b u) :=
  g.form_le_weakGraph ν b u.property

theorem inclusion_injective (g : Cometric d M) (ν : Measure M) [IsFiniteMeasureOnCompacts ν]
    (b : Boundary) : Injective (g.inclusion ν b) := by
  intro u v h
  have hv := gradient_weak v
  rw [← h] at hv
  exact Subtype.ext ((WithLp.ext_iff 2).mpr (Prod.ext h ((gradient_weak u).unique hv)))

theorem energy_inner (u v : g.Energy ν b) :
    ⟪u, v⟫ = ⟪g.inclusion ν b u,g.inclusion ν b v⟫ + ⟪g.gradient ν b u,g.gradient ν b v⟫ := rfl

theorem inclusion_le (u : g.Energy ν b) : ‖g.inclusion ν b u‖ ≤ ‖u‖ := by
  have h := energy_inner u u
  simp only [real_inner_self_eq_norm_sq] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [sq_nonneg ‖g.gradient ν b u‖]

end Cometric

end Kirchhoff.Weights.Domains.Chart
