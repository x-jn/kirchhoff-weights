module

public import Weights.BoundaryRegularModelIntrinsic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-!
# Strong smoothness in the actual Hilbert graph norm

The graph is a closed subspace of the Hilbert product of two copies of
the ambient space. Orthogonal projection supplies a globally defined
curve into this subspace without changing the prescribed values on J.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
  {q T ε : ℝ} {J : Set ℝ} {P Q D : ℝ → E} {γ φ : ℝ → ℝ}

def powerGraphResidual (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (hq : 0 ≤ q) :
    WithLp 2 (E × E) →L[ℝ] E :=
  let C := (shiftedInverse_unit hA hn).calculus
  (C (shiftPower hq)).comp (WithLp.sndL 2 ℝ E E) -
    (C (complementPower hq)).comp (WithLp.fstL 2 ℝ E E)

def powerGraph (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (hq : 0 ≤ q) :
    Submodule ℝ (WithLp 2 (E × E)) :=
  (powerGraphResidual hA hn hq).ker

instance powerGraph_complete (hq : 0 ≤ q) : CompleteSpace (powerGraph hA hn hq) :=
  (powerGraphResidual hA hn hq).isClosed_ker.completeSpace_coe

theorem mem_powerGraph (hq : 0 ≤ q) (z : WithLp 2 (E × E)) :
    z ∈ powerGraph hA hn hq ↔ HasSpectralPower hA hn q z.fst z.snd := by
  rw [hasSpectralPower_iff hA hn hq,← sub_eq_zero]
  rfl

theorem powerGraph_norm_sq (hq : 0 ≤ q) (z : powerGraph hA hn hq) :
    ‖z‖ ^ 2 = ‖z.val.fst‖ ^ 2 + ‖z.val.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z.val

theorem SmoothSpectralCurve.graph (h : SmoothSpectralCurve hA hn J P) (hq : 0 ≤ q) :
    ∃ X : ℝ → powerGraph hA hn hq,
      ContDiffOn ℝ ∞ X J ∧ EqOn (fun t => (X t).val.fst) P J := by
  obtain ⟨Y,hs,he⟩ := h.2 q hq
  let K := powerGraph hA hn hq
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  let z (t : ℝ) := L (P t,Y t)
  have hz : ContDiffOn ℝ ∞ z J :=
    L.toContinuousLinearMap.contDiff.contDiffOn.comp (h.1.prodMk hs) (mapsTo_univ _ _)
  refine ⟨fun t => K.orthogonalProjectionOnto (z t),
    K.orthogonalProjectionOnto.contDiff.contDiffOn.comp hz (mapsTo_univ _ _),?_⟩
  intro t ht
  have hm : z t ∈ K := (mem_powerGraph hq _).mpr (he t ht)
  have hp : K.orthogonalProjectionOnto (z t) = ⟨z t,hm⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨z t,hm⟩ : K)
  exact congrArg (fun w : K => w.val.fst) hp

theorem smoothSpectralCurve_iff_graph :
    SmoothSpectralCurve hA hn J P ↔
      ∀ q : ℝ, ∀ hq : 0 ≤ q, ∃ X : ℝ → powerGraph hA hn hq,
        ContDiffOn ℝ ∞ X J ∧ EqOn (fun t => (X t).val.fst) P J := by
  refine ⟨fun h _ hq => h.graph hq,fun h => ⟨?_,?_⟩⟩
  · obtain ⟨X,hs,he⟩ := h 0 le_rfl
    let L := (WithLp.fstL 2 ℝ E E).comp (powerGraph hA hn (q := 0) le_rfl).subtypeL
    exact (L.contDiff.contDiffOn.comp hs (mapsTo_univ _ _)).congr he.symm
  · intro q hq
    obtain ⟨X,hs,he⟩ := h q hq
    let L := (WithLp.sndL 2 ℝ E E).comp (powerGraph hA hn hq).subtypeL
    refine ⟨fun t => (X t).val.snd,L.contDiff.contDiffOn.comp hs (mapsTo_univ _ _),?_⟩
    intro t ht
    rw [← he ht]
    exact (mem_powerGraph hq _).mp (X t).property

/-- Failure of the strong joint limit in D(A^(1/2)) × H itself. -/
theorem IntrinsicOutcome.no_energy_trace (h : IntrinsicOutcome hA hn γ φ ε T P Q D) :
    ∃ X : ℝ → powerGraph hA hn (q := 1/2) (by norm_num),
      ContDiffOn ℝ ∞ X (Ico 0 T) ∧ EqOn (fun t => (X t).val.fst) P (Ico 0 T) ∧
      ∀ x v, ¬ Tendsto (fun t => (X t,Q t)) (𝓝[<] T) (𝓝 (x,v)) := by
  obtain ⟨hT,_,_,_,hp,_,_,_,_,_,hb⟩ := h
  have hq : (0 : ℝ) ≤ 1/2 := by norm_num
  obtain ⟨X,hs,he⟩ := hp.graph hq
  refine ⟨X,hs,he,?_⟩
  intro x v ht
  let L := (WithLp.sndL 2 ℝ E E).comp (powerGraph hA hn hq).subtypeL
  obtain ⟨Y,hY,hl⟩ := hb.1
  have hL : (L ∘ X) =ᶠ[𝓝[<] T] Y := by
    filter_upwards [Ico_mem_nhdsLT hT] with t h'
    have hz := (mem_powerGraph hq _).mp (X t).property
    have he' : (X t).val.fst = P t := he h'
    rw [he'] at hz
    exact hz.unique (hY t h')
  exact hl (L x) v ⟨((L.continuous.tendsto x).comp ht.fst_nhds).congr' hL,ht.snd_nhds⟩

end Kirchhoff.Weights
