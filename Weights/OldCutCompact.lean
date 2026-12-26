module

public import Kirchhoff.Cascade.CutWindows

@[expose] public section

/-!
# Uniform compactness of the tagged returns on a parameter set

The orbit is a continuous family in the supremum norm. The local
compact bundles supplied by the cut trap any limit of visits, even
when the index approaches an end of the bilateral orbit.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Modal Modal.Mark Filter Set Metric BoundedContinuousFunction
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
variable {S : Set (Cut.Base ι)} {x : Cut.Base ι → ℤ →ᵇ Coords r} {b : Cut r k}

/-- The branch tag is fixed before taking the closure. -/
def visitsOn (S : Set (Cut.Base ι)) (x : Cut.Base ι → ℤ →ᵇ Coords r) (j : Fin 3) :=
  closure {z : Params r | z.1 ∈ S ∧ ∃ n, Cut.tag n = j ∧ z.2 = x z.1 n}

theorem visit_mem {p : Cut.Base ι} (hp : p ∈ S) {n : ℤ} {j : Fin 3} (hn : Cut.tag n = j) :
    (p,x p n) ∈ visitsOn S x j := subset_closure ⟨hp,n,hn,rfl⟩

theorem compact_on (hS : IsCompact S) (hx : ContinuousOn x S) (j : Fin 3) :
    IsCompact (visitsOn S x j) := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hx
  refine (hS.prod (isCompact_closedBall (0 : Coords r) C)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ (hS.isClosed.prod isClosed_closedBall))
  rintro z ⟨hz,n,_,hn⟩
  refine ⟨hz,?_⟩
  rw [mem_closedBall, dist_zero_right, hn]
  exact ((x z.1).norm_coe_le_norm n).trans (hC z.1 hz)

theorem inside_on (hS : IsCompact S) (hx : ∀ p ∈ S, ContinuousAt x p)
    (hin : ∀ p ∈ S, ∀ j, Cut.visits p (x p) j ⊆ b.source j) (j : Fin 3) :
    visitsOn S x j ⊆ b.source j := by
  intro z hz
  have hs : visitsOn S x j ⊆ Prod.fst ⁻¹' S :=
    closure_minimal (fun _ h => h.1) (hS.isClosed.preimage continuous_fst)
  obtain ⟨K,R,hR,hK,hnear⟩ :=
    Cut.compact_bundle (P := id) (hin z.1 (hs hz)) continuousAt_id (hx _ (hs hz))
  apply (hK j).2
  rw [← (hK j).1.isClosed.closure_eq]
  apply mem_closure_iff_nhds.mpr
  intro V hV
  obtain ⟨w,⟨hw,h⟩,_,n,hn,he⟩ :=
    mem_closure_iff_nhds.mp hz _ (inter_mem hV (continuousAt_fst hnear))
  refine ⟨w,hw,?_⟩
  rw [← hn]
  exact h n w.2 (by rw [he,sub_self,norm_zero]; exact hR.le)

end Kirchhoff.Weights.Old
