module

public import Kirchhoff.Cascade.EdgeMargin
public import Kirchhoff.Cascade.CutSelection

@[expose] public section

/-!
# Simultaneous spectral margins for the four active cuts

The compact neighborhoods here are chosen directly in the spaces of
active frequencies. Thus a single margin works for all later choices
of the number of generations and of the individual frequency factors.
-/

noncomputable section

namespace Kirchhoff.Cascade.CutAssembly

open Set Function Filter Modal Modal.Mark Factors MarkTemplates
open scoped Topology

variable {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
    {B : Fin 4 → Return} {V : Set Key}

/-- Select compact active neighborhoods, with uniform spectral and
angular margins on both ends of every cut. -/
theorem spectral_neighborhood (P : System a f g β E y T)
    (ha : 0 < a) (hV : ∀ i, V ∈ 𝓝 (key a false (Profile.nominal a f g i)))
    (ho : IsOpen V) (hy : ContinuousOn y V)
    (hb : ∀ k ∈ V, atSection β E k.2 (y k) ∈ (B k.1).source)
    (hh : ∀ r d i, (key a d (Profile.nominal a f g r)).2 i ≠ 0)
    (hB : ∀ r d i, MarkedFrames.Block
      (Cut.endpointTable β E a r (pair r) B y d (nominalRates a f g r) i)) :
    ∃ W : ∀ r : Fin 4, Set (Rates r),
      (∀ r, W r ∈ 𝓝 (active (Profile.nominal a f g r))) ∧
      (∀ r, IsCompact (W r)) ∧ (∀ r, W r ⊆ (P r).W) ∧
      ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ r h, h ∈ W r → ∀ d,
        (∀ i, MarkedFrames.Block (Cut.endpointTable β E a r (pair r) B y d h i)) ∧
        MarkedFrames.Margin (Cut.endpointTable β E a r (pair r) B y d h) ν ν := by
  have step (r : Fin 4) (d : Bool) :=
    Cut.eventually_endpointTable (B := B) ho hy (mem_of_mem_nhds (near_endpoints ha hV r d))
      (hb _ (mem_of_mem_nhds (near_endpoints ha hV r d)))
      (by rw [edge_nominalRates]; exact hh r d) (hB r d)
  have room (r : Fin 4) : ∃ W : Set (Rates r),
      W ∈ 𝓝 (nominalRates a f g r) ∧ IsCompact W ∧ W ⊆ (P r).W ∧
      ∀ h ∈ W, ∀ d i, ContinuousAt
        (fun w => Cut.endpointTable β E a r (pair r) B y d w i) h ∧
          MarkedFrames.Block (Cut.endpointTable β E a r (pair r) B y d h i) := by
    have hr : ∀ᶠ h in 𝓝 (nominalRates a f g r), h ∈ (P r).W := (P r).near
    have hev := hr.and
      (eventually_all.mpr (step r))
    obtain ⟨δ, hδ, hm⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hev
    exact ⟨_, Metric.closedBall_mem_nhds _ hδ, isCompact_closedBall _ _,
      fun _ h => (hm h).1, fun _ h d i => ((hm h).2 d).2 i⟩
  choose W hn hc hs hw using room
  have hall := eventually_all.mpr fun r => eventually_all.mpr fun d =>
    Cut.endpoint_margin (hc r) (fun h h' => hw r h h' d)
  refine ⟨W, hn, hc, hs, ?_⟩
  filter_upwards [hall] with ν hν r h h' d
  exact ⟨fun i => (hw r h h' d i).2, hν r d h h'⟩

end Kirchhoff.Cascade.CutAssembly
