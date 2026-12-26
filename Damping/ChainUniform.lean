module

public import Damping.ChainWord
public import Damping.ChainInput
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Uniform detuning tests on a word

The compact set can contain every choice of one chart point per row and
all allowed bounded slow variables. The proof uses signs on the whole
boxes. The length of the itinerary and the number of its changes are
absent from the bound.
-/

noncomputable section
namespace Damping.Chain
open Kirchhoff Kirchhoff.Certificate Kirchhoff.Certificate.Symbolic Kirchhoff.Itinerary
open Metric Set Filter
open scoped Topology

theorem uniform_test {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    (w : AllRows) (P : Word) (j : Fin 2)
    (d : X → ℝ) (A : X → Node → Packet)
    (h : ∀ x ∈ K, d x = 0 ∧ ContinuousAt d x ∧
      ∃ z : Node → Plane, Physical.Boxed P z ∧
        ∀ i ∈ P.nodes, ContinuousAt (fun y => A y i) x ∧
          Packet.nominal (rowC j (z i)) (rowD j (z i)) (A x i)) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ → Packet.test (d y) (Packet.word (A y) P.nodes) := by
  let S := {x | Packet.test (d x) (Packet.word (A x) P.nodes)}
  have hsub : K ⊆ interior S := by
    intro x hx
    obtain ⟨hd, hc, z, hz, ha⟩ := h x hx
    have hw := Packet.word_nominal (P := A x) (C := fun i => rowC j (z i))
      (D := fun i => rowD j (z i)) (l := P.nodes) (fun i hi => (ha i hi).2)
    have hs := row_signs w P z hz j
    have ht := Packet.test_of_nominal hw hs.1 hs.2
    rw [mem_interior_iff_mem_nhds]
    exact Packet.test_near hc
      (Packet.continuousAt_word (P := A) (l := P.nodes) (fun i hi => (ha i hi).1))
      (hd.symm ▸ ht)
  obtain ⟨δ,hδ,hc⟩ := hK.exists_thickening_subset_open isOpen_interior hsub
  exact ⟨δ,hδ,fun x hx y hy => interior_subset (hc (mem_thickening_iff.mpr ⟨x,hx,hy⟩))⟩

end Damping.Chain
