module

public import Kirchhoff.Gevrey.ArcStabilityOrbit
public import Kirchhoff.Gevrey.OrbitBandNominal
public import Kirchhoff.Gevrey.OrbitBandVariation

@[expose] public section

/-!
# Physical band regularity from active variation and arc stability

A fixed tolerance for the adjacent-arc estimate suffices. The cost paid
by the actual transfer is proportional to the active variation, including
the scheduled slow term only once at each chronological source.
-/

noncomputable section
namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Filter
open Stationary (activeCost activeCost_nonneg tol_le_activeCost activeCost_bound)

variable {B : Box} {K : ℕ} {p : Pattern B K}

theorem adjacent_matrices (p : Pattern B K) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ o in Orbit.large p, AdjacentMatrices o M := by
  obtain ⟨L,_,hl⟩ := nominal_bound p
  obtain ⟨C,hC,hc⟩ := ArcStability.adjacent_stability p L
  have hm := mul_nonneg (pairFactor_nonneg B K) hC.le
  refine ⟨pairFactor B K * C + 1, add_pos_of_nonneg_of_pos hm zero_lt_one, ?_⟩
  filter_upwards [hl, (Orbit.tendsto_J p).eventually (hc 1 zero_lt_one)]
    with o hn ho s t u hst htu hs ht i hi
  have hd := activeCost_nonneg o s t
  have h := ho o rfl s t u hst htu hs ht (activeCost o s t) hd
    (tol_le_activeCost o s t)
    (fun i hi => by rw [norm_sub_rev]; exact activeCost_bound o s t i hi)
    (hn s t u hst htu hs ht)
  apply (transfer_diff o hst htu h.coefficient h.duration i hi).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd

theorem regular_of_tv (p : Pattern B K) (htv : Stationary.TV p) : Regular p :=
  regular ⟨htv, adjacent_matrices p⟩

#print axioms regular_of_tv

end Kirchhoff.Gevrey.PhysicalBand
