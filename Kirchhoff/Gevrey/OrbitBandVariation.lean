module

public import Kirchhoff.Gevrey.OrbitBandCells
public import Kirchhoff.Gevrey.StationaryOrbitData
public import Kirchhoff.Gevrey.ArcStabilityData

@[expose] public section

/-!
# Variation of actual transfers on the deep parts of the two half stays

The chronological sources used by consecutive observed matrices form
an injective subset of the deep active steps. Thus the same variation
estimate applies after reversal, with no charge for a repeated source
or an unused endpoint.
-/

noncomputable section
namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Filter Finset
open Stationary (mark atNode pairSource pairSource_spec activeCost activeCost_nonneg)

variable {B : Box} {K : ℕ} {p : Pattern B K}

def AdjacentMatrices (o : Orbit p) (C : ℝ) : Prop :=
  ∀ s t u : Node o.N o.w, Step s t → Step t u → chart s = chart t → chart t = chart u →
    ∀ i : Mode o.N, edge s ∈ bands K i.val →
      ‖nodeMatrix o i s - nodeMatrix o i t‖ ≤ C * activeCost o s t

structure VariationBounds (p : Pattern B K) : Prop where
  tv : Stationary.TV p
  adjacent : ∃ C : ℝ, 0 < C ∧ ∀ᶠ o in Orbit.large p, AdjacentMatrices o C

theorem variation_bound (o : Orbit p) {C : ℝ} (hc : 0 ≤ C) (h : AdjacentMatrices o C)
    (i : Mode o.N) (e : Fin (4*o.N)) (out : Bool) (hband : e.val ∈ bands K i.val) (D : ℕ) :
    let A := observed o i (halfIndex e out)
    MovingProduct.variation A.A D (A.count-D) ≤ C *
      ∑ k ∈ Ico (Stationary.start out D) (Stationary.stop out (o.w (mark e out)) D),
        activeCost o (atNode o.w e out k) (atNode o.w e out (k+1)) := by
  let n := o.w (mark e out)
  let f (j : ℕ) := pairSource out n (D+j)
  let cost (k : ℕ) := activeCost o (atNode o.w e out k) (atNode o.w e out (k+1))
  have hf : Set.InjOn f ↑(range (n-D-1)) := by
    intro j hj k hk he
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    cases out <;> simp only [f,pairSource,Bool.false_eq_true,ite_false,ite_true] at he <;> omega
  have hs : (range (n-D-1)).image f ⊆
      Ico (Stationary.start out D) (Stationary.stop out n D) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hj' := mem_range.mp hj
    obtain ⟨hl,hr⟩ := pairSource_spec (show D+j+1 < n by omega) out
    apply mem_Ico.mpr
    apply Stationary.deep_iff.mp
    unfold f
    omega
  have hsum := sum_le_sum_of_subset_of_nonneg (f := cost) hs
    (fun _ _ _ => activeCost_nonneg o _ _)
  rw [sum_image hf] at hsum
  have he : (observed o i (halfIndex e out)).count = n := by
    rw [observed, count_half, halfIndex_mark]
  dsimp only
  rw [he, MovingProduct.variation]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum hc)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hk : D+j+1 < o.w (mark e out) := show D+j+1 < n by omega
  have hi := (pairSource_spec hk out).1
  rw [observed_pair o i e out hk]
  exact h _ _ _ (Stationary.step_at (Nat.lt_of_succ_lt hi)) (Stationary.step_at hi)
    (by simp) (by simp) i hband

theorem VariationBounds.variation (h : VariationBounds p) : Variation p := by
  obtain ⟨C,hC,hc⟩ := h.adjacent
  intro ε hε
  filter_upwards [h.tv (ε/C) (div_pos hε hC)] with D hD
  filter_upwards [hD, hc] with o hsum hadj i r hr hi
  let e : Fin (4*o.N) := ⟨r/2,hr⟩
  obtain ⟨out,he⟩ : ∃ out, r = halfIndex e out := by
    by_cases hev : r%2 = 0
    · exact ⟨true,by simp only [halfIndex,e,ite_true]; omega⟩
    · exact ⟨false,by simp only [halfIndex,e,Bool.false_eq_true,ite_false]; omega⟩
  rw [he]
  exact (variation_bound o hC.le hadj i e out hi D).trans
    ((mul_le_mul_of_nonneg_left (hsum e out) hC.le).trans_eq (mul_div_cancel₀ ε hC.ne'))

theorem regular (h : VariationBounds p) : Regular p := ⟨cells p, h.variation⟩

#print axioms variation_bound
#print axioms regular

end Kirchhoff.Gevrey.PhysicalBand
