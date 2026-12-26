module

public import Unified.PacketArcNearby
public import Unified.PacketArcRoot

@[expose] public section

/-!
# Starting the auxiliary flight inside the same transverse window
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory
open Damping.Arcs (start Radius entrySize entrySize_bounds packetEntry section_entry Reference)

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {A : Finset ι} {low : ι} {i : J} {e : J → ι}
    {x w : Modal.Mark.Chart J}
    {D : ι → Param} {r : ι → ℝ} {f : Packets D r}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {z : ι → Pair} {H T u m β E E' θ δ ψ B : ℝ}

theorem SectionIndex.near_start
    (b : SectionIndex A low i e)
    (h : ChartAt low i e z x)
    (hn : Fintype.card J ≤ 3) (hθ : |θ| = 1)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hr : Radius β E δ H T u m ψ)
    (hw : 2*δ^2 ≤ Modal.Mark.margin β E 0 0 i w)
    (hg : ∀ j, j ≠ i → ‖x j - w j‖ ≤ 2*ψ)
    (hB : 0 ≤ B) (hz : ∀ j, ‖z j‖ ≤ B)
    (hf : f ∈ Candidate.Tube D r)
    (hc : rootBudget B E E' (fun j => tolerance (r j)) A z ≤ 2*ψ) :
    ‖projected e (restored ν low θ β E' z f) - start i θ β E w‖ ≤
      alignLimit β E δ H T ψ := by
  have hp := hr.pos
  have hq := hr.small (2*ψ) ⟨by positivity,by linarith only [hp]⟩
  have hx := Damping.Arcs.margin_positive hn hβ hE (by positivity)
    hq.scale.le hw hq.chart.le hg
  have hw' : δ^2 ≤ Modal.Mark.margin β E 0 0 i w := by linarith only [hw,sq_nonneg δ]
  obtain ⟨hX,hV,hμ,_⟩ := adjustments ν hz (h := f) (κ := fun j => tolerance (r j)) hf
    (fun j => tolerance_le_one _) hB A low E E'
  have he := Damping.Arcs.shifted_small hθ hβ hE hδ hq.one.le hq.root.le hx
    (hX.trans hc) (hV.trans hc) (hμ.trans hc)
  have hd := section_entry hn hθ hβ hE hδ (by positivity) hq.one.le hq.root.le hx hw' hg
    (hX.trans hc) (E' := E) (V := 0) (by simp; positivity)
  rw [b.lift h ν f θ β E E']
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he hd.gap').trans ?_)
  have hs := mul_le_mul_of_nonneg_right (entrySize_bounds hβ hE hδ).1 hp.le
  refine le_trans ?_ (alignLimit_bounds hr hβ hE hδ hT).2.1
  unfold packetEntry
  linarith only [hs]

end Kirchhoff.Weights.Cluster
