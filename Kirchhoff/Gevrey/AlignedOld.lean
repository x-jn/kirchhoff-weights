module

public import Kirchhoff.Gevrey.AlignedClock
public import Kirchhoff.Cascade.BandCells

@[expose] public section

/-!
# The two full passive bands of an older label

All its active slots and both outer ends precede the first insertion.
The chronological indices of the original trial, including those of the
inward products, therefore agree exactly in both solutions.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial
open Cascade.BandTransport (outer)

variable {m B K L N : ℕ} {w v : ℕ → ℕ} {s t : Node L w} {i : Label} {e r : ℕ}

/-- Old labels are separated from the comparison generation on the
untruncated integer line. This definition also covers the small cases. -/
abbrev Old (m K : ℕ) (i : Label) : Prop := i.1 + K + 3 ≤ m/4

theorem old_before (ho : Old m K i) : 4 * (i.1+K+1) < m := by unfold Old at ho; omega

theorem old_band_edge (ho : Old m K i) (he : e ∈ bands K i) : e+1 < m := by
  have hw := ((mem_bands_iff ..).mp he).1
  unfold WithinBand at hw
  have := old_before ho
  omega

theorem old_active_edge (ho : Old m K i) (he : i ∈ activeAt e) : e+1 < m := by
  have := mem_active_generation he
  have := old_before ho
  omega

theorem old_half (ho : Old m K i) (hr : r/2 ∈ bands K i) : halfMark r < m := by
  have := old_band_edge ho hr
  unfold halfMark
  omega

namespace Plan

variable (P : Plan m B L N w v)

include P in
theorem old_left (h : Old m K i) : i.1 + K + 1 ≤ L := by
  rw [P.size,cutoff]
  unfold Old at h
  omega

include P in
theorem old_right (h : Old m K i) : i.1 + K + 1 ≤ N := (P.old_left h).trans P.upto

include P in
theorem old_outer (h : Old m K i) (d : BandSide) :
    offset w (outer K L i d) = offset v (outer K N i d) := by
  have := old_before h
  cases d with
  | past => exact (P.past_offset (e := 4*(i.1-K)) (by omega)).symm
  | future =>
    rw [outer,outer,min_eq_right (P.old_left h),min_eq_right (P.old_right h)]
    exact (P.past_offset this).symm

include P in
theorem old_endpoint (h : Old m K i) (d : BandSide) :
    offset w (HalfStay.endpointMark i d) = offset v (HalfStay.endpointMark i d) := by
  have := old_before h
  apply Eq.symm
  apply P.past_offset
  cases d <;> simp only [HalfStay.endpointMark,introEdge,removeEdge] <;>
    cases i.2 <;> simp only <;> omega

include P in
theorem old_counts (h : Old m K i) : ∀ r, r/2 ∈ bands K i → w (halfMark r) = v (halfMark r) :=
  fun _ hr => (P.past _ (old_half h hr)).symm

include P in
theorem old_complete (h : Old m K i) :
    trimBands K L i = bands K i ∧ trimBands K N i = bands K i :=
  ⟨trim_complete _ _ (P.old_left h),trim_complete _ _ (P.old_right h)⟩

/-- Include the common label list in the actual one. -/
def embedMode (i : Mode L) : Mode N :=
  mode i.val ((mem_allLabels.mp i.property).trans P.upto)

@[simp] theorem val_embedMode (i : Mode L) : (P.embedMode i).val = i.val := rfl

theorem index_zero_iff (s : Node L w) : index (P.embed s) = 0 ↔ index s = 0 := by
  rw [index_embed]
  exact (P.pos_strictMono (edge s)).injective.eq_iff' (P.pos_zero _)

theorem not_final_endpoint (hs : Final s) : ¬Endpoint (P.embed s) := by
  have ht := P.terminal
  have := P.long (4*L)
  rw [Endpoint, P.final_pos hs, edge_embed,length,hs.1]
  omega

theorem endpoint (hs : Endpoint s) (hn : ¬ Final s) : Endpoint (P.embed s) := by
  rcases hs with h | h
  · exact .inl ((P.index_zero_iff s).mpr h)
  · have hu := edge_lt s
    have he : edge s + 1 ≠ 4*L := fun he => hn ⟨he,h⟩
    right
    rw [index_embed,edge_embed,h,P.pos_middle (by omega)]

theorem endpoint_external (hs : Endpoint s) (ha : i ∈ activeAt (edge s))
    (he : i ∉ supportAt (chart s)) : Endpoint (P.embed s) := by
  apply P.endpoint hs
  intro hf
  have heq : supportAt (edge s) = supportAt (edge s + 1) := by
    by_contra hn
    exact P.final_planar hf ((is_switch_iff (edge s)).mp hn)
  rw [activeAt, heq, Finset.union_self] at ha
  rw [chart_end hf.2] at he
  exact he ha

/-- Even a recent passive label has the same switch in both prefixes.
A future anchor lies strictly before the shortened last endpoint. -/
theorem anchor_embed (s : Node L w) (i : Mode L) :
    anchor (P.embed s) (P.embedMode i) = P.embed (anchor s i) := by
  by_cases hp : edge s < introEdge i.val
  · have hx := anchor_past (s := s) (i := i) hp
    have hy := anchor_past (s := P.embed s) (i := P.embedMode i) hp
    apply node_ext
    · rw [edge_embed, hy.1, val_embedMode, hx.1]
    rw [hy.2,index_embed,hx.2,P.pos_zero]
  by_cases hf : removeEdge i.val < edge s
  · have hx := anchor_future (s := s) (i := i) hf
    have hy := anchor_future (s := P.embed s) (i := P.embedMode i) hf
    have := edge_lt s
    apply node_ext
    · rw [edge_embed, hy.1, val_embedMode, hx.1]
    rw [hy.2,val_embedMode,index_embed,hx.1,hx.2,P.pos_middle (by omega)]
  · have ha : i.val ∈ activeAt (edge s) := (mem_active_iff ..).mpr ⟨le_of_not_gt hp,le_of_not_gt hf⟩
    rw [anchor_active (s := P.embed s) (i := P.embedMode i) ha, anchor_active ha]

theorem old_anchor (s : Node L w) (i : Mode L) (ho : Old m K i.val) :
    stamp (anchor (P.embed s) (P.embedMode i)) = stamp (anchor s i) := by
  rw [P.anchor_embed]
  exact P.past_stamp (old_active_edge ho (anchor_mem s i))

theorem old_bandEnd (s : Node L w) (i : Mode L) (ho : Old m K i.val) :
    bandEnd K (P.embed s) (P.embedMode i) = bandEnd K s i := by
  exact if_congr Iff.rfl (P.old_outer ho .past).symm (P.old_outer ho .future).symm

theorem old_outerStamp (s : Node L w) (i : Mode L) (ho : Old m K i.val) :
    outerStamp K (P.embed s) (P.embedMode i) = outerStamp K s i := by
  simp only [outerStamp,val_embedMode,P.index_zero_iff]
  split
  · exact (P.old_outer ho .past).symm
  · exact (P.old_outer ho .future).symm

theorem old_band_clock (s : Node L w) (i : Mode L) (ho : Old m K i.val)
    (hr : r ∈ Set.uIcc (stamp (anchor s i)) (bandEnd K s i)) : P.clock r = r := by
  apply P.clock_past (old_before ho)
  have hh : r ≤ max (stamp (anchor s i)) (bandEnd K s i) := hr.2
  apply hh.trans
  refine max_le ?_ ?_
  · refine (stamp_range _).2.trans ((offset_strictMono w).monotone ?_)
    have := mem_active_generation (anchor_mem s i)
    omega
  · rw [bandEnd]
    split <;> apply (offset_strictMono w).monotone <;> omega

theorem old_band_step (ho : Old m K i) (he : edge s ∈ bands K i) (h : Step s t) :
    Step (P.embed s) (P.embed t) ∧ stamp (P.embed s) = stamp s ∧ stamp (P.embed t) = stamp t := by
  have hp := old_band_edge ho he
  have hs := P.past_identity hp
  have ht := P.past_identity (s := t) (by rw [← h.1]; exact hp)
  exact ⟨⟨h.1, by rw [ht,hs,h.2]⟩,P.past_stamp hp,P.past_stamp (h.1 ▸ hp)⟩

/-- A skipped return is far in the future for every old label. -/
theorem old_skip (ho : Old m K i) (h : Step s t) (hg : 0 < P.gap s t) :
    i.1 + K + 1 < gen s ∧ i ∉ activeAt (edge s) ∧
      4 * (i.1 + K + 1) < edge s := by
  have hm := (P.gap_info h hg).2.2.2.2.2
  unfold Old at ho
  have hl : i.1 + K + 1 < gen s := by omega
  refine ⟨hl,?_,?_⟩
  · intro ha
    have := mem_active_generation ha
    unfold gen at hl
    omega
  · unfold gen at hl
    omega

end Plan

end Kirchhoff.Gevrey.Aligned
