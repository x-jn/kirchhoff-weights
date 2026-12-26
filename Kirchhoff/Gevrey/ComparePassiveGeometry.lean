module

public import Kirchhoff.Gevrey.ComparePassiveData

@[expose] public section

/-!
# Shared old bands and the two outside intervals
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Aligned Finset
open Cascade.Directions (Plane Pair)

variable {m W L N N' K J : ℕ} {w v v' : ℕ → ℕ} {B : Box} {b C D : ℝ}
  {s u t : Node L w} {i : Mode L}

theorem index_band (hK : 0 < K) (i : Label) :
    4 * (i.1-K) ≤ introEdge i ∧ introEdge i ≤ 4 * i.1 ∧
    4 * i.1 ≤ removeEdge i ∧ removeEdge i ≤ 4 * i.1 + 2 := by
  unfold introEdge removeEdge
  cases i.2 <;> simp only <;> omega

theorem past_inner (h : edge s < introEdge i.val) :
    stamp (anchor s i) = offset w (introEdge i.val) := by
  rw [stamp, (anchor_past h).1, (anchor_past h).2, add_zero]

theorem future_inner (h : removeEdge i.val < edge s) :
    stamp (anchor s i) = offset w (removeEdge i.val+1) := by
  rw [stamp, (anchor_future h).1, (anchor_future h).2, offset_succ]

theorem side_split (hK : 0 < K) (hi : i.val ∉ activeAt (edge s)) :
    (edge s < introEdge i.val ∧
      stamp (anchor s i) = offset w (introEdge i.val) ∧
      bandEnd K s i = offset w (4*(i.val.1-K)) ∧
      stamp s ≤ stamp (anchor s i) ∧ bandEnd K s i ≤ stamp (anchor s i)) ∨
    (removeEdge i.val < edge s ∧
      stamp (anchor s i) = offset w (removeEdge i.val+1) ∧
      bandEnd K s i = offset w (4*min L (i.val.1+K+1)) ∧
      stamp (anchor s i) ≤ stamp s ∧ stamp (anchor s i) ≤ bandEnd K s i) := by
  have hk := index_band hK i.val
  by_cases hp : edge s < introEdge i.val
  · left
    rw [past_inner hp, bandEnd, ite_eq_left hp]
    exact ⟨hp,rfl,rfl,(stamp_range s).2.trans ((offset_strictMono w).monotone hp),
      (offset_strictMono w).monotone hk.1⟩
  rw [mem_active_iff] at hi
  have hf : removeEdge i.val < edge s := by omega
  have := edge_lt s
  right
  rw [future_inner hf, bandEnd, ite_eq_right hp]
  exact ⟨hf,rfl,rfl,((offset_strictMono w).monotone hf).trans (stamp_range s).1,
    (offset_strictMono w).monotone (by omega)⟩

theorem classify (hK : 0 < K) (hi : i.val ∉ activeAt (edge s)) :
    stamp s ∈ Set.uIcc (stamp (anchor s i)) (bandEnd K s i) ∨
      bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s) := by
  rw [Set.mem_uIcc, Set.mem_uIcc]
  rcases side_split hK hi with h | h <;> omega

theorem far_end_bound (hK : 0 < K) (hi : i.val ∉ activeAt (edge s))
    (hf : bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s)) :
    bandEnd K s i ≤ offset w (4*L) ∧
    (max (stamp s) (bandEnd K s i) ≤ offset w (4*(i.val.1-K)) ∨
      offset w (4*min L (i.val.1+K+1)) ≤ min (stamp s) (bandEnd K s i)) := by
  rw [Set.mem_uIcc] at hf
  have hs := stamp_le s
  have ha := stamp_le (anchor s i)
  rcases side_split hK hi with h | h
  · exact ⟨by omega,Or.inl (by omega)⟩
  · exact ⟨by omega,Or.inr (by omega)⟩

theorem before_mark (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s)) :
    edge (anchor s i) + 1 < m := by
  have h := index_band (show 0 < 1 by decide) i.val
  unfold Old at ho
  by_cases hp : edge s < introEdge i.val
  · rw [(anchor_past hp).1]
    omega
  · rw [mem_active_iff] at hi
    rw [(anchor_future (show removeEdge i.val < edge s by omega)).1]
    omega

theorem old_band_end (P : Plan m W L N w v) (ho : Old K m i.val) :
    bandEnd K (P.embed s) (castMode P i) = bandEnd K s i := by
  have hL := P.size
  have hN := P.upto
  unfold cutoff at hL
  unfold Old at ho
  rw [bandEnd,bandEnd,castMode_val,P.edge_embed]
  split
  · exact P.past_offset (by omega)
  · rw [min_eq_right (show i.val.1+K+1 ≤ N by omega),
      min_eq_right (show i.val.1+K+1 ≤ L by omega)]
    exact P.past_offset (by omega)

theorem anchor_embed (P : Plan m W L N w v) (ho : Old K m i.val)
    (hi : i.val ∉ activeAt (edge s)) :
    anchor (P.embed s) (castMode P i) = P.embed (anchor s i) := by
  have hpast := before_mark ho hi
  by_cases hp : edge s < introEdge i.val
  · have ha := anchor_past (show edge (P.embed s) < introEdge (castMode P i).val from hp)
    exact node_ext (ha.1.trans (anchor_past hp).1.symm)
      (ha.2.trans ((P.past_identity hpast).trans (anchor_past hp).2).symm)
  · rw [mem_active_iff] at hi
    have hf : removeEdge i.val < edge s := by omega
    have ha := anchor_future (show removeEdge (castMode P i).val < edge (P.embed s) from hf)
    have ht : removeEdge i.val + 1 < m := by rwa [← (anchor_future hf).1]
    exact node_ext (ha.1.trans (anchor_future hf).1.symm) (ha.2.trans
      ((P.past_identity hpast).trans ((anchor_future hf).2.trans (P.past_length ht).symm)).symm)

theorem old_outer (P : Plan m W L N w v) (ho : Old K m i.val)
    (hi : i.val ∉ activeAt (edge s)) :
    outerStamp K (P.embed (anchor s i)) (castMode P i) = bandEnd K s i := by
  rw [← anchor_embed P ho hi,
    anchor_stamp K (show (castMode P i).val ∉ activeAt (edge (P.embed s)) from hi),
    old_band_end P ho]

theorem old_clock (P : Plan m W L N w v) (ho : Old K m i.val)
    (hi : i.val ∉ activeAt (edge s)) {r : ℕ}
    (hr : r ≤ max (stamp (anchor s i)) (bandEnd K s i)) :
    P.clock r = r := by
  have ha := before_mark ho hi
  have hp := (stamp_range (anchor s i)).2
  have he : bandEnd K s i ≤ offset w (4*(i.val.1+K+1)) := by
    rw [bandEnd]
    split <;> exact (offset_strictMono w).monotone (by omega)
  unfold Old at ho
  apply P.clock_past (e := max (edge (anchor s i)+1) (4*(i.val.1+K+1))) (by omega)
  exact hr.trans (max_le (hp.trans ((offset_strictMono w).monotone (le_max_left ..)))
    (he.trans ((offset_strictMono w).monotone (le_max_right ..))))

end Kirchhoff.Gevrey.ComparePassive
