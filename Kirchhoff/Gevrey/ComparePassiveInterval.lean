module

public import Kirchhoff.Gevrey.ComparePassiveGeometry

@[expose] public section

/-!
# Every far step has the same anchor and avoids the clipping site
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Aligned Finset
open Cascade.Directions (Plane Pair)

variable {m W L N N' K J : ℕ} {w v v' : ℕ → ℕ} {B : Box} {b C D : ℝ}
  {s u t : Node L w} {i : Mode L}

theorem step_edge_low (h : Step u t) {e : ℕ} (hl : offset w e ≤ stamp u) :
    e ≤ edge u := by
  have hu := (stamp_range t).2
  rw [h.stamp_eq, ← h.1] at hu
  have : offset w e < offset w (edge u + 1) := by omega
  exact Nat.le_of_lt_succ ((offset_strictMono w).lt_iff_lt.mp this)

theorem edge_high {e : ℕ} (hu : stamp u < offset w e) : edge u < e :=
  (offset_strictMono w).lt_iff_lt.mp ((stamp_range u).1.trans_lt hu)

theorem band_window (hK : 0 < K) (hi : i.val ∉ activeAt (edge s)) :
    offset w (4*(i.val.1-K)) ≤ min (stamp (anchor s i)) (bandEnd K s i) ∧
      max (stamp (anchor s i)) (bandEnd K s i) ≤ offset w (4*(i.val.1+K+1)) := by
  have hk := index_band hK i.val
  rcases side_split hK hi with ⟨_,ha,hb,_,h⟩ | ⟨_,ha,hb,_,h⟩
  · rw [min_eq_right h, max_eq_left h,hb,ha]
    exact ⟨le_rfl, (offset_strictMono w).monotone (by omega)⟩
  · rw [min_eq_left h, max_eq_right h,hb,ha]
    exact ⟨(offset_strictMono w).monotone (by omega), (offset_strictMono w).monotone (by omega)⟩

theorem band_step (hK : 0 < K) (hi : i.val ∉ activeAt (edge s))
    (h : Step u t) (hl : min (stamp (anchor s i)) (bandEnd K s i) ≤ stamp u)
    (hu : stamp u < max (stamp (anchor s i)) (bandEnd K s i)) :
    i.val ∉ activeAt (edge u) ∧ i.val.1 ≤ gen u + K := by
  have he := step_edge_low h ((band_window hK hi).1.trans hl)
  refine ⟨?_, by unfold gen; omega⟩
  rw [mem_active_iff]
  rcases side_split hK hi with ⟨_,ha,_,_,h'⟩ | ⟨_,ha,_,_,h'⟩
  · rw [max_eq_left h',ha] at hu
    exact fun hc => (edge_high hu).not_ge hc.1
  · rw [min_eq_left h',ha] at hl
    exact fun hc => (show removeEdge i.val < edge u from step_edge_low h hl).not_ge hc.2

/-- An entirely exterior interval. The step is on the correct side of the
activity interval and has the same anchor as the observed point. -/
theorem far_step (hK : 0 < K) (hi : i.val ∉ activeAt (edge s))
    (hf : bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s))
    (h : Step u t) (hl : min (bandEnd K s i) (stamp s) ≤ stamp u)
    (hu : stamp u < max (bandEnd K s i) (stamp s)) :
    i.val ∉ activeAt (edge u) ∧ anchor u i = anchor s i ∧
    ((bandEnd K s i ≤ stamp (anchor s i) ∧ stamp u < bandEnd K s i) ∨
     (stamp (anchor s i) ≤ bandEnd K s i ∧ bandEnd K s i ≤ stamp u)) := by
  rw [Set.mem_uIcc] at hf
  rcases side_split hK hi with ⟨hp,ha,_,hs,hb⟩ | ⟨hp,ha,_,hs,hb⟩
  · have hpu := edge_high (show stamp u < offset w (introEdge i.val) by omega)
    refine ⟨fun hc => hpu.not_ge ((mem_active_iff ..).mp hc).1,?_, Or.inl ⟨hb, by omega⟩⟩
    exact node_ext ((anchor_past hpu).1.trans (anchor_past hp).1.symm)
      ((anchor_past hpu).2.trans (anchor_past hp).2.symm)
  · have hpu : removeEdge i.val < edge u := step_edge_low h
      (show offset w (removeEdge i.val+1) ≤ stamp u by omega)
    refine ⟨fun hc => hpu.not_ge ((mem_active_iff ..).mp hc).2,?_, Or.inr ⟨hb, by omega⟩⟩
    exact node_ext ((anchor_future hpu).1.trans (anchor_future hp).1.symm)
      ((anchor_future hpu).2.trans (anchor_future hp).2.symm)

theorem far_step_data (P : Plan m W L N w v) (hK : 0 < K)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s))
    (hf : bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s))
    (h : Step u t) (hl : min (bandEnd K s i) (stamp s) ≤ stamp u)
    (hu : stamp u < max (bandEnd K s i) (stamp s)) :
    i.val ∉ activeAt (edge u) ∧ anchor u i = anchor s i ∧
    ¬Clipping.adjacent (bandEnd K (P.embed u) (castMode P i))
      (stamp (anchor (P.embed u) (castMode P i))) (stamp (P.embed u)) := by
  obtain ⟨hx,ha,hc⟩ := far_step hK hi hf h hl hu
  refine ⟨hx,ha,?_⟩
  rw [← anchor_stamp K (show (castMode P i).val ∉ activeAt (edge (P.embed u)) from hx),
    anchor_embed P ho hx, ha, old_outer P ho hi, P.past_stamp (before_mark ho hi), ← P.clock_stamp]
  have he : P.clock (bandEnd K s i) = bandEnd K s i :=
    old_clock P ho hi (le_max_right ..)
  unfold Clipping.adjacent
  rcases hc with ⟨_,h'⟩ | ⟨_,h'⟩
  · have := P.clock_strictMono h'
    omega
  · have := P.clock_strictMono.monotone h'
    omega

/-- A product estimate on either far region gives the exact oriented
subpath bound used in the telescoping calculation. -/
theorem toEnd_of_far (hK : 0 < K) (hC : 1 ≤ C) {F : ℕ → Mode L → Transfer}
    (hF : ∀ (i : Mode L) (r t : ℕ), r ≤ offset w (4*L) → t ≤ offset w (4*L) →
      (max r t ≤ offset w (4*(i.val.1-K)) ∨ offset w (4*min L (i.val.1+K+1)) ≤ min r t) →
      ∀ z : Pair, ‖move (fun k => F k i) r t z‖ ≤ Real.exp (B.ξ * B.H J i.val.1) * ‖z‖)
    (hi : i.val ∉ activeAt (edge s))
    (hf : bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s)) :
    ToEnd (fun k => F k i) (bandEnd K s i) (stamp s) (C * Real.exp (B.ξ * B.H J i.val.1)) := by
  intro k hk z
  obtain ⟨ho,hp⟩ := far_end_bound hK hi hf
  have hs := stamp_le s
  rw [Set.mem_uIcc] at hk
  exact (hF i k _ (by omega) hs (by omega) z).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le hC) (norm_nonneg _))

theorem embed_far (P : Plan m W L N w v) (ho : Old K m i.val)
    (hi : i.val ∉ activeAt (edge s))
    (hf : bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s)) :
    bandEnd K (P.embed s) (castMode P i) ∈ Set.uIcc
      (stamp (anchor (P.embed s) (castMode P i))) (stamp (P.embed s)) := by
  rw [old_band_end P ho, anchor_embed P ho hi, ← P.clock_stamp, ← P.clock_stamp,
    ← old_clock P ho hi (le_max_right ..)]
  rw [Set.mem_uIcc] at hf ⊢
  rcases hf with h | h
  · exact Or.inl ⟨P.clock_strictMono.monotone h.1,P.clock_strictMono.monotone h.2⟩
  · exact Or.inr ⟨P.clock_strictMono.monotone h.1,P.clock_strictMono.monotone h.2⟩

end Kirchhoff.Gevrey.ComparePassive
