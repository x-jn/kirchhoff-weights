module

public import Kirchhoff.Gevrey.ComparePassiveCost

@[expose] public section

/-!
# Comparison on a far interval with genuine left subproducts
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Aligned Finset
open Cascade.Directions (Plane Pair)

variable {m W L N N' K J : ℕ} {w v v' : ℕ → ℕ} {B : Box} {b C D : ℝ}
  {s u t : Node L w} {i : Mode L}

variable {P : Plan m W L N w v} {Q : Plan m W L N' w v'}
    {X : Row N v} {Y : Row N' v'}

/-- Evaluate one passive side on its genuine clock, keeping a common
anchor for the entire path including any middle copies. -/
def run (X : Row N v) (P : Plan m W L N w v) (b : ℝ) (K : ℕ)
    (s : Node L w) (i : Mode L) (r : ℕ) : Pair :=
  Clipping.propagate b (X.transfer (castMode P i))
    (X.g (P.embed (anchor s i)) (castMode P i))
    (bandEnd K s i) (stamp (anchor s i))
    (X.e (P.embed (anchor s i)) (castMode P i))
    (X.x (P.embed (anchor s i)) (castMode P i)) (P.clock r)

theorem run_value (P : Plan m W L N w v) (hX : Regular B K J b C X)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s))
    (hu : i.val ∉ activeAt (edge u)) (he : anchor u i = anchor s i) :
    run X P b K s i (stamp u) = X.x (P.embed u) (castMode P i) := by
  rw [hX.value (P.embed u), anchor_embed P ho hu, he, old_outer P ho hi,
    P.past_stamp (before_mark ho hi), run, P.clock_stamp]

theorem run_far (P : Plan m W L N w v) (X : Row N v) (b : ℝ)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s))
    (hf : bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s)) :
    run X P b K s i (stamp s) =
      move (X.transfer (castMode P i)) (P.clock (bandEnd K s i)) (P.clock (stamp s))
        (run X P b K s i (bandEnd K s i)) := by
  have h₁ := old_clock P ho hi (le_max_right _ _)
  have h₂ := old_clock P ho hi (le_max_left _ _)
  have he := (embed_far P ho hi hf)
  rw [old_band_end P ho,anchor_embed P ho hi, ← P.clock_stamp, h₂, ← P.clock_stamp] at he
  rw [run,run,h₁]
  exact Clipping.propagate_far he b _ _ _ _

def skipCost (B : Box) (C : ℝ) (J m l : ℕ) : ℝ :=
  C * B.a * (B.a ^ l / B.a ^ (m/4)) * B.rad J l

theorem skipCost_nonneg (B : Box) (hC : 0 ≤ C) (J m l : ℕ) :
    0 ≤ skipCost B C J m l := by
  have := B.ha₀
  exact mul_nonneg (by positivity) (Scale.rad_pos ..).le

theorem inserted_step (P : Plan m W L N w v) (hX : Regular B K J b C X)
    (hC : 0 ≤ C) (ho : Old K m i.val) (h : Step u t) (hg : 0 < P.gap u t)
    {p q : Node N v} (hp : Step p q) (he : edge p = edge t) :
    (castMode P i).val.1 < gen p ∧
      ∀ z : Pair, ‖z‖ ≤ B.rad J i.val.1 →
      ‖X.T (stamp p) (castMode P i) z - z‖ ≤ skipCost B C J m i.val.1 := by
  have hgen : gen p = gen u := by rw [gen,he, ← h.1]; rfl
  have hg' := (P.gap_info h hg).2.2.2.2.2
  have hlow : (castMode P i).val.1 < gen p := by
    rw [castMode_val, hgen]
    unfold Old at ho
    omega
  refine ⟨hlow,?_⟩
  intro z hz
  apply (hX.slow p q hp _ hlow z hz).trans
  rw [castMode_val, hgen, skipCost, mul_assoc C B.a]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by simpa only [pow_one] using relative_le (l := i.val.1) B.ha hg') hC) (Scale.rad_pos ..).le

theorem inserted_left (P : Plan m W L N w v) (hX : Regular B K J b C X)
    (hC : 0 ≤ C) (ho : Old K m i.val) (h : Step u t) :
    ∀ k ∈ Ico (P.clock (stamp u) + 1) (P.clock (stamp u+1)),
    ∀ z : Pair, ‖z‖ ≤ B.rad J i.val.1 →
    ‖X.T k (castMode P i) z - z‖ ≤ skipCost B C J m i.val.1 := by
  intro k hk
  rw [P.clock_step h,P.clock_stamp] at hk
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  let r := k - (stamp (P.embed u)+1)
  have hr : r < P.gap u t := by unfold r; omega
  have hs := (inserted_step P hX hC ho h (by omega) (P.inserted h r hr) rfl).2
  rwa [P.walk_stamp, Nat.add_sub_of_le hl] at hs

theorem inserted_right (P : Plan m W L N w v) (hX : Regular B K J b C X)
    (hC : 0 ≤ C) (ho : Old K m i.val) (h : Step u t)
    (hu : i.val ∉ activeAt (edge u))
    (hn : ¬Clipping.adjacent (bandEnd K (P.embed u) (castMode P i))
      (stamp (anchor (P.embed u) (castMode P i))) (stamp (P.embed u))) :
    ‖X.x (P.embed t) (castMode P i) -
      X.T (P.clock (stamp u)) (castMode P i) (X.x (P.embed u) (castMode P i))‖ ≤
        (P.skips (stamp u) : ℝ) * skipCost B C J m i.val.1 := by
  rw [P.clock_stamp, P.skips_stamp h, hX.passive (i := castMode P i) (P.matched h) hu hn]
  apply P.inserted_cost h (fun p => X.x p (castMode P i))
  intro hg p q hp he _ _ _ _
  obtain ⟨hl,hs⟩ := inserted_step P hX hC ho h hg hp he
  rw [← hX.slow_step hp hl]
  exact hs _ (hX.cap p _ (slow_inactive hl))

theorem run_end_bound (P : Plan m W L N w v) (hX : Regular B K J b C X)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s))
    (hf : bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s)) :
    ToEnd (X.transfer (castMode P i)) (P.clock (bandEnd K s i)) (P.clock (stamp s))
      (C * Real.exp (B.ξ * B.H J i.val.1)) := by
  have hm := hX.far _ _ (show (castMode P i).val ∉ activeAt (edge (P.embed s)) from hi)
    (embed_far P ho hi hf)
  rw [old_band_end P ho] at hm
  rw [P.clock_stamp, old_clock P ho hi (le_max_right ..)]
  exact hm

/-- A true subpath estimate is paid only once. In the far past no skips
occur, and the same argument with a nonnegative skip allowance applies. -/
theorem run_bound (hX : Regular B K J b C X) (hY : Regular B K J b C Y)
    (hc : Compare B K C D P Q X Y) (hJ : 1 ≤ J) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s))
    (hf : bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s)) :
    ‖X.x (P.embed s) (castMode P i) - Y.x (Q.embed s) (castMode Q i)‖ ≤
      C * Real.exp (B.ξ * B.H J i.val.1) *
      (‖run X P b K s i (bandEnd K s i) - run Y Q b K s i (bandEnd K s i)‖ +
       (C * (relativeFactor B * (J:ℝ)^2 * B.a^i.val.1) * D * B.rad J i.val.1 +
         16 * W * skipCost B C J m i.val.1)) := by
  let a := bandEnd K s i
  let r := stamp s
  have hhi : max a r ≤ offset w (4*L) :=
    max_le (far_end_bound hX.pos hi hf).1 (stamp_le s)
  have het (k : ℕ) (hk : k ∈ Ico (min a r) (max a r)) :
      ∃ u t : Node L w, Step u t ∧ stamp u = k :=
    step_at ((mem_Ico.mp hk).2.trans_le hhi)
  rw [← run_value P hX ho hi hi rfl, ← run_value Q hY ho hi hi rfl]
  refine aligned (B := Y.transfer (castMode Q i)) P Q
    (mul_nonneg hC (Real.exp_pos _).le) (Scale.rad_pos ..).le
    (skipCost_nonneg B hC J m i.val.1)
    (run_end_bound P hX ho hi hf) (run_far P X b ho hi hf) ?_ ?_ ?_ ?_
    (sum_matched P hX.waits hJ hC hD i.val.1 hhi)
  · intro k hk
    obtain ⟨u,t,h,rfl⟩ := het k hk
    obtain ⟨hu,ha,_⟩ := far_step hX.pos hi hf h (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
    have ht : i.val ∉ activeAt (edge t) := h.1 ▸ hu
    rw [← h.stamp_eq, run_value Q hY ho hi hu ha, run_value Q hY ho hi ht
      ((h.anchor_eq hu).symm.trans ha)]
    exact ⟨hY.cap _ _ hu,hY.cap _ _ ht⟩
  · intro k hk
    obtain ⟨u,t,h,rfl⟩ := het k hk
    exact inserted_left P hX hC ho h
  · intro k hk
    obtain ⟨u,t,h,rfl⟩ := het k hk
    obtain ⟨hu,ha,hn⟩ := far_step_data Q hY.pos ho hi hf h (mem_Ico.mp hk).1
      (mem_Ico.mp hk).2
    have ht : i.val ∉ activeAt (edge t) := h.1 ▸ hu
    rw [← h.stamp_eq, run_value Q hY ho hi hu ha, run_value Q hY ho hi ht
      ((h.anchor_eq hu).symm.trans ha)]
    exact inserted_right Q hY hC ho h hu hn
  · intro k hk
    obtain ⟨u,t,h,rfl⟩ := het k hk
    have hu := (far_step hX.pos hi hf h (mem_Ico.mp hk).1 (mem_Ico.mp hk).2).1
    rw [P.clock_stamp,Q.clock_stamp,gen_stamp h]
    exact hc.transfer u t h _ ho hu

#print axioms run_bound

end Kirchhoff.Gevrey.ComparePassive
