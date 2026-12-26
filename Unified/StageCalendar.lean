module

public import Unified.StageSchedule
public import Damping.GrowthSpacing
public import Damping.ExtensionRadius

@[expose] public section

/-!
# Node weights for arbitrary families satisfying H1–H3

The generation assignment, middle indices, outgoing counts and weight
are those in 'Damping.Waits' and 'Damping.Extension'. This module passes
from local inequalities for arbitrary clocks to the actual node sequence.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Real Finset

def Allowed (S H : ℕ → ℝ) (W : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W

def count (W : ℕ) : ℝ := 4 * (5 + (W:ℝ))

theorem count_nonneg (W : ℕ) : 0 ≤ count W := by unfold count; positivity

def radius (a R : ℝ) (U S H : ℕ → ℝ) (p : ℕ → ℕ) (s : ℕ) : ℝ :=
  err U R a (nodeGen S H p s)

def weight (a R α : ℝ) (U S H : ℕ → ℝ) (p : ℕ → ℕ) (K M : ℕ) : ℕ → ℝ :=
  Damping.Extension.weight (radius a R U S H p) α (delta α S K M) (middle S H p M)

/-- An equivalent upper and lower comparison in adjacent nodes. The bounds
are sharper than the ones required in the inverse theorem. -/
def Ratios (a α : ℝ) (J : ℕ → ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ s, 0 < v s ∧ v (s+1) ≤ exp α * v s ∧ v s ≤ a ^ (J (s+1)-J s) * v (s+1)

variable {a R α : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {K M W s t l : ℕ}

namespace Schedule

theorem radius_pos (h : Schedule a R U S H) (p : ℕ → ℕ) (s : ℕ) :
    0 < radius a R U S H p s := h.errpos _

theorem radius_anti (h : Schedule a R U S H) (p : ℕ → ℕ) :
    Antitone (radius a R U S H p) :=
  h.err_anti.comp_monotone (nodeGen_mono S H p)

theorem radius_ratios (h : Schedule a R U S H) (hα : 0 < α) (p : ℕ → ℕ) :
    Ratios a α (nodeGen S H p) (radius a R U S H p) := by
  intro s
  exact ⟨h.radius_pos _ _,
    (h.radius_anti p (Nat.le_succ s)).trans
      (le_mul_of_one_le_left (h.radius_pos _ _).le (one_le_exp_iff.mpr hα.le)),
    h.err_shift (nodeGen_mono S H p (Nat.le_succ s))⟩

theorem weight_pos (h : Schedule a R U S H) (α : ℝ) (p : ℕ → ℕ) (K M s : ℕ) :
    0 < weight a R α U S H p K M s :=
  Damping.Extension.weight_pos (h.radius_pos p s) (delta_pos ..).le

theorem delta_le (h : Schedule a R U S H) (α : ℝ) (p : ℕ → ℕ) (K M s : ℕ) :
    delta α S K M ≤ weight a R α U S H p K M s :=
  le_add_of_nonneg_left (mul_nonneg (h.radius_pos p s).le (exp_pos _).le)

theorem sum_radius (h : Schedule a R U S H) (hp : Allowed S H W p) (n : ℕ) :
    ∑ s ∈ range n, radius a R U S H p s ≤ count W * total a R U H :=
  node_sum_le_finset (J := nodeGen S H p) (w := err U R a) (H := H) (C := count W)
    (nodeGen_count h.Sle h.Smono h.Hmono h.upper hp (range n))
    (fun j => (h.errpos j).le) h.finite_shift

theorem compare (h : Schedule a R U S H) (hα : 0 < α) (K M : ℕ) (hst : s ≤ t) :
    weight a R α U S H p K M s ≤ a ^ (nodeGen S H p t-nodeGen S H p s) *
      weight a R α U S H p K M t := by
  have hj := nodeGen_mono S H p hst
  unfold weight Damping.Extension.weight
  rw [mul_add, ← mul_assoc]
  refine add_le_add (mul_le_mul (h.err_shift hj) ?_ (exp_pos _).le
    (mul_nonneg (pow_nonneg h.apos.le _) (h.errpos _).le))
    (le_mul_of_one_le_left (delta_pos ..).le (one_le_pow₀ h.growth.le))
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (Nat.sub_le_sub_left hst _)) (neg_nonpos.mpr hα.le))

theorem forward (h : Schedule a R U S H) (hα : 0 < α) (K M : ℕ) (hst : s ≤ t) :
    weight a R α U S H p K M t ≤ exp (α * ((t-s : ℕ) : ℝ)) *
      weight a R α U S H p K M s := by
  let m := middle S H p M
  have ht : ((m-s : ℕ) : ℝ) ≤ ((t-s : ℕ) : ℝ) + ((m-t : ℕ) : ℝ) := by
    exact_mod_cast (show m-s ≤ (t-s)+(m-t) by omega)
  unfold weight Damping.Extension.weight
  rw [mul_add, mul_left_comm (exp _), ← Real.exp_add]
  refine add_le_add (mul_le_mul (h.radius_anti p hst) ?_ (exp_pos _).le
    (h.radius_pos _ _).le) (le_mul_of_one_le_left (delta_pos ..).le
      (one_le_exp_iff.mpr (by positivity)))
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ht hα.le])

theorem ratios (h : Schedule a R U S H) (hα : 0 < α) (p : ℕ → ℕ) (K M : ℕ) :
    Ratios a α (nodeGen S H p) (weight a R α U S H p K M) := by
  intro s
  refine ⟨h.weight_pos .., ?_, h.compare hα K M (Nat.le_succ s)⟩
  simpa using h.forward (p := p) hα K M (Nat.le_succ s)

theorem edge_bound (h : Schedule a R U S H) (hp : Allowed S H W p) (M : ℕ) :
    2 * S (M/4) ≤ (edgeSteps S H p M : ℝ) ∧
    (edgeSteps S H p M : ℝ) ≤ (5 + (W:ℝ)) * H (M/4+1) := by
  have he := edgeSteps_bounds h.Sle h.Smono h.Hmono h.upper hp (M/4)
    (mem_range.mpr (Nat.mod_lt M (by decide : 0 < 4)))
  rwa [Nat.div_add_mod] at he

theorem old_distance (h : Schedule a R U S H) (hp : Allowed S H W p)
    (hl : l+K+3 ≤ M/4) (hs : s ≤ middle S H p (4*(l+K+1))) :
    S (M/4 - (K+2)) ≤ ((middle S H p M - s : ℕ) : ℝ) := by
  let q := M/4 - 2
  have h₁ := hs.trans (middle_mono S H p (show 4*(l+K+1) ≤ 4*q by unfold q; omega))
  have h₂ := middle_mono S H p (show 4*q+1 ≤ M by unfold q; omega)
  rw [middle_succ] at h₂
  have hlo := (h.edge_bound hp (4*q)).1
  rw [show 4*q/4 = q by omega] at hlo
  have he : S q ≤ (edgeSteps S H p (4*q) : ℝ) := by linarith only [hlo, h.Sle q]
  exact (h.Smono (show M/4 - (K+2) ≤ q by unfold q; omega)).trans
    (he.trans (Nat.cast_le.mpr (by omega)))

end Schedule

namespace Ready

theorem gen_le (S H : ℕ → ℝ) (p : ℕ → ℕ) (hs : s ≤ middle S H p (M+1)) :
    nodeGen S H p s ≤ M/4+1 := by
  simpa only [nodeGen_middle] using nodeGen_step S H p M s hs

theorem weight_le (h : Ready a R α U S H K) (hs : s ≤ middle S H p (M+1)) :
    weight a R α U S H p K M s ≤ 2 * radius a R U S H p s := by
  refine Damping.Extension.weight_le_twice (h.radius_pos p s).le h.alpha.le
    ((h.floor M).trans ?_)
  have he := (h.err_le (M/4+1)).trans h.small
  rw [sq]
  exact (mul_le_of_le_one_right (h.errpos _).le he).trans (h.err_anti (gen_le S H p hs))

theorem old (h : Ready a R α U S H K) (hp : Allowed S H W p)
    (hl : l+K+3 ≤ M/4) (hs : s ≤ middle S H p (4*(l+K+1))) :
    weight a R α U S H p K M s ≤ 2 * delta α S K M := by
  have hr : radius a R U S H p s ≤ 1 := (h.err_le _).trans h.small
  rw [weight, Damping.Extension.weight, two_mul]
  refine add_le_add_left ((mul_le_of_le_one_left (exp_pos _).le hr).trans ?_) _
  rw [delta, exp_le_exp]
  have hg := h.old_distance hp hl hs
  linarith only [mul_le_mul_of_nonneg_left hg h.alpha.le,
    mul_le_mul_of_nonneg_left (h.Sle (M/4-(K+2))) h.alpha.le, h.alpha]

theorem local_compare (h : Ready a R α U S H K) (hp : Allowed S H W p)
    (hst : s ≤ t) (ht : t ≤ middle S H p (M+1)) :
    weight a R α U S H p K M s ≤ a ^ 2 * weight a R α U S H p K M t := by
  obtain ⟨L,hL,hS⟩ := h.separation
  exact Damping.Extension.weight_prefix_le h.rpos h.growth h.one h.Umono
    (nodeGen_mono S H p) h.alpha.le (delta_pos ..).le hL
    (fun i k hik _ => nodeGen_gap h.Sle h.Smono h.Hmono h.upper hp hS i k hik)
    hst (nodeGen_step S H p _ _ ht)

theorem history (h : Ready a R α U S H K) (hp : Allowed S H W p)
    (hs : s ≤ middle S H p (M+1)) :
    ∑ u ∈ range s, radius a R U S H p u * weight a R α U S H p K M u ≤
      (count W * total a R U H * a ^ 2) * weight a R α U S H p K M s := by
  let w := weight a R α U S H p K M
  calc
    _ ≤ ∑ u ∈ range s, radius a R U S H p u * (a ^ 2 * w s) :=
      sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
        (h.local_compare hp (mem_range.mp hu).le hs) (h.radius_pos _ _).le
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_assoc (count W * _)]
      exact mul_le_mul_of_nonneg_right (h.sum_radius hp _)
        (mul_nonneg (sq_nonneg _) (h.weight_pos ..).le)

theorem after (h : Ready a R α U S H K) (hms : middle S H p M ≤ s)
    (hs : s ≤ middle S H p (M+1)) :
    err U R a (M/4) ≤ a * weight a R α U S H p K M s := by
  have h1 := h.err_anti (gen_le S H p hs)
  have h2 := h.err_shift (Nat.le_succ (M/4))
  rw [show (M/4).succ - M/4 = 1 by omega, pow_one] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left
    (h1.trans (Damping.Extension.radius_le_weight (r := radius a R U S H p) hms
      (delta_pos ..).le)) h.apos.le)

end Ready
end Kirchhoff.Unified.Stage

