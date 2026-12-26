module

public import Damping.GrowthDamping
public import Weights.PhaseArc
public import Weights.PhaseBudget
public import Unified.StagePassiveArc

@[expose] public section

/-!
# New reduced transfers in the induction metric

The reference on the new edge is undamped, while each trial uses
the physical shear. The shear is bounded by the radius of the tested
label. Finite band width converts this charge to the weight at the
current node. On the old path the two shears already coincide.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Unified.Stage
open Damping.Waits (err nodeGen nodeGen_of_edge damping_ratio_eq damping_ratio_le)
open Old (Period)

structure NewStep (a R β γ ω L B J z : ℝ) (l j : ℕ) (T U : Op) : Prop where
  test : Passive.Test a R β γ ω B l
  arcs : ∃ p q : Period, Period.Valid L p ∧ Period.Valid L q ∧ Period.Close p q (J*z) ∧
    T = ofPairOp (p.U (ω / Damping.Waits.freq R a j)) ∧
    U = ofPairOp (Damping.Transfer.reduced (√β * γ / ω) q (ω / Damping.Waits.freq R a j))

def stepCost (a L B C J : ℝ) (K : ℕ) :=
  max C (arcCost L (B*a^(K+1)) * (J + B*a^(K+1)))

variable {a R β γ ω L B C J α z : ℝ} {l j K M : ℕ} {T U : Op}
    {V S H : ℕ → ℝ} {e : ℕ → ℕ}

theorem stepCost_nonneg (a L B J : ℝ) (K : ℕ) (hC : 0 ≤ C) :
    0 ≤ stepCost a L B C J K := hC.trans (le_max_left ..)

theorem NewStep.shear (h : NewStep a R β γ ω L B J z l j T U)
    (hw : Schedule a R V S H) (hB : 0 ≤ B) (hβ : β ≤ 1)
    (hlow : Damping.Waits.freq R a l ≤ B * ω) (hg : 0 ≤ γ) (hv : 1+γ ≤ V l)
    (hj : j ≤ l+K+1) (hz : err V R a j ≤ z) :
    |√β * γ / ω| ≤ B*a^(K+1) * z := by
  have hw' := h.test.positive
  have hx := damping_ratio_le (γ := fun _ => γ) hw.rpos hw.growth hβ hw' hlow hg hv j
  rw [damping_ratio_eq (γ := fun _ => γ) hw.rpos hw.growth hw' j] at hx
  have hl : err V R a l ≤ a^(K+1) * err V R a j := by
    rcases le_total l j with h₁|h₁
    · exact (hw.err_shift h₁).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hw.growth.le (by omega)) (hw.errpos _).le)
    exact (hw.err_anti h₁).trans
      (le_mul_of_one_le_left (hw.errpos _).le (one_le_pow₀ hw.growth.le))
  rw [abs_of_nonneg (by positivity),mul_assoc B]
  exact hx.trans (mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_left hz (pow_nonneg hw.apos.le _))) hB)

theorem NewStep.bound (h : NewStep a R β γ ω L B J z l j T U)
    (hw : Schedule a R V S H) (hL : 1 ≤ L) (hB : 0 ≤ B) (hβ : β ≤ 1)
    (hlow : Damping.Waits.freq R a l ≤ B * ω) (hg : 0 ≤ γ) (hv : 1+γ ≤ V l)
    (hl : l ≤ j+K+1) (hj : j ≤ l+K+1) (hz : err V R a j ≤ z) (C : ℝ) :
    ‖T-U‖ ≤ stepCost a L B C J K * z := by
  have hρ := h.test.ratio hw hB hl
  have hk := h.shear hw hB hβ hlow hg hv hj hz
  have hF := mul_nonneg hB (pow_nonneg hw.apos.le (K+1))
  have hc := arcCost_nonneg (zero_le_one.trans hL) hF
  have hz' := (hw.errpos _).le.trans hz
  obtain ⟨p,q,hp,hq,hx,rfl,rfl⟩ := h.arcs
  refine (arc_difference hL hF hp hq hx hρ h.test.shear).trans ?_
  unfold stepCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hz')
  rw [mul_assoc (arcCost _ _),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hk) hc

theorem new_weight (a R α : ℝ) (V S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K : ℕ) {s : ℕ} (hs : middle S H e M ≤ s) (ht : s < middle S H e (M+1)) :
    err V R a (M/4) ≤ weight a R α V S H (outgoing S H e) K M s := by
  have h : radius a R V S H (outgoing S H e) s ≤
      weight a R α V S H (outgoing S H e) K M s :=
    Damping.Extension.radius_le_weight hs (delta_pos ..).le
  rwa [radius,nodeGen_of_edge S H (outgoing S H e) (m := M) hs ht] at h

theorem step_close {T U : Label → ℕ → Op} {γ ω : Label → ℝ}
    (hw : Schedule a R V S H) (hL : 1 ≤ L) (hB : 0 ≤ B) (hβ : β ≤ 1)
    (hlow : ∀ i : Label, M ∈ bands K i → Damping.Waits.freq R a i.1 ≤ B * ω i)
    (hg : ∀ i : Label, M ∈ bands K i → 0 ≤ γ i)
    (hv : ∀ i : Label, M ∈ bands K i → 1+γ i ≤ V i.1)
    (hold : ∀ i m, m ∈ retained K M i → ∀ s, middle S H e m ≤ s →
      s < middle S H e (m+1) →
      ‖T i s - U i s‖ ≤ C * weight a R α V S H (outgoing S H e) K M s)
    (hnew : ∀ i, M ∈ bands K i → ∀ s, middle S H e M ≤ s → s < middle S H e (M+1) →
      NewStep a R β (γ i) (ω i) L B J (weight a R α V S H (outgoing S H e) K M s)
        i.1 (M/4) (T i s) (U i s)) :
    StepClose a R α V S H e K M T U (stepCost a L B C J K) := by
  intro i m hm s hs ht
  obtain ⟨hi,hlt⟩ := mem_retained.mp hm
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hl|rfl
  · exact (hold i m (mem_retained.mpr ⟨hi,hl⟩) s hs ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (hw.weight_pos ..).le)
  obtain ⟨h₁,h₂⟩ := ((mem_bands_iff ..).mp hi).1
  exact (hnew i hi s hs ht).bound hw hL hB hβ (hlow i hi) (hg i hi) (hv i hi)
    (h₁.trans (Nat.le_succ _)) (h₂.trans (Nat.le_succ _)) (new_weight _ _ _ _ _ _ _ _ hs ht) C

end Kirchhoff.Weights.Phase
