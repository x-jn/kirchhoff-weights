module

public import Kirchhoff.Gevrey.Stationary
public import Kirchhoff.Gevrey.ScaleDecay
public import Kirchhoff.Gevrey.ScaleWindow

@[expose] public section

/-!
# Uniform estimates on the logarithmic clock

The central bound absorbs both exponential boundary layers into the
tolerance of the current edge generation. The resulting threshold is
independent of the wait, label and finite cutoff.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Stationary

open Kirchhoff.Cascade Cascade.Directions Real Finset Scale Filter
open scoped Topology

variable {a : ℝ} {L : Shift} {α ν θ K C δ : ℝ} {D j n J t : ℕ} {out : Bool} {u : ℕ → Pair} {A : PairOp}

theorem fade_tendsto (hα : 0 < α) : Tendsto (fade α) atTop (𝓝 0) := by
  simp_rw [show fade α = fun i : ℕ => exp (-α)^i from funext (fade_pow α)]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hα))

/-- A length at least the unrounded clock, with ceiling, suppresses a
central boundary layer. This estimate is uniform even for generation zero. -/
theorem eventually_layer (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hν : 0 < ν) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ j n : ℕ, H a L J j ≤ (n:ℝ) →
      exp (-ν * n) ≤ δ * tol a J j := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [eventually_point_small ha hL hg hν ha' 1 0 hδ] with J h j n hn
  have he := h j
  rw [pow_zero,one_mul,pow_one] at he
  apply (mul_le_mul_iff_right₀ (show 0 < a^j by positivity)).mp
  rw [mul_left_comm _ δ, tol_cancel ha']
  exact (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hν.le)))
    (pow_nonneg ha'.le _)).trans he

/-- Data uniform over every sufficiently long half of every generation. -/
structure Layers (a : ℝ) (L : Shift) (ν : ℝ) (J D : ℕ) : Prop where
  long : ∀ j n : ℕ, H a L J j ≤ (n:ℝ) → 12*(D+1) ≤ n
  small : ∀ j n : ℕ, H a L J j ≤ (n:ℝ) → exp (-(ν/4) * n) ≤ tol a J j

theorem eventually_layers (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hν : 0 < ν) (D : ℕ) :
    ∀ᶠ J : ℕ in atTop, Layers a L ν J D := by
  filter_upwards [eventually_layer ha hL hg (show 0 < ν/4 by positivity) one_pos,
    eventually_ge_atTop (12 * (D+1))] with J hJ hl
  refine ⟨fun j n hn => ?_, fun j n hn => by simpa only [one_mul] using hJ j n hn⟩
  have hm : J^2 ≤ n := by exact_mod_cast (H_sq_le ha hL hg J j).trans hn
  exact hl.trans ((Nat.le_self_pow (by decide) _).trans hm)

theorem Layers.middle (hl : Layers a L ν J D)
    (h : Half A α θ C (eps J) (tol a J j) out n D u)
    (hG : Green A ν θ K) (hν : ν ≤ α) (hn : H a L J j ≤ (n:ℝ))
    (ht : n ≤ 3*t) (ht' : 3*t ≤ 2*n) :
    ‖u (t+1) - u t‖ ≤ (5*K*C) * tol a J j := by
  apply (h.central hG hν (eps_le_one J) (hl.long _ _ hn) ht ht').trans
  have he := mul_le_mul_of_nonneg_left (hl.small _ _ hn)
    (mul_nonneg (zero_le_one.trans hG.constant) h.constant)
  linarith only [he]

theorem Layers.block (hl : Layers a L ν J D)
    (h : Half A α θ C (eps J) (tol a J j) out n D u)
    (hG : Green A ν θ K) (hν : ν ≤ α) (hn : H a L J j ≤ (n:ℝ))
    {k : ℕ} (ht : n ≤ 3*t) (ht' : 3*(t+k) ≤ 2*n) :
    ‖u (t+k) - u t‖ ≤ (k:ℝ) * (5*K*C * tol a J j) := by
  have he : u (t+k) - u t = ∑ i ∈ range k, (u (t+(i+1)) - u (t+i)) := by
    rw [sum_range_sub (fun i => u (t+i)), Nat.add_zero]
  rw [he]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i ∈ range k, (5*K*C*tol a J j) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      rw [← Nat.add_assoc]
      exact hl.middle h hG hν hn (by omega) (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- First send the scale to infinity at fixed depth, then move the cut
deeper. No assumption on how the trajectory depends on either is used. -/
theorem eventually_variation (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hα : 0 < α) (hv : ν ≤ α) (K C M : ℝ) (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ J : ℕ in atTop,
      ∀ {A : PairOp} {θ : ℝ} {out : Bool} {u : ℕ → Pair} {n j : ℕ},
      Green A ν θ K → Half A α θ C (eps J) (tol a J j) out n D u →
      (n:ℝ) ≤ M * H a L J j →
      (∑ t ∈ Ico (start out D) (stop out n D), ‖inc u t‖) ≤ δ := by
  let B := K*C * (2/(1-exp (-ν)))
  have hδ' : 0 < δ/3 := by positivity
  have hlim : Tendsto (fun D => B * fade α D) atTop (𝓝 0) := by
    simpa only [mul_zero] using (fade_tendsto hα).const_mul B
  filter_upwards [hlim.eventually_le_const hδ'] with D hD
  filter_upwards [eventually_H_tol ha hL hg (K*C*M) hδ', eventually_eps B hδ']
    with J hJ he A θ out u n j hG h hn
  apply (h.variation hG hv).trans
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hn h.motion) (mul_nonneg (zero_le_one.trans hG.constant) h.constant)
  unfold B at he hD
  linarith only [hmul, he, hJ j j le_rfl, hD]

end Kirchhoff.Gevrey.Stationary
