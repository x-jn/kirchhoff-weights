module

public import Kirchhoff.Gevrey.ShortFixedBounds
public import Kirchhoff.Gevrey.ScaleDecay

@[expose] public section

/-!
# Uniform short trials at the near-analytic clock

One threshold on the starting parameter controls all local arc lengths,
cutoffs, waiting choices and trials. The passive moment is at most the
cube of the trial width. Integer rounding costs at most its fourth power.

Adapted from Jianuo Xu, Cascade/TrialArcBounds,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.ShortFixed

open Kirchhoff.Cascade

open Trial ShortArcs Set Modal Filter
open Gluing (Pair)
open TrialArc (rate_eq)

variable {a : ℝ} {L₀ : Shift} {r β E L U m ζ : ℝ} {J S : ℕ} {Ω : Label → ℝ}

/-- On the entire set of retained labels, two labels per generation are
included in the moment. -/
theorem eventually_radiusCap (ha : 1 < a) (hL₀ : 0 < L₀.x) (hg : 1 < Scale.ratio a L₀)
    (hr : 0 < r) : ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} {w : ℕ → ℕ} {D : Data N w Pair},
    D.R = Scale.rad a L₀ r J → RadiusCap D a (Scale.eps J ^ 3) := by
  have ha0 := zero_lt_one.trans ha
  filter_upwards [Scale.eventually_moment ha hL₀ hg hr (show 0 < a^2 by positivity)
    3 0 (show 0 < (2 : ℕ) by decide) (show 0 < (1/2 : ℝ) by norm_num)]
    with J h N w D hR
  simp only [pow_zero, one_mul, ← pow_mul] at h
  intro P
  exact (radiusCap_of_summable ha0 h.1 hR P).trans (by linarith only [h.2])

theorem rate_fourth (ha : 1 ≤ a) (hS : Real.exp (4 * (J:ℝ)) ≤ (S:ℝ))
    (hΩ : Frequencies.Admissible S Ω) (j : ℕ) (i : Label) :
    |Frequencies.ρ S Ω a j i - Ω i / a ^ j| ≤ Scale.eps J ^ 4 := by
  have h := (Real.exp_pos _).le.trans hS
  calc
    _ ≤ 1 / (2 * S * a ^ j) := hΩ.scaled_rounding (zero_lt_one.trans_le ha) j i
    _ ≤ 1 / Real.exp (4 * (J:ℝ)) := by
      apply one_div_le_one_div_of_le (Real.exp_pos _)
      exact hS.trans ((le_mul_of_one_le_left h (show (1:ℝ) ≤ 2 by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)))
    _ = _ := by
      rw [one_div, ← Real.exp_neg, Scale.eps_pow, neg_mul]
      norm_num

theorem eventually_margin (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) :
    ∀ᶠ J : ℕ in atTop, MarginScale β E m (Scale.eps J) := by
  filter_upwards [eventually_marginScale zero_lt_one hβ hE hm] with J h
  simpa only [Cascade.δ, Scale.eps, Nat.cast_zero, add_zero, neg_mul, one_mul] using h 0

/-- Uniform smallness after the growth of the full flow. -/
theorem eventually_weight (β E H U T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, (β + ceiling β E + 2) * ((1 + U ^ 2) * Scale.eps J ^ 3) *
      Real.exp (K (β / 2) (ceiling β E) H * T) < ε := by
  have ht := (((Scale.eps_tendsto.pow 3).const_mul (1 + U ^ 2)).const_mul
    (β + ceiling β E + 2)).mul_const (Real.exp (K (β / 2) (ceiling β E) H * T))
  norm_num only [zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, zero_mul] at ht
  exact ht.eventually_lt_const hε

theorem eventually_close (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, C * Scale.eps J ^ 2 < ε := by
  have ht := (Scale.eps_tendsto.pow 2).const_mul C
  norm_num only [zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero] at ht
  exact ht.eventually_lt_const hε


/-- A freely chosen constant multiplying the quadratic error is allowed.
There is no constraint on a trial's history or on the length of a wait. -/
theorem eventually_bounds_small (ha : 1 < a) (hL₀ : 0 < L₀.x)
    (hg : 1 < Scale.ratio a L₀) (hr : 0 < r) (hβ : 0 < β) (hE : 0 ≤ E)
    (hm : 0 < m) (hL : 0 < L) (hU : 0 < U) (T : ℝ)
    (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1) :
    ∀ᶠ J : ℕ in atTop, ∀ {N S : ℕ} {w : ℕ → ℕ} {Ω : Label → ℝ}
      {D : Data N w Pair} {x : Table N w Pair},
      Real.exp (4 * (J:ℝ)) ≤ (S:ℝ) → ∀ (hΩ : Frequencies.Admissible S Ω),
      (∀ i : Label, L * a ^ i.1 ≤ Ω i) → (∀ i : Label, Ω i ≤ U * a ^ i.1) →
      D.R = Scale.rad a L₀ r J → D.δ = (fun _ => Scale.eps J) →
      0 ≤ D.α → x ∈ D.box → ∀ s : Node N w,
      2*m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => D.ref s i.val) →
      Bounds β E (3 * U / 2 * a) m T (L / 2) (ζ * Scale.eps J ^ 2)
        (fun i => freq (hΩ.embedding i.val)) (fun j => S * a ^ j) x s
        (fun i => Ω i.val.val / a ^ gen s) := by
  let V := 3 * U / 2
  let H₀ := V * a
  let g := growth (β / 2) β (ceiling β E) H₀ T
  have ha0 := zero_lt_one.trans ha
  have hV : 0 < V := by unfold V; positivity
  filter_upwards [eventually_radiusCap ha hL₀ hg hr, eventually_margin hβ.le hE hm,
    eventually_weight β E H₀ V T zero_lt_one, Scale.eps_tendsto.eventually_le_const hζ,
    Scale.eventually_eps ((2 * g)^2) hζ,
    eventually_close (β + E + 3) (show 0 < m^2 / 2 by positivity)]
    with J hcap hmargin hw hε hflow hsmall N S w Ω D x hS hΩ hl hu hR hδ hαD hx s href
  have hD : MarginScale β E m (D.δ (gen s)) := by rw [hδ]; exact hmargin
  have hM := Data.ideal_margin hx s hβ.le hE hαD hD href
  have hsq := sq_le (Scale.eps_pos J).le (Scale.eps_le_one J)
  have hζ' := mul_le_of_le_one_left (sq_nonneg (Scale.eps J)) hζ₁
  refine bounds_of_cap (U := V) hβ hE ha.le hm (by positivity) (by positivity) hx (hcap hR)
    hM (hζ'.trans (hsq.trans (Scale.eps_le_one J)))
    ((mul_le_mul_of_nonneg_left hζ' (by positivity : 0 ≤ β + E + 3)).trans hsmall.le)
    ?_ ?_ hw ?_ ?_ ?_ ?_
  · rw [pow_succ' (Scale.eps J) 2]
    exact mul_le_mul_of_nonneg_right hε (sq_nonneg _)
  · change (2 * g)^2 * Scale.eps J ^ 3 ≤ _
    rw [pow_succ' (Scale.eps J) 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hflow (sq_nonneg _)
  · intro i
    rw [rate_eq]
    exact hΩ.rho_pos ha0 _ _
  · intro i
    rw [rate_eq, abs_of_pos (hΩ.rho_pos ha0 _ _)]
    exact (hΩ.scaled_shape ha0 _ _ (hl _) (hu _)).2.trans
      (mul_le_mul_of_nonneg_left (div_le_self (by positivity) (one_le_pow₀ ha.le)) hV.le)
  · intro i hi
    rw [rate_eq]
    exact hΩ.active_bound ha.le hL hU (hl _) (hu _) ((mem_activeModes s _).mp hi)
  · intro i
    rw [rate_eq]
    refine (rate_fourth ha.le hS hΩ _ _).trans ?_
    rw [show (4:ℕ) = 2 + 2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (hsq.trans hε) (sq_nonneg _)

theorem eventually_bounds (ha : 1 < a) (hL₀ : 0 < L₀.x)
    (hg : 1 < Scale.ratio a L₀) (hr : 0 < r) (hβ : 0 < β) (hE : 0 ≤ E)
    (hm : 0 < m) (hL : 0 < L) (hU : 0 < U) (T : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N S : ℕ} {w : ℕ → ℕ} {Ω : Label → ℝ}
      {D : Data N w Pair} {x : Table N w Pair},
      Real.exp (4 * (J:ℝ)) ≤ (S:ℝ) → ∀ (hΩ : Frequencies.Admissible S Ω),
      (∀ i : Label, L * a ^ i.1 ≤ Ω i) → (∀ i : Label, Ω i ≤ U * a ^ i.1) →
      D.R = Scale.rad a L₀ r J → D.δ = (fun _ => Scale.eps J) →
      0 ≤ D.α → x ∈ D.box → ∀ s : Node N w,
      2*m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => D.ref s i.val) →
      Bounds β E (3 * U / 2 * a) m T (L / 2) (Scale.eps J ^ 2)
        (fun i => freq (hΩ.embedding i.val)) (fun j => S * a ^ j) x s
        (fun i => Ω i.val.val / a ^ gen s) := by

  simpa only [one_mul] using
    eventually_bounds_small ha hL₀ hg hr hβ hE hm hL hU T zero_lt_one le_rfl

#print axioms eventually_radiusCap
#print axioms rate_fourth
#print axioms eventually_bounds_small
#print axioms eventually_bounds

end Kirchhoff.Gevrey.ShortFixed
