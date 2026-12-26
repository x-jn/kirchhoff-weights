module

public import Kirchhoff.Gevrey.FixedArcsData
public import Kirchhoff.Gevrey.FixedTerminalNear

@[expose] public section

/-!
# Uniform passive bounds on the short arcs

A weighted estimate on all labels keeps the coefficient variation controlled,
including when the passive frequency is much higher than the active scale.
The threshold is chosen before the integer injection and the truncation.

Adapted from Jianuo Xu, `Analysis/TrialApproximation` and `Cascade/ShortArcs`,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ArcTable

open Gluing Set Filter Real
open Gevrey.NearWeights (Lower envelope)
open Gevrey.FarSum (profile profileFactor profile_weight)
open scoped Topology

variable {N : ℕ} {w : ℕ → ℕ} {a r U η l u β E : ℝ} {L : Gevrey.Shift} {J : ℝ}
  {e : Label ↪ ℕ} {H : ℕ → ℝ} {A : ArcTable N w}

/-- The energy bootstrap is imposed on the unscaled label weights, before
selecting the physical frequency scale. -/
structure FixedSmall (η : ℝ) (H : ℕ → ℝ) (a β U u : ℝ) : Prop where
  summable : Summable (fun j : ℕ => (1 + a ^ (2*j)) * fixedRadius η H j ^ 2)
  weighted : (β + 2 + 2) * ((1 + U^2) * (2 *
    ∑' j, (1 + a ^ (2*j)) * fixedRadius η H j ^ 2)) *
    exp (ShortArcs.K (β/2) 2 (U*a) * u) < 1

private theorem weighted_series (h : Lower a L J H) (hη : 0 < η) :
    Summable (fun j : ℕ => (1 + a ^ (2*j)) * exp (-η * H j)) := by
  have ha := zero_lt_one.trans h.growth
  have hsum := (h.weighted_generations (half_pos hη) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) 1 2).mul_left 2
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hsum
  intro j
  have hf := (pow_pos ha j).le
  have hb : a^j ≤ exp (2 * √(a^j)) := by
    have h₀ : √(a^j) ≤ exp (√(a^j)) := by linarith [Real.add_one_le_exp (√(a^j))]
    have h₁ := pow_le_pow_left₀ (sqrt_nonneg _) h₀ 2
    rw [Real.sq_sqrt hf] at h₁
    rwa [two_mul, Real.exp_add, ← sq]
  have h₂ := pow_le_pow_left₀ hf hb 2
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc] at h₂
  rw [one_mul, one_mul, ← Real.exp_natCast_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (-(η / 2) * H j) = -η * H j by ring, ← Real.sqrt_eq_rpow,
    ← mul_assoc, Nat.mul_comm 2 j, pow_mul]
  have h₃ : 1 ≤ (a ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ h.growth.le)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [h₂, h₃]

/-- Uniform over all waits above the lower clock. -/
theorem eventually_fixed_small (ha : 1 < a) (hL : 0 < L.x) (hη : 0 < η) (hβ : 0 < β)
    (U u : ℝ) :
    ∀ᶠ J : ℝ in atTop, ∀ H : ℕ → ℝ, Lower a L J H → FixedSmall η H a β U u := by
  let f (j : ℕ) := a^j * profile L j
  let B := profileFactor a L
  have hw := profile_weight ha hL
  have hB : 0 < B := zero_lt_one.trans_le hw.factor
  have h₁ : Lower a L 1 f := ⟨ha, hL, le_rfl, by intro j; simp [f]⟩
  have hs := weighted_series h₁ hη
  let K := ∑' j : ℕ, (1 + a^(2*j)) * exp (-η * f j)
  let V := exp (ShortArcs.K (β/2) 2 (U*a) * u)
  have hlim : Tendsto (fun J : ℝ => exp (-(η/B) * J^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg
      (neg_neg_of_pos (div_pos hη hB)))
  have hlim' : Tendsto (fun J : ℝ => (β+2+2) * ((1+U^2) *
      (2 * (exp (-(η/B) * J^2) * K))) * V) atTop (𝓝 0) := by
    simpa using (((((hlim.mul_const K).const_mul 2).const_mul (1+U^2)).const_mul
      (β+2+2)).mul_const V)
  filter_upwards [hlim'.eventually_lt_const zero_lt_one] with J hJ H h
  have ha₀ := zero_lt_one.trans ha
  have hmaj := hs.mul_left (exp (-(η/B) * J^2))
  have hle (j : ℕ) : (1 + a^(2*j)) * fixedRadius η H j ^ 2 ≤
      exp (-(η/B) * J^2) * ((1+a^(2*j)) * exp (-η * f j)) := by
    have hlow : J^2 / B ≤ H j := by
      apply le_trans _ (h.waits j)
      rw [mul_assoc, div_le_iff₀ hB]
      exact (show J ^ 2 ≤ J ^ 2 * (B * (a ^ j * profile L j)) from
        le_mul_of_one_le_right (sq_nonneg _) (hw.ge_one j)).trans_eq (by ring)
    have hlow' := mul_le_mul_of_nonneg_left hlow hη.le
    rw [fixedRadius, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_left_comm (exp _),
      ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [show -(η/B) * J^2 = -(η * (J^2 / B)) by ring]
    linarith only [hlow', mul_le_mul_of_nonneg_left (show f j ≤ H j from h.base j) hη.le]
  have hs' := Summable.of_nonneg_of_le (fun j => by positivity) hle hmaj
  refine ⟨hs', lt_of_le_of_lt ?_ hJ⟩
  have ht := hs'.tsum_le_tsum hle hmaj
  rw [tsum_mul_left] at ht
  unfold V K
  gcongr

theorem FixedSmall.weighted_input (hs : FixedSmall η H a β U u) (ha : 0 < a)
    {P : Finset (Mode N)} {ρ : Mode N → ℝ} (hρ : ∀ i ∈ P, |ρ i| ≤ U * a ^ i.val.1) :
    ∑ i ∈ P, (1 + ρ i ^ 2) * fixedRadius η H i.val.1 ^ 2 ≤
      (1 + U ^ 2) * (2 * ∑' j : ℕ, (1 + a ^ (2*j)) * fixedRadius η H j ^ 2) := by
  have h := ShortArcs.sum_all_labels hs.summable (fun n => by positivity) P
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + U ^ 2 by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hρ i hi) 2
  rw [sq_abs, mul_pow] at hb
  rw [← mul_assoc, Nat.mul_comm 2 i.val.1, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [sq_nonneg U, sq_nonneg (a ^ i.val.1)]

private theorem fixed_scale_bound (ha : 1 < a) (hr : 0 < r) (hU : 0 < U)
    (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1)) (j : ℕ) (i : Label) :
    |freq (e i) / (r * a ^ j)| ≤ U * a ^ i.1 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hf : 0 ≤ freq (e i) := by unfold freq; positivity
  rw [abs_of_nonneg (div_nonneg hf (by positivity)), div_le_iff₀ (by positivity)]
  refine (hu i).trans ?_
  calc
    _ = U * a ^ i.1 * r := by ring
    _ ≤ U * a ^ i.1 * r * a ^ j :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha.le)
    _ = _ := mul_assoc ..

private theorem fixed_active_scale (ha : 1 < a) (hr : 0 < r) (hU : 0 < U)
    (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1)) {m : ℕ} {i : Label}
    (hi : i ∈ activeAt m) : |freq (e i) / (r * a ^ (m/4))| ≤ U * a := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hf : 0 ≤ freq (e i) := by unfold freq; positivity
  rw [abs_of_nonneg (div_nonneg hf (by positivity)), div_le_iff₀ (by positivity)]
  refine (hu i).trans ?_
  rcases mem_active_generation hi with h | h
  · rw [h, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ha.le) hU.le
  · rw [h, pow_succ]
    exact le_of_eq (by ring)

/-- The initial passive energy bound uses the full set of actual modes. -/
private theorem fixed_passive_growth {t : ℝ} {z : Modal.State (Mode N)}
    {ρ : Mode N → ℝ} {P : Finset (Mode N)}
    (ha : 0 < a) (hβ : 0 < β) (hs : FixedSmall η H a β U u) (he : Modal.energy β z ≤ 2)
    (hρ : ∀ i ∈ P, |ρ i| ≤ U * a ^ i.val.1) (hH : ∀ i ∉ P, |ρ i| ≤ U * a)
    (hc : ∀ i ∈ P, |z.1 i| ≤ fixedRadius η H i.val.1 ∧ |z.2 i| ≤ fixedRadius η H i.val.1)
    (i : Mode N) (hi : i ∈ P) (ht : t ∈ Icc 0 u) :
    ‖ShortArcs.pair (Modal.flow β ρ z t) i‖ ≤
      amplification β U a u * fixedRadius η H i.val.1 := by
  have h₁ := ShortArcs.initial_W_bound (r := fun i : Mode N => fixedRadius η H i.val.1)
    hβ.le le_rfl he P ρ hc
  have h₂ := hs.weighted_input ha hρ
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hw := lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₃
    (Real.exp_pos (ShortArcs.K (β/2) 2 (U*a) * u)).le) hs.weighted
  have hr := fixedRadius_pos η H i.val.1
  have hp : ‖ShortArcs.pair z i‖ ≤ 2 * fixedRadius η H i.val.1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [ShortArcs.pair_sq]
    have hx := pow_le_pow_left₀ (abs_nonneg _) (hc i hi).1 2
    have hv := pow_le_pow_left₀ (abs_nonneg _) (hc i hi).2 2
    rw [sq_abs] at hx hv
    nlinarith [sq_nonneg (fixedRadius η H i.val.1)]
  refine (ShortArcs.pair_bound (half_pos hβ) (half_le_self hβ.le) le_rfl he hH hw i hp ht).trans ?_
  unfold amplification
  linarith

namespace FixedFits

theorem arc_passive (h : A.FixedFits e r a η H l u β E)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hr : 0 < r) (hU : 0 < U) (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1))
    (hs : FixedSmall η H a β U u) {s t : Node N w} (hst : Step s t)
    (i : Mode N) (hi : i.val ∉ activeAt (edge s)) {d : ℝ} (hd : d ∈ Icc 0 (A.τ s)) :
    let z := (A.fixedPlan e r a).arc β E (stamp s) d
    |z.1 i| ≤ amplification β U a u * fixedRadius η H i.val.1 ∧
    |z.2 i| ≤ amplification β U a u * fixedRadius η H i.val.1 := by
  let P := A.fixedPlan e r a
  let F := Finset.univ.filter (fun i : Mode N => i.val ∉ activeAt (edge s))
  have hρ : ∀ i ∈ F, |P.scaled (stamp s) i| ≤ U * a ^ i.val.1 := by
    intro j _
    unfold P
    rw [fixedPlan_scaled _ _ _ _ hst]
    exact fixed_scale_bound ha hr hU hu (gen s) j.val
  have hH : ∀ i ∉ F, |P.scaled (stamp s) i| ≤ U * a := by
    intro j hj
    simp [F] at hj
    unfold P
    rw [fixedPlan_scaled _ _ _ _ hst]
    exact fixed_active_scale ha hr hU hu hj
  have hd' : d ∈ Icc 0 u := ⟨hd.1, hd.2.trans (h.durations s t hst).2⟩
  have he : Modal.energy β (P.state β E (stamp s)) ≤ 2 :=
    (h.energy_step hst).le.trans (hE.2.trans (by norm_num))
  have hg := fixed_passive_growth (zero_lt_one.trans ha) hβ.1 hs he hρ hH
    (fun j hj => h.passive_input s j (Finset.mem_filter.mp hj).2) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hd'
  dsimp only
  rw [Schedule.arc, fixedPlan_B, sub_zero]
  exact ShortArcs.pair_coords hg

/-- Any point in the closed interval of a generation is on a short arc.
The join itself is covered by either adjacent generation. -/
theorem generation_passive (h : A.FixedFits e r a η H l u β E)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hr : 0 < r) (hU : 0 < U) (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1))
    (hs : FixedSmall η H a β U u) {j : ℕ} (hj : j < N) {t : ℝ}
    (ht : t ∈ Icc (Duration.start (genDuration w (A.fixedPlan e r a)) j)
      (Duration.start (genDuration w (A.fixedPlan e r a)) (j+1)))
    (i : Mode N) (hi : i.val.1 ≠ j) (hi' : i.val.1 ≠ j+1) :
    let z := (A.fixedPlan e r a).solution β E t
    let c := envelope e H (amplification β U a u) η (e i.val)
    |z.1 i| ≤ c ∧ |z.2 i| ≤ c := by
  let P := A.fixedPlan e r a
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨s, v, hsv, hg, d, hd, htv⟩ := schedule_cover
    (fun i => freq (e i.val)) A.x (fun j => r*a^j) A.τ A.C (fun j => by positivity) hj ht
  have hi₀ : i.val ∉ activeAt (edge s) := by
    intro hmem
    have hgen : i.val.1 = gen s ∨ i.val.1 = gen s+1 := mem_active_generation hmem
    rw [hg] at hgen
    exact hgen.elim hi hi'
  change t = P.time (stamp s) + d / P.scale (stamp s) at htv
  dsimp only
  rw [htv, P.all_arcs h.initial_margin h.matched hsv.stamp_lt d, Gevrey.NearWeights.on_label]
  exact h.arc_passive hβ hE ha hr hU hu hs hsv i hi₀ hd

theorem terminal_cap (h : A.FixedFits e r a η H l u β E)
    (U : ℝ) (i : Mode N) (hi : i.val.1 < N) :
    let P := A.fixedPlan e r a
    let c := envelope e H (amplification β U a u) η (e i.val)
    |(P.y P.steps i).1| ≤ c ∧ |(P.y P.steps i).2| ≤ c := by
  dsimp only
  rw [Gevrey.NearWeights.on_label]
  have hb := (h.terminal i hi).trans
    (le_mul_of_one_le_left (fixedRadius_pos _ _ _).le (amplification_ge β U a u))
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, fixedRadius] using hb

end FixedFits

#print axioms eventually_fixed_small
#print axioms FixedFits.generation_passive

end Kirchhoff.Cascade.Trial.ArcTable
