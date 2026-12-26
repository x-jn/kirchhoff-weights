module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The low-velocity section and the first return

A strictly positive slope gives uniqueness only inside the event window. To rule out
earlier zeros, we use a real-variable alternative to winding-number estimates. On a short
interval containing a stationary point, a solution of `x'' = -c x` cannot change sign
unless it vanishes identically. The argument uses the oscillation (maximum minus minimum)
of `x`, so no lower bound on its amplitude is needed.
-/

namespace Kirchhoff.Certificate.FirstReturn

open Set

/-- Bounds for a point on the doubled energy surface of the two-mode calculation. -/
theorem energy_bounds {x y p v : ℝ}
    (he : p ^ 2 + v ^ 2 + 1 / 2000 * (x ^ 2 + y ^ 2) +
      (x ^ 2 + y ^ 2) ^ 2 / 2 = 1001 / 2000) :
    x ^ 2 + y ^ 2 ≤ 1 ∧
    (0 < 1 / 2000 + x ^ 2 + y ^ 2 ∧ 1 / 2000 + x ^ 2 + y ^ 2 ≤ 2001 / 2000) ∧
    |p| ≤ 1 ∧ |18 / 5 * v| ≤ 4 := by
  have hs : x ^ 2 + y ^ 2 ≤ 1 := by
    by_contra! h
    nlinarith only [he, sq_nonneg p, sq_nonneg v, h, sq_nonneg (x ^ 2 + y ^ 2 - 1)]
  have hv : p ^ 2 + v ^ 2 ≤ 1001 / 2000 := by
    linarith only [he, sq_nonneg x, sq_nonneg y, sq_nonneg (x ^ 2 + y ^ 2)]
  refine ⟨hs, ⟨by linarith only [sq_nonneg x, sq_nonneg y], by linarith only [hs]⟩, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith only [hv, sq_nonneg v, sq_nonneg (p - 1), sq_nonneg (p + 1)]
  · rw [abs_le]
    constructor <;> nlinarith only [hv, sq_nonneg p, sq_nonneg (v - 1), sq_nonneg (v + 1)]

private theorem ratio_on_segment {a b r u : ℝ} (hr : r ∈ Icc a b) (hu : u ∈ Icc a b)
    (hne : r ≠ u) (F F' G G' : ℝ → ℝ)
    (hF : ∀ s, HasDerivAt F (F' s) s) (hG : ∀ s, HasDerivAt G (G' s) s) :
    ∃ s ∈ Icc a b, s ≠ u ∧ (G u - G r) * F' s = (F u - F r) * G' s := by
  have aux (i j : ℝ) (hij : i < j) :=
    exists_ratio_hasDerivAt_eq_ratio_slope F F' hij
      (fun s _ => (hF s).continuousAt.continuousWithinAt) (fun s _ => hF s)
      G G' (fun s _ => (hG s).continuousAt.continuousWithinAt) (fun s _ => hG s)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨s, hs, he⟩ := aux r u h
    exact ⟨s, Icc_subset_Icc hr.1 hu.2 (Ioo_subset_Icc_self hs), hs.2.ne, he⟩
  · obtain ⟨s, hs, he⟩ := aux u r h
    exact ⟨s, Icc_subset_Icc hu.1 hr.2 (Ioo_subset_Icc_self hs), hs.1.ne', by linarith only [he]⟩

variable {x p c : ℝ → ℝ}

/-- Taylor's identity at a stationary point, in either direction in time.
Cauchy's mean value theorem applies to `x(s) + (u-s)p(s)` and `(s-u)²`. -/
private theorem stationary_expansion
    (hx : ∀ t, HasDerivAt x (p t) t) (hp : ∀ t, HasDerivAt p (-c t * x t) t)
    {a b r u : ℝ} (hr : r ∈ Icc a b) (hu : u ∈ Icc a b) (hpr : p r = 0) :
    ∃ s ∈ Icc a b, x u = x r - (c s * (u - r) ^ 2 / 2) * x s := by
  by_cases hru : r = u
  · exact ⟨r, hr, by rw [hru]; ring⟩
  let F := fun s => x s + (u - s) * p s
  let F' := fun s => (s - u) * c s * x s
  let G := fun s => (s - u) * (s - u)
  let G' := fun s => 2 * (s - u)
  have hF (s : ℝ) : HasDerivAt F (F' s) s := by
    convert (hx s).fun_add (((hasDerivAt_id' s).const_sub u).fun_mul (hp s)) using 1
    dsimp [F']
    ring
  have hG (s : ℝ) : HasDerivAt G (G' s) s := by
    have h := (hasDerivAt_id' s).sub_const u
    convert h.fun_mul h using 1
    dsimp [G']
    ring
  obtain ⟨s, hs, hsu, he⟩ := ratio_on_segment hr hu hru F F' G G' hF hG
  refine ⟨s, hs, mul_right_cancel₀ (sub_ne_zero.mpr hsu) ?_⟩
  dsimp [F, F', G, G'] at he
  rw [hpr] at he
  linarith only [he]

/-- A short interval containing both a stationary point and a zero can carry only
the zero solution. The Taylor factor is at most `3/5` under the indicated bounds. -/
private theorem short_zero
    (hx : ∀ t, HasDerivAt x (p t) t) (hp : ∀ t, HasDerivAt p (-c t * x t) t)
    (hc : ∀ t, 0 < c t ∧ c t ≤ 2001 / 2000)
    {a b r z : ℝ} (hsize : b - a ≤ 21 / 20)
    (hr : r ∈ Icc a b) (hpr : p r = 0) (hz : z ∈ Icc a b) (hxz : x z = 0) :
    ∀ u ∈ Icc a b, x u = 0 := by
  have hcont : ContinuousOn x (Icc a b) := fun s _ => (hx s).continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmin⟩ : ∃ m ∈ Icc a b, ∀ t ∈ Icc a b, x m ≤ x t :=
    isCompact_Icc.exists_isMinOn ⟨r, hr⟩ hcont
  obtain ⟨M, hM, hmax⟩ : ∃ M ∈ Icc a b, ∀ t ∈ Icc a b, x t ≤ x M :=
    isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ hcont
  have hm0 : x m ≤ 0 := (hmin z hz).trans_eq hxz
  have hM0 : 0 ≤ x M := hxz ▸ hmax z hz
  have bounds (u : ℝ) (hu : u ∈ Icc a b) :
      x r - 3 / 5 * x M ≤ x u ∧ x u ≤ x r - 3 / 5 * x m := by
    obtain ⟨s, hs, he⟩ := stationary_expansion hx hp hr hu hpr
    have hsq : (u - r) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith only [hu.1, hr.2, hsize]) (by linarith only [hu.2, hr.1, hsize])
    have hl : 0 ≤ c s * (u - r) ^ 2 / 2 :=
      div_nonneg (mul_nonneg (hc s).1.le (sq_nonneg _)) (by norm_num)
    have ht : c s * (u - r) ^ 2 / 2 ≤ 3 / 5 := by
      linarith only [mul_le_mul (hc s).2 hsq (sq_nonneg (u - r)) (by norm_num)]
    rw [he]
    constructor
    · exact sub_le_sub_left ((mul_le_mul_of_nonneg_left (hmax s hs) hl).trans
        (mul_le_mul_of_nonneg_right ht hM0)) _
    · exact sub_le_sub_left ((mul_le_mul_of_nonpos_right ht hm0).trans
        (mul_le_mul_of_nonneg_left (hmin s hs) hl)) _
  intro u hu
  linarith only [hm0, hM0, (bounds m hm).1, (bounds M hM).2, hmin u hu, hmax u hu]

/-- Two distinct zeros of velocity at most `21/10` apart force both endpoint
positions to vanish. This works even when no nonvanishing condition on the pair is given. -/
theorem short_stops
    (hx : ∀ t, HasDerivAt x (p t) t) (hp : ∀ t, HasDerivAt p (-c t * x t) t)
    (hc : ∀ t, 0 < c t ∧ c t ≤ 2001 / 2000)
    {a b : ℝ} (hab : a < b) (hsize : b - a ≤ 21 / 10) (ha : p a = 0) (hb : p b = 0) :
    x a = 0 ∧ x b = 0 := by
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_zero (f' := fun s => -c s * x s) hab
    (fun s _ => (hp s).continuousAt.continuousWithinAt) (ha.trans hb.symm) (fun s _ => hp s)
  have hxz : x z = 0 := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (hc z).1.ne')
  let m := (a + b) / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hl {z : ℝ} := short_zero hx hp hc (z := z) (a := a) (b := m) (by dsimp [m]; linarith)
    (left_mem_Icc.mpr ham) ha
  have hr {z : ℝ} := short_zero hx hp hc (z := z) (a := m) (b := b) (by dsimp [m]; linarith)
    (right_mem_Icc.mpr hmb) hb
  have hxm : x m = 0 := by
    rcases le_total z m with h | h
    · exact hl ⟨hz.1.le, h⟩ hxz m (right_mem_Icc.mpr ham)
    · exact hr ⟨h, hz.2.le⟩ hxz m (left_mem_Icc.mpr hmb)
  exact ⟨hl (right_mem_Icc.mpr ham) hxm a (left_mem_Icc.mpr ham),
    hr (left_mem_Icc.mpr hmb) hxm b (right_mem_Icc.mpr hmb)⟩

/-- No earlier return is possible, including times outside the certified event window. -/
theorem no_earlier_zero {T : ℝ}
    (hx : ∀ t, HasDerivAt x (p t) t) (hp : ∀ t, HasDerivAt p (-c t * x t) t)
    (hc : ∀ t, 0 < c t ∧ c t ≤ 2001 / 2000)
    (hx0 : 0 < x 0) (hp0 : p 0 = 0) (hT : T ≤ 401 / 100) (hxT : x T < 0) (hpT : p T = 0) :
    ∀ t ∈ Ioo 0 T, p t ≠ 0 := by
  intro t ht hpt
  rcases le_total t (T / 2) with h | h
  · exact hx0.ne' (short_stops hx hp hc ht.1 (by linarith only [h, hT]) hp0 hpt).1
  · exact hxT.ne (short_stops hx hp hc ht.2 (by linarith only [h, hT]) hpt hpT).2

/-- The mean value increment with both endpoints in the same enclosure, including
a zero step or a backward step. -/
theorem increment {f d : ℝ → ℝ} {a b r u : ℝ}
    (hf : ∀ s, HasDerivAt f (d s) s) (hr : r ∈ Icc a b) (hu : u ∈ Icc a b) :
    ∃ s ∈ Icc a b, f u - f r = (u - r) * d s := by
  by_cases hru : r = u
  · exact ⟨r, hr, by rw [hru]; ring⟩
  obtain ⟨s, hs, _, he⟩ :=
    ratio_on_segment hr hu hru f d (fun s => s) (fun _ => 1) hf hasDerivAt_id'
  exact ⟨s, hs, by simpa only [mul_one] using he.symm⟩

/-- Conservation in the physical velocity coordinates of the real Taylor integration.
The high mode is stored as `q = y' = (18/5)v`. -/
theorem energy_conserved {x y p q : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (p t) t) (hy : ∀ t, HasDerivAt y (q t) t)
    (hp : ∀ t, HasDerivAt p (-(1 / 2000 + x t ^ 2 + y t ^ 2) * x t) t)
    (hq : ∀ t, HasDerivAt q (-((18 / 5) ^ 2) * (1 / 2000 + x t ^ 2 + y t ^ 2) * y t) t)
    (he0 : p 0 ^ 2 + (q 0 / (18 / 5)) ^ 2 + 1 / 2000 * (x 0 ^ 2 + y 0 ^ 2) +
      (x 0 ^ 2 + y 0 ^ 2) ^ 2 / 2 = 1001 / 2000) (t : ℝ) :
    p t ^ 2 + (q t / (18 / 5)) ^ 2 + 1 / 2000 * (x t ^ 2 + y t ^ 2) +
      (x t ^ 2 + y t ^ 2) ^ 2 / 2 = 1001 / 2000 := by
  let E := fun s => p s ^ 2 + (q s / (18 / 5)) ^ 2 + 1 / 2000 * (x s ^ 2 + y s ^ 2) +
    (x s ^ 2 + y s ^ 2) ^ 2 / 2
  have hE (s : ℝ) : HasDerivAt E 0 s := by
    have hX := ((hx s).fun_pow 2).fun_add ((hy s).fun_pow 2)
    have hV := ((hp s).fun_pow 2).fun_add (((hq s).div_const (18 / 5)).fun_pow 2)
    apply ((hV.fun_add (hX.const_mul (1 / 2000))).fun_add ((hX.fun_pow 2).div_const 2)).congr_deriv
    norm_num
    ring
  obtain ⟨s, _, hs⟩ := increment (d := fun _ => 0) hE
    (left_mem_uIcc (a := 0) (b := t)) right_mem_uIcc
  rw [mul_zero] at hs
  exact (sub_eq_zero.mp hs).trans he0

/-- Existence, uniqueness, sign and the mean value time correction. The hypotheses
cover both choices of the window radius in the two integrations. -/
theorem event {τ w : ℝ}
    (hx : ∀ t, HasDerivAt x (p t) t) (hp : ∀ t, HasDerivAt p (-c t * x t) t)
    (hc : ∀ t, 0 < c t ∧ c t ≤ 2001 / 2000)
    (hx0 : 0 < x 0) (hp0 : p 0 = 0)
    (hτ : τ ∈ Ioo 3 4) (hw : w ≤ 1 / 100) (hpτ : |p τ| < w / 2)
    (hslope : ∀ t ∈ Icc (τ - w) (τ + w), 1 / 2 < -c t * x t) :
    ∃ T ∈ Ioo (τ - w) (τ + w), p T = 0 ∧ x T < 0 ∧ (∀ t ∈ Ioo 0 T, p t ≠ 0) ∧
      (∀ t ∈ Icc (τ - w) (τ + w), p t = 0 → t = T) ∧
      ∃ s ∈ Icc (τ - w) (τ + w), T - τ = -p τ / (-c s * x s) := by
  have hw0 : 0 < w := by linarith only [hpτ, abs_nonneg (p τ)]
  have hleft : τ - w < τ := sub_lt_self _ hw0
  have hright : τ < τ + w := lt_add_of_pos_right _ hw0
  have hcenter : τ ∈ Icc (τ - w) (τ + w) := ⟨hleft.le, hright.le⟩
  have hab := (hleft.trans hright).le
  have growth (a b : ℝ) (ha : a ∈ Icc (τ - w) (τ + w)) (hb : b ∈ Icc (τ - w) (τ + w))
      (hlt : a < b) : (b - a) * (1 / 2) < p b - p a := by
    obtain ⟨s, hs, he⟩ := increment (d := fun t => -c t * x t) hp ha hb
    rw [he]
    exact mul_lt_mul_of_pos_left (hslope s hs) (sub_pos.mpr hlt)
  have hbracket : 0 ∈ Ioo (p (τ - w)) (p (τ + w)) := by
    constructor
    · linarith only [(abs_lt.mp hpτ).2, growth _ _ (left_mem_Icc.mpr hab) hcenter hleft]
    · linarith only [(abs_lt.mp hpτ).1, growth _ _ hcenter (right_mem_Icc.mpr hab) hright]
  have hcont : ContinuousOn p (Icc (τ - w) (τ + w)) :=
    fun s _ => (hp s).continuousAt.continuousWithinAt
  obtain ⟨T, hT, hpT⟩ := intermediate_value_Ioo hab hcont hbracket
  have hTi := Ioo_subset_Icc_self hT
  have hxT : x T < 0 := by
    by_contra! h
    linarith only [hslope T hTi, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc T).1.le) h]
  have hupper : T ≤ 401 / 100 := by linarith only [hT.2, hw, hτ.2]
  refine ⟨T, hT, hpT, hxT, no_earlier_zero hx hp hc hx0 hp0 hupper hxT hpT, ?_, ?_⟩
  · intro t ht hpt
    rcases lt_trichotomy t T with h | h | h
    · linarith only [growth _ _ ht hTi h, h, hpt, hpT]
    · exact h
    · linarith only [growth _ _ hTi ht h, h, hpt, hpT]
  · obtain ⟨s, hs, he⟩ := increment (d := fun t => -c t * x t) hp hcenter hTi
    have hpos : 0 < -c s * x s := by linarith only [hslope s hs]
    refine ⟨s, hs, (eq_div_iff hpos.ne').mpr ?_⟩
    rw [← he, hpT, zero_sub]

end Kirchhoff.Certificate.FirstReturn
