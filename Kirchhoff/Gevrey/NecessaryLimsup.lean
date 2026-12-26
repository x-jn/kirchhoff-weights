module

public import Kirchhoff.Gevrey.NecessaryIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# From integrated to pointwise growth

On a terminal interval a bound for the scaled amplitude gives an
antitone difference of primitives. Its upper bound disappears after
multiplication by a positive power of the remaining time.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter
open scoped Topology

variable {X : Flow} {T t s r b : ℝ}

private theorem exp_pos_of_order (hs : 1 < s) : 0 < exponent s := by
  have hp : 1 < power s := (lt_div_iff₀ (sub_pos.mpr hs)).mpr (by linarith)
  unfold exponent
  linarith

private theorem time_pow_vanish {k : ℝ} (hk : 0 < k) (T : ℝ) :
    Tendsto (fun t => (T - t)^k) (𝓝[<] T) (𝓝 0) := by
  have hid : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := tendsto_id'.mpr nhdsWithin_le_nhds
  simpa only [sub_self, Real.zero_rpow hk.ne'] using
    ((tendsto_const_nhds (x := T)).sub hid).rpow_const (p := k) (.inr hk.le)

private theorem primitive_deriv (hk : 0 < exponent s) (ht : t < T) (b : ℝ) :
    HasDerivAt (fun y => b^2 / exponent s * (T-y)^(-exponent s))
      (b^2 / ((T-t)^power s)^2) t := by
  have hp := sub_pos.mpr ht
  apply ((((hasDerivAt_id' t).const_sub T).rpow_const (p := -exponent s)
    (.inl hp.ne')).const_mul (b^2 / exponent s)).congr_deriv
  have he : -exponent s - 1 = -(power s * ((2:ℕ) : ℝ)) := by
    unfold exponent
    push_cast
    ring
  rw [he, Real.rpow_neg hp.le, Real.rpow_mul_natCast hp.le]
  field_simp

private theorem Valid.primitive_ceiling (h : X.Valid T) (hk : 0 < exponent s)
    (hu : ∀ᶠ t in 𝓝[<] T, (T-t)^power s * X.M t ≤ b) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, (T-t)^exponent s * X.F t ≤
      b^2 / exponent s + (T-t)^exponent s * C := by
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T ∧ (T-t)^power s * X.M t ≤ b :=
    (eventually_mem_set.mpr (Ico_mem_nhdsLT h.positive)).and hu
  obtain ⟨a, ha, ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  let g := fun t : ℝ => X.F t - b^2 / exponent s * (T-t)^(-exponent s)
  let dg := fun t : ℝ => X.M2 t - b^2 / ((T-t)^power s)^2
  have hd (t : ℝ) (ht : t ∈ Ioo a T) : HasDerivWithinAt g (dg t) (Ioo a T) t := by
    have hsub : Ioo a T ⊆ Ici 0 := fun _ hv => (ha' hv).1.1
    exact ((h.F_deriv (ha' ht).1).mono hsub).fun_sub
      (primitive_deriv hk ht.2 b).hasDerivWithinAt
  have hdec : AntitoneOn g (Ioo a T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo a T)
      (fun t ht => (hd t ht).continuousWithinAt) (f' := dg)
    · rw [isOpen_Ioo.interior_eq]
      exact hd
    · rw [isOpen_Ioo.interior_eq]
      intro t ht
      have ht' : t ∈ Ico 0 T ∧ (T-t)^power s * X.M t ≤ b := ha' ht
      have hx := Real.rpow_pos_of_pos (sub_pos.mpr ht.2) (power s)
      have hm : 0 ≤ X.M t := Real.sqrt_nonneg _
      have hsquare := pow_le_pow_left₀ (mul_nonneg hx.le hm) ht'.2 2
      rw [mul_pow, h.sq ht'.1, mul_comm] at hsquare
      exact sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hx)).mpr hsquare)
  obtain ⟨t₀, h₀, ht₀⟩ := exists_between (show a < T from ha)
  refine ⟨g t₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
  have hi := hdec ⟨h₀, ht₀⟩ ⟨h₀.trans ht.1, ht.2⟩ ht.1.le
  have hx := Real.rpow_pos_of_pos (sub_pos.mpr ht.2) (exponent s)
  change X.F t - b^2 / exponent s * (T-t)^(-exponent s) ≤ g t₀ at hi
  rw [Real.rpow_neg (sub_pos.mpr ht.2).le] at hi
  have hm := mul_le_mul_of_nonneg_left hi hx.le
  rw [mul_sub, mul_left_comm ((T-t)^exponent s) (b^2 / exponent s),
    mul_inv_cancel₀ hx.ne', mul_one] at hm
  linarith only [hm]

/-- A pointwise lower bound for the upper limit, expressed using
frequent inequalities so that unbounded scaled amplitudes are included. -/
theorem Valid.point_threshold (h : X.Valid T) (hs : 1 < s) (hr : 0 < r) (hE : 0 < X.E)
    (hi : ∀ b : ℝ, b < threshold X.E s r → ∀ᶠ t in 𝓝[<] T, b ≤ (T-t)^exponent s * X.F t) :
    ∀ b : ℝ, b < √(exponent s * threshold X.E s r) →
      ∃ᶠ t in 𝓝[<] T, b < (T-t)^power s * X.M t := by
  intro b hb
  have hk := exp_pos_of_order hs
  have hL : 0 < √(exponent s * threshold X.E s r) := by
    unfold threshold
    positivity
  let B := max b 0
  have hb' : B < √(exponent s * threshold X.E s r) := max_lt hb hL
  have hlt : B^2 / exponent s < threshold X.E s r :=
    (div_lt_iff₀ hk).mpr (by rw [mul_comm]; exact (Real.lt_sqrt (le_max_right b 0)).mp hb')
  obtain ⟨d, hd, hd'⟩ := exists_between hlt
  by_contra hbad
  have hu : ∀ᶠ t in 𝓝[<] T, (T-t)^power s * X.M t ≤ B :=
    (not_frequently.mp hbad).mono fun _ ht => (not_lt.mp ht).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := h.primitive_ceiling hk hu
  have hl : Tendsto (fun t => B^2 / exponent s + (T-t)^exponent s * C)
      (𝓝[<] T) (𝓝 (B^2 / exponent s)) := by
    simpa only [zero_mul, add_zero] using
      (((time_pow_vanish hk T).mul_const C).const_add (B^2 / exponent s))
  obtain ⟨_, hlower, hupper, hlt'⟩ := ((hi d hd').and (hC.and (hl.eventually_lt_const hd))).exists
  exact hlt'.not_ge (hlower.trans hupper)

/-- One order chosen after the desired polynomial exponent already suffices.
The order and the positive radius may both depend on this exponent. -/
theorem Valid.every_power (h : X.Valid T) (hE : 0 < X.E)
    (hp : ∀ s : ℝ, 1 < s → ∃ r : ℝ, 0 < r ∧
      ∀ b : ℝ, b < √(exponent s * threshold X.E s r) →
        ∃ᶠ t in 𝓝[<] T, b < (T-t)^power s * X.M t) :
    ∀ m : ℝ, 0 < m → ∀ b : ℝ, ∃ᶠ t in 𝓝[<] T, b < (T-t)^m * X.M t := by
  intro m hm b
  let s := 1 + 1 / m
  have hs : 1 < s := lt_add_of_pos_right _ (by positivity)
  have he : power s = m + 1 := by
    unfold power s
    rw [add_sub_cancel_left]
    field_simp
  obtain ⟨r, hr, hpt⟩ := hp s hs
  have hk := exp_pos_of_order hs
  have hd : 0 < √(exponent s * threshold X.E s r) := by
    unfold threshold
    positivity
  obtain ⟨d, hd₀, hd'⟩ := exists_between hd
  have hsmall : ∀ᶠ t in 𝓝[<] T, (T-t)*b < d := by
    have hx := (time_pow_vanish (show (0 : ℝ) < 1 by norm_num) T).mul_const b
    simpa only [Real.rpow_one, zero_mul] using
      hx.eventually_lt_const (by simpa only [zero_mul] using hd₀ : 0 * b < d)
  refine ((hpt d hd').and_eventually
    ((eventually_mem_set.mpr (Ico_mem_nhdsLT h.positive)).and hsmall)).mono ?_
  rintro t ⟨ht, hmem, ht'⟩
  have hx := sub_pos.mpr hmem.2
  rw [he, add_comm, Real.rpow_add hx, Real.rpow_one, mul_assoc] at ht
  exact lt_of_mul_lt_mul_left (ht'.trans ht) hx.le

/-- Change from physical time to positive time remaining. -/
theorem remaining_eventually {P : ℝ → ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝[<] T, P (T-t) t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), P h (T-h) := by
  have ht : Tendsto (fun h : ℝ => T - h) (𝓝[>] 0) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_zero] using hid.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact sub_lt_self T hh
  simpa only [sub_sub_cancel] using ht.eventually hP

/-- The same time substitution for the frequent inequalities used to
state a lower bound on a limit superior. -/
theorem remaining_frequently {P : ℝ → ℝ → Prop}
    (hP : ∃ᶠ t in 𝓝[<] T, P (T-t) t) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), P h (T-h) := by
  have ht : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_self] using hid.const_sub T
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  intro hbad
  apply hP
  simpa only [sub_sub_cancel] using ht.eventually hbad

#print axioms remaining_eventually
#print axioms remaining_frequently
#print axioms Valid.point_threshold
#print axioms Valid.every_power

end Kirchhoff.Necessary.Flow
