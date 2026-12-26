module

public import Damping.LocalBounds

@[expose] public section

/-!
# Quantitative control for the coefficient fixed point

For a Lipschitz input on a sufficiently short time interval we use one
constant K dominating both the initial coefficient and the reciprocal
coercivity. The difference estimate costs one power of the frequency after
taking a square root, so its integral requires only D-regularity.
-/

noncomputable section
open Set Filter
open scoped NNReal Topology

namespace Damping.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b ω g μ K t : ℝ} {k : ℝ≥0} {c d : ℝ → ℝ}
  {u₀ v₀ : E} {u v w z : ℝ → E}

/-- Class of short-time coefficients for which the modal estimates are uniform. -/
structure Controlled (a b μ K : ℝ) (k : ℝ≥0) (c : ℝ → ℝ) : Prop where
  pos : 0 < μ
  one : 1 ≤ K
  coercive : 1 ≤ K * μ
  exponential : Real.exp 2 ≤ K
  initial : c a ≤ K
  lower : ∀ s ∈ Icc a b, μ ≤ c s
  lip : LipschitzOnWith k c (Icc a b)
  short : b - a ≤ 1
  slow : (k : ℝ) / μ * (b - a) ≤ 1

theorem Controlled.truncate (hc : Controlled a b μ K k c) (ht : t ≤ b) :
    Controlled a t μ K k c where
  pos := hc.pos
  one := hc.one
  coercive := hc.coercive
  exponential := hc.exponential
  initial := hc.initial
  lower := fun s hs => hc.lower s (Icc_subset_Icc_right ht hs)
  lip := hc.lip.mono (Icc_subset_Icc_right ht)
  short := (sub_le_sub ht le_rfl).trans hc.short
  slow := (mul_le_mul_of_nonneg_left (sub_le_sub ht le_rfl)
    (div_nonneg k.2 hc.pos.le)).trans hc.slow

omit [InnerProductSpace ℝ E] in
theorem Controlled.bound_energy (hc : Controlled a b μ K k c)
    (ht : t ∈ Icc a b) (x v : E) :
    ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ K * Modal.energy (c t) x v := by
  have hk := zero_le_one.trans hc.one
  have hc' := hc.coercive.trans (mul_le_mul_of_nonneg_left (hc.lower t ht) hk)
  unfold Modal.energy
  linarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right hc.one (sq_nonneg ‖v‖)]

theorem IsModal.truncate (h : IsModal (Icc a b) a ω g c u₀ v₀ u v) (ht : t ≤ b) :
    IsModal (Icc a t) a ω g c u₀ v₀ u v where
  initialU := h.initialU
  initialV := h.initialV
  du := fun s hs => (h.du s (Icc_subset_Icc_right ht hs)).mono (Icc_subset_Icc_right ht)
  dv := fun s hs => (h.dv s (Icc_subset_Icc_right ht hs)).mono (Icc_subset_Icc_right ht)

/-- The modal norm is bounded by the initial modal norm, uniformly in frequency. -/
theorem IsModal.mass_bound (h : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (hc : Controlled a b μ K k c) (hg : 0 ≤ g) (ht : t ∈ Icc a b) :
    ‖ω • u t‖ ^ 2 + ‖v t‖ ^ 2 ≤ K ^ 3 * (‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
  have hc' := hc.truncate ht.2
  have hk := zero_le_one.trans hc.one
  have hE := (h.truncate ht.2).growth ht.1 hc.pos hg hc'.lip hc'.lower
  have hinit : Modal.energy (c a) (ω • u₀) v₀ ≤ K * (‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
    unfold Modal.energy
    linarith only [mul_le_mul_of_nonneg_right hc.initial (sq_nonneg ‖ω • u₀‖),
      mul_le_mul_of_nonneg_right hc.one (sq_nonneg ‖v₀‖)]
  have hexp := (Real.exp_le_exp.mpr (hc'.slow.trans (by norm_num : (1 : ℝ) ≤ 2))).trans
    hc.exponential
  calc
    _ ≤ K * Modal.energy (c t) (ω • u t) (v t) := hc.bound_energy ht _ _
    _ ≤ K * (K * (‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2) * K) :=
      mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul hinit hexp (by positivity) (by positivity))) hk
    _ = _ := by ring

private theorem IsModal.difference_mass_at_end
    (h : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (h' : IsModal (Icc a b) a ω g d u₀ v₀ w z)
    (hc : Controlled a b μ K k c) (hd : Controlled a b μ K k d)
    (hg : 0 ≤ g) (hab : a ≤ b)
    {D : ℝ} (hD : ∀ s ∈ Icc a b, |c s - d s| ≤ D) :
    ‖ω • u b - ω • w b‖ ^ 2 ≤
      (b - a) * ω ^ 2 * D ^ 2 * K ^ 5 * (‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
  have hk := zero_le_one.trans hc.one
  let X := fun s => ω • u s - ω • w s
  let V := fun s => v s - z s
  let F := fun s => (-(ω * (c s - d s))) • (ω • w s)
  let A := ω ^ 2 * D ^ 2 * (K ^ 3 * (‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2))
  have hA : 0 ≤ A := by unfold A; positivity
  have hF (s : ℝ) (hs : s ∈ Ico a b) : ‖F s‖ ^ 2 ≤ A := by
    have hs' := Ico_subset_Icc_self hs
    have hx := (le_add_of_nonneg_right (sq_nonneg ‖z s‖)).trans (h'.mass_bound hd hg hs')
    unfold F A
    rw [norm_smul, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hD s hs') 2) (sq_nonneg _)) hx
      (sq_nonneg _) (by positivity)
  have hX : ContinuousOn X (Icc a b) :=
    (continuousOn_const.smul (HasDerivWithinAt.continuousOn h.du)).sub
      (continuousOn_const.smul (HasDerivWithinAt.continuousOn h'.du))
  have hV : ContinuousOn V (Icc a b) :=
    (HasDerivWithinAt.continuousOn h.dv).sub (HasDerivWithinAt.continuousOn h'.dv)
  have hE := Modal.energy_growth_forced (ω := ω) (f := F) hab hc.pos k.2 hg hA
    hc.lip.continuousOn hc.lower (Modal.increment_le_of_lipschitzOnWith hc.lip)
    hX hV (h.sub_right h') hF
  have hzero : Modal.energy (c a) (X a) (V a) = 0 := by
    simp [Modal.energy, X, V, h.initialU, h.initialV, h'.initialU, h'.initialV]
  rw [hzero, zero_add] at hE
  have hexp : Real.exp (((k : ℝ) / μ + 1) * (b - a)) ≤ K := by
    apply le_trans _ hc.exponential
    rw [Real.exp_le_exp, add_mul, one_mul]
    linarith only [hc.slow, hc.short]
  have hba := sub_nonneg.mpr hab
  calc
    _ ≤ ‖X b‖ ^ 2 + ‖V b‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ K * Modal.energy (c b) (X b) (V b) := hc.bound_energy ⟨hab, le_rfl⟩ _ _
    _ ≤ K * ((b - a) * A * K) := mul_le_mul_of_nonneg_left
      (hE.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) hk
    _ = _ := by unfold A; ring

/-- Pointwise stability for the strain density. Only one power of frequency
appears on the right after taking square roots. -/
theorem IsModal.strain_comparison (h : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (h' : IsModal (Icc a b) a ω g d u₀ v₀ w z)
    (hc : Controlled a b μ K k c) (hd : Controlled a b μ K k d)
    (hg : 0 ≤ g) (hω : 0 ≤ ω) (ht : t ∈ Icc a b)
    {D r : ℝ} (hr : 0 ≤ r) (hb : b - a ≤ r ^ 2)
    (hD : ∀ s ∈ Icc a b, |c s - d s| ≤ D) :
    |‖ω • u t‖ ^ 2 - ‖ω • w t‖ ^ 2| ≤
      2 * K ^ 4 * r * D * density ω u₀ v₀ := by
  have hk := zero_le_one.trans hc.one
  have hD0 := (abs_nonneg _).trans (hD t ht)
  have hdiff := (h.truncate ht.2).difference_mass_at_end (h'.truncate ht.2)
    (hc.truncate ht.2) (hd.truncate ht.2) hg ht.1
    (fun s hs => hD s (Icc_subset_Icc_right ht.2 hs))
  let P := ‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2
  have hP : 0 ≤ P := by unfold P; positivity
  let x := ω • u t
  let y := ω • w t
  have hx : ‖x‖ ^ 2 ≤ K ^ 3 * P :=
    (le_add_of_nonneg_right (sq_nonneg ‖v t‖)).trans (h.mass_bound hc hg ht)
  have hy : ‖y‖ ^ 2 ≤ K ^ 3 * P :=
    (le_add_of_nonneg_right (sq_nonneg ‖z t‖)).trans (h'.mass_bound hd hg ht)
  have hsum : (‖x‖ + ‖y‖) ^ 2 ≤ 4 * K ^ 3 * P := by
    linarith only [hx, hy, sq_nonneg (‖x‖ - ‖y‖)]
  have hdif : (‖x‖ - ‖y‖) ^ 2 ≤ r ^ 2 * ω ^ 2 * D ^ 2 * K ^ 5 * P := by
    calc
      _ ≤ ‖x - y‖ ^ 2 := by
        rw [← sq_abs (‖x‖ - ‖y‖)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2
      _ ≤ (t - a) * ω ^ 2 * D ^ 2 * K ^ 5 * P := hdiff
      _ ≤ _ := by
        gcongr
        exact (sub_le_sub ht.2 le_rfl).trans hb
  suffices |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * K ^ 4 * r * D * (ω * P) by
    apply this.trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hP) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, sq_sub_sq, mul_pow]
  calc
    _ ≤ (4 * K ^ 3 * P) * (r ^ 2 * ω ^ 2 * D ^ 2 * K ^ 5 * P) :=
      mul_le_mul hsum hdif (sq_nonneg _) (by positivity)
    _ = _ := by ring

end Damping.Local
