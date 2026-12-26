module

public import Kirchhoff.Cascade.TrialReference
public import Kirchhoff.Gevrey.ShortFixed

@[expose] public section

/-!
# Comparison with the nominal orbit at fixed energy

Rounding and the omitted passive sums cost at most the square of the
trial width. The comparison to the nominal reference then costs one
power of the width, uniformly at the selected section.

Adapted from Jianuo Xu, Cascade/TrialReference,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.ShortFixed

open Kirchhoff.Cascade
open Trial ShortArcs Modal Set
open Gluing (Pair)
open Trial.ArcTable (fixedInput fixedArc)
open TrialArc (ideal initialFactor referenceFactor endpointFactor commonFactor transferFactor)

variable {N : ℕ} {w : ℕ → ℕ} {D : Data N w Pair} {x : Table N w Pair}
  {s : Node N w} {ω : Mode N → ℝ} {σ : ℕ → ℝ} {η : ↥(activeModes s) → ℝ}
  {β E H m T ν v d t τ l u r r' F : ℝ}

private theorem velocity_bound {x y R : ℝ} (hm : 0 < m) (hx : m ^ 2 ≤ x)
    (hy : 0 ≤ y) (he : |x - y| ≤ R) :
    |Real.sqrt x - Real.sqrt y| ≤ R / m := by
  have hx' := (sq_nonneg m).trans hx
  have hv : m ≤ Real.sqrt x := (Real.le_sqrt hm.le hx').mpr hx
  refine (le_div_iff₀ hm).mpr ?_
  calc
    _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
      mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_right
        (Real.sqrt_nonneg _))) (abs_nonneg _)
    _ = |x - y| := by
      rw [← abs_of_nonneg (show 0 ≤ Real.sqrt x + Real.sqrt y by positivity),
        ← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hx', Real.sq_sqrt hy]
    _ ≤ R := he

variable (h : Estimates β E H m T ν (d ^ 2) ω σ x s η)
    (hx : x ∈ D.box) (hα : 0 ≤ D.α) (hδ : D.δ (gen s) = d)
    (hd : MarginScale β E m d)
    (href : 0 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => D.ref s i.val))

include h hx hα hδ hd href in
theorem Estimates.reference_start :
    ‖restrict (activeModes s) (fixedInput β E x s) -
      Mark.restore β E 0 0 (activeMark s) (fun i => D.ref s i.val)‖ ≤
      initialFactor β E m * d := by
  have hβ := h.hB.trans h.hb
  have hE : 0 ≤ E := (energy_nonneg hβ _).trans (ideal_energy href).le
  have hm := h.hm
  have hc : Fintype.card ↥(activeModes s) ≤ 3 := by
    rw [Fintype.card_coe]
    exact h.hA
  have hdist (i : ↥(activeModes s)) (hi : i ≠ activeMark s) :
      ‖x s i.val - D.ref s i.val‖ ≤ d :=
    (Data.active_dist hx s (hδ.symm ▸ hd.nonneg) hα i hi).trans_eq hδ
  have hmark := ideal_margin_close (activeMark s) (fun i => D.ref s i.val)
    (fun i => x s i.val) hc hE hβ hd.nonneg hd.unit hd.mass href hdist
  have hvel := velocity_bound hm h.hmargin href hmark
  let C := max 1 ((β + E + 3) * squareFactor E / m)
  have hCd : d ≤ C * d := le_mul_of_one_le_left hd.nonneg (le_max_left ..)
  have hC : 0 ≤ C * d := hd.nonneg.trans hCd
  have hh : ‖Mark.restore β E 0 0 (activeMark s) (fun i => x s i.val) -
      Mark.restore β E 0 0 (activeMark s) (fun i => D.ref s i.val)‖ ≤ C * d := by
    apply state_le hC
    intro i
    by_cases hi : i = activeMark s
    · subst i
      have hm' : (β + E + 3) * (squareFactor E * d) / m ≤ C * d := by
        rw [← mul_assoc, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) hd.nonneg
      simpa [Mark.restore, hC] using hvel.trans hm'
    · simpa only [Mark.restore, hi, ↓reduceIte, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        Prod.norm_def, Real.norm_eq_abs, max_le_iff] using (hdist i hi).trans hCd
  have h₀ := h.start.2.trans (mul_le_mul_of_nonneg_left (sq_le hd.nonneg hd.unit)
    (by positivity : 0 ≤ (β + E + 3) / m))
  rw [initialFactor, add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₀ hh)


include h hx hα hδ hd href in
/-- Comparison at any common observation time. -/
theorem Estimates.reference_active {q : ℝ} (hq : q ∈ Icc 0 T) :
    let f := fixedArc β E ω σ x s q
    let g := ideal β E D.ref s η q
    let A := referenceFactor β E H m T
    ‖restrict (activeModes s) f - g‖ ≤ A * d ∧
    |Modal.coeff β f - Modal.coeff β g| ≤ (6 * (ceiling β E + 2) * A + 1) * d := by
  have he := restored_energy_le h.hB h.hb h.hG h.positive.le
  have he' := (ideal_energy href).le.trans
    (show E ≤ ceiling β E by unfold ceiling; linarith [sq_nonneg β])
  have hd' := sq_le hd.nonneg hd.unit
  simpa only [B, G, sub_zero, fixedArc, fixedInput, Gluing.restore, ideal, activeMark_val,
    referenceFactor] using
    active_comparison h.hA h.hB h.hb he he' h.hH h.hρ hd.nonneg
      (fun i => (h.hρη i).trans hd') (fun t ht => (h.freeze_model t ht).trans hd')
      (h.reference_start hx hα hδ hd href) hq

/-- A common closed interval suffices. Its midpoint need not be the
reference crossing or the ideal crossing from the trial input. -/
private theorem time_error_of_value {f f' : ℝ → ℝ} {c e : ℝ} (hc : 0 < c)
    (ht : t ∈ Icc l u) (hτ : τ ∈ Icc l u) (hf : f τ = 0) (he : |f t| ≤ e)
    (hf' : ∀ q ∈ Icc l u, HasDerivAt f (f' q) q)
    (hs : ∀ q ∈ Icc l u, c ≤ f' q) :
    |t - τ| ≤ e / c := by
  rw [le_div_iff₀ hc, mul_comm]
  rcases le_total t τ with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    have hh := slope_lower h ht.1 hτ.2 hf' hs
    linarith only [hh, hf, (abs_le.mp he).1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hh := slope_lower h hτ.1 ht.2 hf' hs
    linarith only [hh, hf, (abs_le.mp he).2]

variable (k : ↥(activeModes s)) (hwin : Icc l u ⊆ Icc 0 T)
    (ht : t ∈ Icc l u) (hτ : τ ∈ Icc l u)
    (hz : (fixedArc β E ω σ x s t).1 k.val = 0)
    (hg : (ideal β E D.ref s η τ).1 k = 0)
    (hv : 0 < v) (hη : ν ≤ η k)
    (hvel : ∀ q ∈ Icc l u, v ≤ (ideal β E D.ref s η q).2 k)

include h hx hα hδ hd href hwin ht hτ hz hg hv hη hvel in
theorem Estimates.reference_time :
    |t - τ| ≤ referenceFactor β E H m T / (ν * v) * d := by
  let g := ideal β E D.ref s η
  have ht' := h.reference_active hx hα hδ hd href (hwin ht)
  have hh := (coords_le _ k).1.trans ht'.1
  change |(fixedArc β E ω σ x s t).1 k.val - (g t).1 k| ≤ _ at hh
  rw [hz, zero_sub, abs_neg] at hh
  rw [← mul_div_right_comm]
  refine time_error_of_value (f := fun q => (g q).1 k)
    (f' := fun q => η k * (g q).2 k) (mul_pos h.hν hv) ht hτ hg hh ?_ ?_
  · intro q _
    exact (hasDerivAt_field_iff.mp (hasDerivAt_flow β η
      (Mark.restore β E 0 0 (activeMark s) (fun i => D.ref s i.val)) q)).1 k
  · intro q hq
    exact mul_le_mul hη (hvel q hq) hv.le (h.hν.le.trans hη)


include h hx hα hδ hd href hwin ht hτ hz hg hv hη hvel in
/-- The returned active state is compared at the two different crossing times. -/
theorem Estimates.reference_endpoint :
    ‖restrict (activeModes s) (fixedArc β E ω σ x s t) - ideal β E D.ref s η τ‖ ≤
      endpointFactor β E H m T ν v * d := by
  have he := h.energy_le
  have hβ := h.hB.trans h.hb
  have hE := (energy_nonneg hβ _).trans he
  have hH := h.hH
  have htime := h.reference_time hx hα hδ hd href k hwin ht hτ hz hg hv hη hvel
  have hchange := restricted_time_error hβ (le_refl β)
    he h.hH h.hρ (hwin hτ) (hwin ht)
  have hq := h.reference_active hx hα hδ hd href (hwin hτ)
  rw [endpointFactor, add_mul, mul_assoc (_ * _ * _) (_ / _) d]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hchange.trans (mul_le_mul_of_nonneg_left htime (by positivity))) hq.1)

include h hx hα hδ hd href hwin ht hτ hz hg hv hη hvel in
/-- Compare the passive matrix actually used for the crossing to the
corresponding matrix on the prescribed active reference. -/
theorem Estimates.reference_transfer (hr : |r| ≤ F) (hr' : |r'| ≤ F)
    (hrr : |r - r'| ≤ d ^ 2) :
    ‖passiveTransfer β (rates ω σ s) (fixedInput β E x s) r t -
      passiveTransfer β η (Mark.restore β E 0 0 (activeMark s)
        (fun i => D.ref s i.val)) r' τ‖ ≤ transferFactor β E H m T ν v F * d := by
  let C := commonFactor β E H m T ν v
  have hit : 1 ≤ C := le_max_left ..
  have htime : referenceFactor β E H m T / (ν * v) ≤ C :=
    (le_max_left ..).trans (le_max_right ..)
  have hcoeff : 6 * (ceiling β E + 2) * referenceFactor β E H m T + 1 ≤ C :=
    (le_max_right ..).trans (le_max_right ..)
  have hrr' := (hrr.trans (sq_le hd.nonneg hd.unit)).trans (le_mul_of_one_le_left hd.nonneg hit)
  have hβ := h.hB.trans h.hb
  have hb := hβ
  have he := h.energy_le
  have he' := (ideal_energy href).le.trans
    (show E ≤ ceiling β E by unfold ceiling; linarith [sq_nonneg β])
  rw [transferFactor, mul_assoc]
  refine ReturnResidual.transfer_comparison hr hr' hrr' ?_ ?_ ?_ (hwin ht) (hwin hτ) ?_
  · intro q _
    rw [abs_of_nonneg (hb.trans (coeff_lower ..))]
    have heq := (energy_flow β (rates ω σ s) (fixedInput β E x s) q).le.trans he
    exact (coeff_upper hb heq).trans
      le_rfl
  · intro q _
    rw [abs_of_nonneg (hβ.trans (coeff_lower ..))]
    apply coeff_upper hβ
    rw [energy_flow]
    exact he'
  · intro q hq
    exact (h.reference_active hx hα hδ hd href hq).2.trans
      (mul_le_mul_of_nonneg_right hcoeff hd.nonneg)
  · exact (h.reference_time hx hα hδ hd href k hwin ht hτ hz hg hv hη hvel).trans
      (mul_le_mul_of_nonneg_right htime hd.nonneg)

#print axioms Estimates.reference_active
#print axioms Estimates.reference_time
#print axioms Estimates.reference_endpoint
#print axioms Estimates.reference_transfer

end Kirchhoff.Gevrey.ShortFixed
