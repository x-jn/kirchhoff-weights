module

public import Damping.LocalDominated
public import Damping.LocalMotionUnique

@[expose] public section

/-!
# Bounded spectral slices of the classical linear flow

On each spectral slice with bounded frequency and damping, the pointwise
flow and its two time derivatives are continuous in L². This argument
only uses continuity of the prescribed time coefficient.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

namespace Damping.Local.Motion

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {c : ℝ → ℝ}
  {a b N : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

private theorem contraction {r : ℝ} (hr : 0 ≤ r) (x : E) :
    ‖minusQuarter r • x‖ ≤ ‖x‖ := by
  obtain ⟨hp, hp', _⟩ := minusQuarter_properties hr
  rw [norm_smul, Real.norm_of_nonneg hp.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hp'

private theorem domination {r d : ℝ} {M : ℝ≥0} {x z : ℝ → E} {x₀ z₀ : E}
    (h : IsModal (Icc a b) a r d c x₀ z₀ x z)
    (hr : r ∈ Icc 0 N) (hd : d ∈ Icc 0 N)
    (hc : ∀ t ∈ Icc a b, ‖c t‖ ≤ M) (t : ℝ) (ht : t ∈ Icc a b) :
    let K := Linear.growth N M
    let B := (K * Real.exp (K * (b - a))) ^ 2 * (‖x₀‖ ^ 2 + ‖z₀‖ ^ 2)
    ‖x t‖ ^ 2 ≤ B ∧ ‖z t‖ ^ 2 ≤ B ∧ ‖minusQuarter r • z t‖ ^ 2 ≤ B ∧
      ‖minusQuarter r • acc r d (c t) (x t) (z t)‖ ^ 2 ≤ B := by
  intro K B
  have hk : 1 ≤ K := Linear.growth_one (hr.1.trans hr.2) M
  have hk' := zero_le_one.trans hk
  have hp : K * ‖(x t,z t)‖ ≤ K * Real.exp (K * (b - a)) * ‖(x₀,z₀)‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Linear.growth_bound h hr hd hc t ht) hk'
  have hq (w : E) (hw : ‖w‖ ≤ K * ‖(x t,z t)‖) : ‖w‖ ^ 2 ≤ B := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (hw.trans hp) 2).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Prod.norm_def]
    rcases le_total ‖x₀‖ ‖z₀‖ with hz | hx
    · rw [max_eq_right hz]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hx]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hnm := le_mul_of_one_le_left (norm_nonneg (x t,z t)) hk
  have hacc : ‖acc r d (c t) (x t) (z t)‖ ≤ K * ‖(x t,z t)‖ := by
    have hft := Linear.derivative_bound hr hd (hc t ht) (x t) (z t)
    unfold acc
    rw [smul_smul, show -(r * c t) * r = -(r ^ 2 * c t) by ring]
    exact (norm_snd_le _).trans hft
  exact ⟨hq _ ((norm_fst_le _).trans hnm), hq _ ((norm_snd_le _).trans hnm),
    hq _ ((contraction hr.1 _).trans ((norm_snd_le _).trans hnm)),
    hq _ ((contraction hr.1 _).trans hacc)⟩

/-- The prescribed modal solution realizes the same graph-space
derivative equations on every bounded spectral restriction. -/
theorem of_modal (h₀ : InDomain ν ω u₀ v₀)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hmg : Measurable g)
    (hs : ∀ᵐ y ∂ν, ω y ∈ Icc 0 N ∧ g y ∈ Icc 0 N)
    (hc : ContinuousOn c (Icc a b))
    (hm : ∀ t ∈ Icc a b, AEStronglyMeasurable (u t) ν ∧ AEStronglyMeasurable (v t) ν)
    (h : ∀ y, IsModal (Icc a b) a (ω y) (g y) c (u₀ y) (v₀ y)
      (fun t => u t y) (fun t => v t y)) :
    Motion ν ω g c (Icc a b) u v := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M : ℝ≥0 := ⟨max R 0, le_max_right _ _⟩
  have hM (t : ℝ) (ht : t ∈ Icc a b) : ‖c t‖ ≤ M := (hR t ht).trans (le_max_left _ _)
  let K := Linear.growth N M
  let B := fun y => (K * Real.exp (K * (b - a))) ^ 2 * (‖u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2)
  have hi : Integrable B ν := (h₀.disp.add (Regularity.integrable_vsq h₀ hω)).const_mul _
  let p := fun y => minusQuarter (ω y)
  have hp : Measurable p := (measurable_const.add hmω :
    Measurable (fun y => 1 + ω y)).sqrt.inv
  let z := fun t y => p y • v t y
  let f := fun t y => p y • acc (ω y) (g y) (c t) (u t y) (v t y)
  have hb : ∀ᵐ y ∂ν, ∀ t ∈ Icc a b, ‖u t y‖ ^ 2 ≤ B y ∧ ‖v t y‖ ^ 2 ≤ B y ∧
      ‖z t y‖ ^ 2 ≤ B y ∧ ‖f t y‖ ^ 2 ≤ B y := by
    filter_upwards [hs] with y hy
    exact domination (h y) hy.1 hy.2 hM
  have hcu (y : Y) := HasDerivWithinAt.continuousOn (h y).du
  have hcv (y : Y) := HasDerivWithinAt.continuousOn (h y).dv
  have hcz (y : Y) : ContinuousOn (fun t => z t y) (Icc a b) := continuousOn_const.smul (hcv y)
  have hcf (y : Y) : ContinuousOn (fun t => f t y) (Icc a b) :=
    continuousOn_const.smul (((continuousOn_const.mul hc).neg.smul
      (continuousOn_const.smul (hcu y))).sub (continuousOn_const.smul (hcv y)))
  have hmf (t : ℝ) (ht : t ∈ Icc a b) : AEStronglyMeasurable (f t) ν :=
    hp.aestronglyMeasurable.smul
      (((hmω.mul_const (c t)).neg.aestronglyMeasurable.smul
        (hmω.aestronglyMeasurable.smul (hm t ht).1)).sub
        ((hmg.const_mul 2).aestronglyMeasurable.smul (hm t ht).2))
  obtain ⟨U, hU, _⟩ := Lift.of_dominated (f := u) hi
    (hb.mono fun _ hy t ht => (hy t ht).1) (fun t ht => (hm t ht).1) (Eventually.of_forall hcu)
  obtain ⟨D, hD, hcD⟩ := Lift.of_dominated (f := v) hi
    (hb.mono fun _ hy t ht => (hy t ht).2.1) (fun t ht => (hm t ht).2) (Eventually.of_forall hcv)
  obtain ⟨V, hV, _⟩ := Lift.of_dominated (f := z) hi
    (hb.mono fun _ hy t ht => (hy t ht).2.2.1)
    (fun t ht => hp.aestronglyMeasurable.smul (hm t ht).2) (Eventually.of_forall hcz)
  obtain ⟨A, hA, hcA⟩ := Lift.of_dominated (f := f) hi
    (hb.mono fun _ hy t ht => (hy t ht).2.2.2) hmf (Eventually.of_forall hcf)
  have hdU := Lift.hasDerivWithinAt_L2 ordConnected_Icc hU hD hcD
    (Eventually.of_forall fun y => (h y).du) (Eventually.of_forall hcv)
  have hdV := Lift.hasDerivWithinAt_L2 ordConnected_Icc hV hA hcA
    (Eventually.of_forall fun y t ht => ((h y).dv t ht).const_smul (p y)) (Eventually.of_forall hcf)
  exact ⟨U, D, V, A, fun t ht => ⟨hdU t ht, hdV t ht, hU t ht, hD t ht, hV t ht, hA t ht⟩⟩

end Damping.Local.Motion
