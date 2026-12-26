module

public import Damping.EnergyBalance
public import Damping.EnergyImproper
public import Damping.EnergyRate
public import Damping.Regularity

@[expose] public section

/-!
# The total energy and the dissipation on the whole lifetime

Everything in this module is deduced directly from spectral solutions. The
measure space need not be countable, atomless, or σ-finite. All estimates
apply on every subinterval of the forward lifespan, including on an
unbounded lifespan.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Damping.Energy

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u v : ℝ → Y → E} {u₀ v₀ : Y → E} {J : Set ℝ} {a s t : ℝ}

private theorem weighted_restrict {W : ℝ → Y → ℝ} {S : Set Y} (hS : MeasurableSet S)
    (h : ContinuousOn (fun r => ∫ y, S.indicator g y * W r y ∂ν) J) :
    ContinuousOn (fun r => ∫ y in S, g y * W r y ∂ν) J := by
  apply h.congr
  intro r _
  change (∫ y in S, g y * W r y ∂ν) = ∫ y, S.indicator g y * W r y ∂ν
  rw [← integral_indicator hS]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ S <;> simp [hy]

variable (h : Local.IsSolution ν ω g m J a u₀ v₀ u v) (hJ : J.OrdConnected)
  (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
  {G : ℝ} (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
  (hm : ContinuousOn m (Ici 0))

include h hJ hω hmω hg hmg hG hgG hm

/-- Equation `eq:energy` on an arbitrary time interval, with the derivative
taken inside the interval at each endpoint. -/
theorem hasDerivWithinAt_total (ht : t ∈ J) :
    HasDerivWithinAt (fun r => total ν ω m (u r) (v r))
      (-4 * ∫ y, g y * ‖v t y‖ ^ 2 ∂ν) J t :=
  hasDerivWithinAt_total_of_rates (u := u) (v := v) (g := g) hm (h.hasDerivWithinAt_strain hJ hω hmω ht)
    (h.hasDerivWithinAt_kinetic hJ hω hmω hg hmg hG hgG hm ht)

omit hJ hm in
theorem continuousOn_velocity_loss :
    ContinuousOn (fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) J :=
  h.continuousOn_weighted_vsq hω hmω hmg hG
    (fun y => by rw [abs_of_nonneg (hg y)]; exact hgG y)

/-- Continuity of both terms of the dissipation. -/
theorem continuousOn_dissipation :
    ContinuousOn (fun r => dissipation ν ω g (m (Local.strain ν ω (u r))) (u r) (v r)) J := by
  let S := {y | 1 ≤ ω y}
  have hS : MeasurableSet S := measurableSet_le measurable_const hmω
  have hw : Measurable (S.indicator g) := hmg.indicator hS
  have hwG : ∀ y, |S.indicator g y| ≤ G * (1 + ω y) := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, abs_of_nonneg (hg y)]
      exact hgG y
    rw [indicator_of_notMem hy, abs_zero]
    exact (hg y).trans (hgG y)
  have hc : ContinuousOn (fun r => m (Local.strain ν ω (u r))) J :=
    hm.comp (fun r hr => (h.hasDerivWithinAt_strain hJ hω hmω hr).continuousWithinAt)
      (fun r _ => mem_Ici.mpr (strain_nonneg ν ω (u r)))
  have hv := weighted_restrict (ν := ν) (g := g) (W := fun r y => ‖v r y‖ ^ 2) hS
    (h.continuousOn_weighted_vsq hω hmω hw hG hwG)
  have hx := weighted_restrict (ν := ν) (g := g) (W := fun r y => ‖ω y • u r y‖ ^ 2) hS
    (h.continuousOn_weighted_xsq hω hmω hw hG hwG)
  exact (hv.add (hc.mul hx)).congr fun r hr =>
    dissipation_eq (h.domain r hr) hmω hg hmg hgG _

/-- Energy balance on any compact subinterval. -/
theorem balance (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    total ν ω m (u t) (v t) +
      4 * (∫ r in s..t, ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) = total ν ω m (u s) (v s) :=
  balance_of_rates (u := u) (v := v) (ω := ω) (ν := ν) (g := g) (m := m) hJ (fun _ hr => hasDerivWithinAt_total h hJ hω hmω hg hmg hG hgG hm hr)
    (continuousOn_velocity_loss h hω hmω hg hmg hG hgG) hs ht hst

/-- The total energy is nonincreasing. -/
theorem antitoneOn_total :
    AntitoneOn (fun r => total ν ω m (u r) (v r)) J := by
  intro s hs t ht hst
  have hbal := balance h hJ hω hmω hg hmg hG hgG hm hs ht hst
  have hp : 0 ≤ ∫ r in s..t, ∫ y, g y * ‖v r y‖ ^ 2 ∂ν :=
    intervalIntegral.integral_nonneg hst fun r _ =>
      integral_nonneg fun y => mul_nonneg (hg y) (sq_nonneg _)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hp)) hbal.le

variable {μ : ℝ} (hμ : 0 < μ) (hμm : ∀ S ≥ 0, μ ≤ m S)
include hμ hμm

/-- The weighted energy has an integrable time bound, independent of
how late in the trajectory the compact subinterval is chosen. -/
theorem integral_dissipation_le (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) {B : ℝ}
    (hB : total ν ω m (u s) (v s) ≤ B) :
    IntervalIntegrable (fun r => dissipation ν ω g (m (Local.strain ν ω (u r)))
      (u r) (v r)) volume s t ∧
    (∫ r in s..t, dissipation ν ω g (m (Local.strain ν ω (u r))) (u r) (v r)) ≤
      (3 + 4 * (2 * G) ^ 2 / μ) * (B / 4) + 4 * (2 * G * (B + B / μ)) :=
  dissipation_bound_of_rates (u := u) (v := v) (g := g) hJ h.domain hω hmω hg hmg hG hgG hm hμ hμm
    (fun _ hr => hasDerivWithinAt_total h hJ hω hmω hg hmg hG hgG hm hr)
    (continuousOn_velocity_loss h hω hmω hg hmg hG hgG)
    (h.continuousOn_crossSlope hJ hω hmω hg hmg hG hgG hm)
    (fun _ hr => h.hasDerivWithinAt_cross hJ hω hmω hg hmg hG hgG hm hr)
    (continuousOn_dissipation h hJ hω hmω hg hmg hG hgG hm) hs ht hst hB

/-- Bounds for the strain, coefficient, ordinary modal energy and full
dissipation, uniform up to any finite or infinite right endpoint. -/
theorem bounds :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ J, a ≤ t →
      Local.strain ν ω (u t) ≤ B ∧
      m (Local.strain ν ω (u t)) ≤ B ∧
      (∫ y, Modal.energy (m (Local.strain ν ω (u t))) (ω y • u t y) (v t y) ∂ν) ≤ B ∧
      ∀ s ∈ Icc a t, IntervalIntegrable
        (fun r => dissipation ν ω g (m (Local.strain ν ω (u r))) (u r) (v r)) volume s t ∧
        (∫ r in s..t, dissipation ν ω g (m (Local.strain ν ω (u r))) (u r) (v r)) ≤ B := by
  let A := total ν ω m (u a) (v a)
  obtain ⟨M, hM, hMm⟩ := stiffness_bound hm (A / μ)
  let C := A + M * (A / μ)
  let L := (3 + 4 * (2 * G) ^ 2 / μ) * (A / 4) + 4 * (2 * G * (A + A / μ))
  let B := max 1 (max (A / μ) (max M (max C L)))
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : max (A / μ) (max M (max C L)) ≤ B := le_max_right _ _
  have hB₁ : A / μ ≤ B := (le_max_left _ _).trans hB'
  have hB₂ : max M (max C L) ≤ B := (le_max_right _ _).trans hB'
  have hB₃ : max C L ≤ B := (le_max_right _ _).trans hB₂
  have hmono := antitoneOn_total h hJ hω hmω hg hmg hG hgG hm
  refine ⟨B, zero_lt_one.trans_le hB, ?_⟩
  intro t ht hat
  have hE : total ν ω m (u t) (v t) ≤ A := hmono h.start ht hat
  obtain ⟨hS,hV⟩ := strain_velocity_le hm hμ hμm hE
  have hS₀ := strain_nonneg ν ω (u t)
  have hc := hMm _ ⟨hS₀, hS⟩
  refine ⟨hS.trans hB₁, hc.trans ((le_max_left _ _).trans hB₂), ?_, ?_⟩
  · rw [integral_energy (h.domain t ht) hω hmω]
    exact (add_le_add hV (mul_le_mul hc hS hS₀ hM)).trans ((le_max_left C L).trans hB₃)
  · intro s hs
    have hsJ : s ∈ J := hJ.out h.start ht hs
    have hEs : total ν ω m (u s) (v s) ≤ A := hmono h.start hsJ hs.1
    obtain ⟨hInt,hL⟩ := integral_dissipation_le h hJ hω hmω hg hmg hG hgG hm hμ hμm
      hsJ ht hs.2 hEs
    exact ⟨hInt, hL.trans ((le_max_right C L).trans hB₃)⟩


/-- The velocity part of the loss is integrable on the whole forward lifespan. -/
theorem integrableOn_velocity_loss :
    IntegrableOn (fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) (J ∩ Ici a) := by
  have hp (r : ℝ) : 0 ≤ ∫ y, g y * ‖v r y‖ ^ 2 ∂ν :=
    integral_nonneg fun y => mul_nonneg (hg y) (sq_nonneg _)
  refine integrableOn_forward (B := total ν ω m (u a) (v a) / 4) hJ h.start hp ?_
  intro t ht hat
  have hP := continuousOn_velocity_loss h hω hmω hg hmg hG hgG
  refine ⟨ContinuousOn.intervalIntegrable_of_Icc hat (hP.mono (hJ.out h.start ht)), ?_⟩
  have hbal := balance h hJ hω hmω hg hmg hG hgG hm h.start ht hat
  linarith only [hbal, total_nonneg hm hμ.le hμm ν ω (u t) (v t)]

/-- Step 2 on the entire lifespan. This conclusion includes every positive
frequency at which damping acts, subject to the cutoff `1 ≤ ω`. -/
theorem integrableOn_dissipation :
    IntegrableOn (fun r => dissipation ν ω g (m (Local.strain ν ω (u r)))
      (u r) (v r)) (J ∩ Ici a) := by
  obtain ⟨B, -, hB⟩ := bounds h hJ hω hmω hg hmg hG hgG hm hμ hμm
  refine integrableOn_forward (B := B) hJ h.start ?_ ?_
  · intro r
    exact dissipation_nonneg hg (hμ.le.trans (hμm _ (strain_nonneg ν ω (u r)))) ν ω _ _
  · intro t ht hat
    exact (hB t ht hat).2.2.2 a (left_mem_Icc.mpr hat)

end Damping.Energy
