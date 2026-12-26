module

public import Damping.UniquenessGrowth
public import Damping.UniquenessWeights
public import Damping.LocalBounds

@[expose] public section

/-!
# Low-order comparison of two modes with the same initial data

The frequency-dependent estimate is expressed using the graph density of
the initial data. The factor multiplying it is independent of frequency.
-/

noncomputable section

open Set
open scoped NNReal

namespace Damping.Local.Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b ω g μ B t Q : ℝ} {K L : ℝ≥0} {c d F : ℝ → ℝ}
  {u₀ v₀ : E} {u v w z : ℝ → E} {J : Set ℝ}

theorem restrict_modal (hu : IsModal J a ω g c u₀ v₀ u v) (hs : Icc a b ⊆ J) :
    IsModal (Icc a b) a ω g c u₀ v₀ u v :=
  ⟨hu.initialU, hu.initialV, fun s h => (hu.du s (hs h)).mono hs,
    fun s h => (hu.dv s (hs h)).mono hs⟩

/-- Coefficient for a uniform displacement bound on the time interval. -/
def cap (μ c₀ : ℝ) (K : ℝ≥0) (a b : ℝ) :=
  (1 + c₀) * Real.exp (K / μ * (b - a)) / μ

/-- Common exponential factor for the difference energy. -/
def amp (μ : ℝ) (K : ℝ≥0) (a b : ℝ) :=
  Real.exp ((K / μ + 1) * (b - a))

theorem weighted_displacement (hu : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (hω : 0 ≤ ω) (hg : 0 ≤ g) (hμ : 0 < μ)
    (hc : LipschitzOnWith K c (Icc a b)) (hcμ : ∀ s ∈ Icc a b, μ ≤ c s)
    (hB : cap μ (c a) K a b ≤ B) (ht : t ∈ Icc a b) :
    (1 + ω) * ‖ω • u t‖ ^ 2 ≤ B * density ω u₀ v₀ := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hω' : 0 ≤ 1 + ω := by positivity
  have hp : 0 ≤ c a := hμ.le.trans (hcμ a ⟨le_rfl, ht.1.trans ht.2⟩)
  have h₀ : Modal.energy (c a) (ω • u₀) v₀ ≤
      (1 + c a) * (‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
    unfold Modal.energy
    linarith only [sq_nonneg ‖ω • u₀‖, mul_nonneg hp (sq_nonneg ‖v₀‖)]
  have he : Real.exp (K / μ * (t - a)) ≤ Real.exp (K / μ * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a))
      (div_nonneg K.2 hμ.le))
  have hbd := (restrict_modal hu hs).growth ht.1 hμ hg (hc.mono hs)
    (fun s h => hcμ s (hs h))
  have hθ := (Modal.energy_ge (hcμ t ht) (ω • u t) (v t)).trans
    (hbd.trans (mul_le_mul h₀ he (Real.exp_pos _).le (by positivity)))
  have hlow := (le_div_iff₀' hμ).mpr hθ
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hω'
    _ = cap μ (c a) K a b * density ω u₀ v₀ := by unfold cap density; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by unfold density; positivity)

/-- A pointwise estimate for the density of the negative-order difference
energy. The primitive F is common to the whole spectrum. -/
theorem low_bound (hu : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (hw : IsModal (Icc a b) a ω g d u₀ v₀ w z) (hω : 0 ≤ ω) (hg : 0 ≤ g)
    (hμ : 0 < μ) (hc : LipschitzOnWith K c (Icc a b))
    (hcμ : ∀ s ∈ Icc a b, μ ≤ c s) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hcap : ∀ s ∈ Icc a b, (1 + ω) * ‖ω • w s‖ ^ 2 ≤ B * Q)
    (hF₀ : F a = 0) (hcF : ContinuousOn F (Icc a b)) (hmF : MonotoneOn F (Icc a b))
    (hdF : ∀ s ∈ Icc a b, HasDerivAt F ((c s - d s) ^ 2) s) (ht : t ∈ Icc a b) :
    low ω (c t) (ω • u t - ω • w t) (v t - z t) ≤ B * amp μ K a b * F t * Q := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  let x := fun s => ω • u s - ω • w s
  let y := fun s => v s - z s
  let f := fun s => (-(ω * (c s - d s))) • (ω • w s)
  have hr := restrict_modal hu hs
  have hr' := restrict_modal hw hs
  have hx : ContinuousOn x (Icc a t) :=
    (continuousOn_const.smul (HasDerivWithinAt.continuousOn hr.du)).sub
      (continuousOn_const.smul (HasDerivWithinAt.continuousOn hr'.du))
  have hy : ContinuousOn y (Icc a t) :=
    (HasDerivWithinAt.continuousOn hr.dv).sub (HasDerivWithinAt.continuousOn hr'.dv)
  have hA : 0 ≤ (1 + ω) * (B * Q) := by positivity
  have h := Modal.energy_growth_primitive (ω := ω) (f := f)
    (D := fun s => (c s - d s) ^ 2) ht.1 hμ hg hA (hc.mono hs)
    (fun s h => hcμ s (hs h)) hx hy (hr.sub_right hr') (hcF.mono hs) (hmF.mono hs)
    (fun s h => (hdF s (hs (Ico_subset_Icc_self h))).hasDerivWithinAt)
    (fun s h => forcing hω (hcap s (hs (Ico_subset_Icc_self h))) (c s) (d s))
  have hz : Modal.energy (c a) (x a) (y a) = 0 := by
    simp [Modal.energy, x, y, hu.initialU, hw.initialU, hu.initialV, hw.initialV]
  rw [hz, zero_add, hF₀, sub_zero] at h
  have hF : 0 ≤ F t := by
    rw [← hF₀]
    exact hmF ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have he : Real.exp ((K / μ + 1) * (t - a)) ≤ amp μ K a b :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a))
      (by positivity))
  unfold low
  rw [div_le_iff₀ (by positivity : 0 < 1 + ω)]
  exact h.trans ((mul_le_mul_of_nonneg_left he (mul_nonneg hF hA)).trans (by ring_nf; exact le_rfl))

end Damping.Local.Uniqueness
