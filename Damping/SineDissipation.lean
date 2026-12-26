module

public import Damping.SineMultiplier
public import Damping.EnergyLifetime
public import Damping.UniquenessKernel

@[expose] public section

/-!
# The full dissipation of a real wave

The estimate on the whole interval controls the displacement term as
well as the loss appearing in the energy balance. We identify each term
with a spatial square integral and use the spectral estimate for the
sum. The constant depends on the initial physical energy and the linear
damping bound alone.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ : ℝ → ℝ} {T t G : ℝ}

theorem Solves.zero_slot (hs : Solves γ (Ico 0 T) u₀ v₀ u v) (ht : t ∈ Ico 0 T) :
    u t 0 = 0 ∧ v t 0 = 0 := by
  have hk := Measure.ae_count_iff.mp (hs.2.2.kernel ordConnected_Ico) 0
  simpa only [hs.1, hs.2.1, smul_zero, add_zero] using hk (by simp) t ht ht.1

theorem Solves.total_eq (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) :
    Energy.total Measure.count (fun n : ℕ => (n : ℝ)) (fun s => 1 + s) (u t) (v t) =
      doubledEnergy (wave u) t := by
  have hv : (∫ n, ‖v t n‖ ^ 2 ∂Measure.count) = ∑' n, positiveModes v t n ^ 2 := by
    have h := Lift.count_sum (f := fun n => ‖v t n‖ ^ 2)
      (by simp [(hs.zero_slot ht).2]) (by
        simpa only [Real.norm_eq_abs, sq_abs, positiveModes] using hb.square.summable ht)
    simpa only [Real.norm_eq_abs, sq_abs, positiveModes] using h.2
  have he : Local.strain Measure.count (fun n : ℕ => (n : ℝ)) (u t) =
      modalStrain (fun s n => freq n * positiveModes u s n) t :=
    add_left_cancel (a := (1 : ℝ)) (stiffness_eq ha ht)
  rw [Energy.total, Energy.potential_affine, he, hv, hs.energy_eq_modal ha hb ht, modalEnergy]
  unfold modalStrain
  ring

/-- The displacement contribution uses the derivative in the spatial variable. -/
def fullPower (γ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  spatialPower γ w t + (1 + Kirchhoff.strain (w t)) *
    Kirchhoff.strain (dampedVelocity (fun z => Real.sqrt (γ z)) (w t))

theorem displacement_loss (ha : RapidOn T (positiveModes u))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (ht : t ∈ Ico 0 T) :
    IntegrableOn (fun x => deriv (dampedVelocity (fun z => Real.sqrt (γ z)) (wave u t)) x ^ 2)
      (Ioo 0 Real.pi) ∧
    Kirchhoff.strain (dampedVelocity (fun z => Real.sqrt (γ z)) (wave u t)) =
      ∑' n, γ (freq n) * (freq n * positiveModes u t n) ^ 2 := by
  let a := fun r n => Real.sqrt (γ (freq n)) * positiveModes u r n
  have har : RapidOn T a := rapid_damping (γ := fun z => Real.sqrt (γ z)) ha
    (add_nonneg zero_le_one hG) (sqrt_damping_bound hg hγ)
  have hcoeff : coeff (wave u t) = positiveModes u t := funext (coeff_wave ha ht)
  have he : dampedVelocity (fun z => Real.sqrt (γ z)) (wave u t) =
      displacement (fun n => freq n * a t n) := by
    unfold dampedVelocity
    rw [hcoeff]
    exact sine_as_displacement _
  rw [he, strain_displacement (har.mul_freq.summable ht)]
  refine ⟨integrableOn_deriv_displacement_sq (har.mul_freq.summable ht), tsum_congr fun n => ?_⟩
  simp only [a, mul_pow, Real.sq_sqrt (hγ n)]
  ring

theorem Solves.fullPower_eq (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (ht : t ∈ Ico 0 T) :
    fullPower γ (wave u) t = Energy.dissipation Measure.count (fun n : ℕ => (n : ℝ))
      (fun n => γ n) (stiffness u t) (u t) (v t) := by
  let f := fun n : ℕ => γ n * Modal.energy (stiffness u t) ((n : ℝ) • u t n) (v t n)
  let S := {n : ℕ | 1 ≤ (n : ℝ)}
  have hz : S.indicator f 0 = 0 := by simp [S]
  have hf (n : ℕ) :
      γ (freq n) * positiveModes v t n ^ 2 + stiffness u t *
        (γ (freq n) * (freq n * positiveModes u t n) ^ 2) = S.indicator f (n+1) := by
    have hn : n+1 ∈ S := by simp [S]
    rw [indicator_of_mem hn]
    simp only [f, Modal.energy, Real.norm_eq_abs, sq_abs, smul_eq_mul, positiveModes, freq_cast]
    ring
  have hv := (rapid_damping hb.square hG hg).summable ht
  have hx := ((rapid_damping ha.mul_freq.square hG hg).summable ht).mul_left (stiffness u t)
  have hi := (Lift.count_sum hz ((hv.add hx).congr hf)).2
  rw [integral_indicator (Set.to_countable S).measurableSet] at hi
  rw [fullPower, (hs.spatialPower_eq ha hb hG hg hγ ht).2, hs.power_eq_modal ha hb ht,
    (displacement_loss ha hG hg hγ ht).2, strain_wave ha ht, ← tsum_mul_left,
    ← hv.tsum_add hx, Energy.dissipation]
  exact (tsum_congr hf).trans hi.symm

theorem Solves.full_dissipation (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (hG : 0 ≤ G) (hg : ∀ n : ℕ, γ n ≤ G * (1 + (n : ℝ))) :
    let A := doubledEnergy (wave u) 0
    IntegrableOn (fullPower γ (wave u)) (Ico 0 T) ∧
      (∫ r in Ico 0 T, fullPower γ (wave u) r) ≤
        (3 + 4 * (2 * G) ^ 2) * (A / 4) + 4 * (2 * G * (A + A)) := by
  have h := Energy.lifetime_dissipation hs.2.2 ordConnected_Ico Nat.cast_nonneg
    (measurable_of_countable _) hγ (measurable_of_countable _) hG hg
    (continuous_const.add continuous_id).continuousOn zero_lt_one
    (fun _ hr => le_add_of_nonneg_right hr)
  have hpos (n : ℕ) : 0 ≤ γ (freq n) := by simpa only [freq_cast] using hγ (n+1)
  have he : EqOn (fullPower γ (wave u))
      (fun r => Energy.dissipation Measure.count (fun n : ℕ => (n : ℝ)) (fun n => γ n)
        (stiffness u r) (u r) (v r)) (Ico 0 T) :=
    fun _ hr => hs.fullPower_eq ha hb (by positivity) (damping_bound hγ hG hg) hpos hr
  have hi := (Energy.total_initial hs.2.2).symm.trans (hs.total_eq ha hb hs.2.2.start)
  simp only [inter_eq_self_of_subset_left Ico_subset_Ici_self, hi, div_one] at h
  refine ⟨h.1.congr_fun he.symm measurableSet_Ico, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ico he]
  exact h.2

end Damping.String
