module

public import Damping.SineEnergy
public import Damping.SineLiftGraph

@[expose] public section

/-!
# Spatial form of the loss

The square root of the damping acts on the genuine time derivative.
Its squared spatial norm coincides with the dissipation series, including
at time zero. Smoothness in time and space needs only a growth bound on
the multiplier values at the string frequencies.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ δ : ℝ → ℝ} {T t G D : ℝ}

theorem Solves.multiplier_eq (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (δ : ℝ → ℝ) :
    dampedVelocity δ (velocity (wave u) t) =
      sineSeries (fun n => δ (freq n) * positiveModes v t n) := by
  have he : coeff (velocity (wave u) t) = positiveModes v t :=
    funext fun n => (hs.coefficients ha hb ht n).2
  unfold dampedVelocity
  rw [he]

theorem Solves.multiplier_smooth (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hD : 0 ≤ D) (hd : ∀ n, |δ (freq n)| ≤ D * freq n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => dampedVelocity δ (velocity (wave u) p.1) p.2)
      (Ico 0 T ×ˢ Icc 0 Real.pi) := by
  let y := fun r n => δ (freq n) * positiveModes v r n
  have hj := damped_jets ha hb (hs.eqns ha).1 (hs.eqns ha).2 hG hg
  have hjet (k : ℕ) : Jet T k (positiveModes (slots y)) :=
    jet_damping (hj k).2 hD hd
  exact (wave_smooth hjet).congr fun p hp => congrFun (hs.multiplier_eq ha hb hp.1 δ) p.2

theorem sqrt_damping_bound (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (n : ℕ) :
    |Real.sqrt (γ (freq n))| ≤ (1 + G) * freq n := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _), add_mul, one_mul]
  have hf : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h := (le_abs_self (γ (freq n))).trans (hg n)
  nlinarith only [hf, h, hγ n, Real.sq_sqrt (hγ n),
    sq_nonneg (Real.sqrt (γ (freq n)) - 1)]

/-- Squared spatial L² norm of the half damping acting on the velocity. -/
def spatialPower (γ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, dampedVelocity (fun z => Real.sqrt (γ z)) (velocity w r) x ^ 2

theorem Solves.spatialPower_eq (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (ht : t ∈ Ico 0 T) :
    IntegrableOn (fun x => dampedVelocity (fun z => Real.sqrt (γ z))
      (velocity (wave u) t) x ^ 2) (Ioo 0 Real.pi) ∧
    spatialPower γ (wave u) t = power γ (wave u) t := by
  have hd := (rapid_damping (γ := fun z => Real.sqrt (γ z)) hb
    (add_nonneg zero_le_one hG) (sqrt_damping_bound hg hγ)).summable ht
  unfold spatialPower
  rw [hs.multiplier_eq ha hb ht, hs.power_eq_modal ha hb ht, integral_sineSeries_sq hd]
  refine ⟨integrableOn_sineSeries_sq hd, tsum_congr fun n => ?_⟩
  rw [mul_pow, Real.sq_sqrt (hγ n)]

theorem Solves.spatial_energy_derivative (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (doubledEnergy (wave u)) (-4 * spatialPower γ (wave u) t) (Ici 0) t := by
  rw [(hs.spatialPower_eq ha hb hG hg hγ ht).2]
  exact hs.energy_derivative ha hb hG hg ht

theorem Solves.spatial_energy_balance (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (spatialPower γ (wave u)) volume 0 t ∧
      doubledEnergy (wave u) t + 4 * (∫ r in (0 : ℝ)..t, spatialPower γ (wave u) r) =
        doubledEnergy (wave u) 0 := by
  have hsmooth : ContDiffOn ℝ ∞ (spatialPower γ (wave u)) (Ico 0 T) :=
    (hs.power_smooth ha hb hG hg).congr fun _ hr => (hs.spatialPower_eq ha hb hG hg hγ hr).2
  have sub : Icc (0 : ℝ) t ⊆ Ico 0 T := fun _ hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  have heq : EqOn (spatialPower γ (wave u)) (power γ (wave u)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact fun _ hr => (hs.spatialPower_eq ha hb hG hg hγ (sub hr)).2
  rw [intervalIntegral.integral_congr heq]
  exact ⟨(hsmooth.continuousOn.mono sub).intervalIntegrable_of_Icc ht.1,
    (hs.energy_balance ha hb hG hg ht).2⟩

end Damping.String
