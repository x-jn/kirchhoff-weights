module

public import Damping.SinePhysical
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Energy balance for the physical string

All expressions use the unscaled time, the actual velocity and the
Lebesgue integral of the square of the spatial derivative. The force
contributes exactly four times the damping-weighted velocity energy
to the derivative of the doubled energy.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ : ℝ → ℝ} {T t G : ℝ}

def power (γ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n, γ (freq n) * coeff (velocity w t) n ^ 2

theorem Solves.energy_eq_modal (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) :
    doubledEnergy (wave u) t =
      modalEnergy 1 (fun s n => freq n * positiveModes u s n) (positiveModes v) t := by
  rw [doubledEnergy, hs.velocity_eq ha hb ht, wave_eq_displacement u t,
    strain_displacement (ha.mul_freq.summable ht),
    show wave v t = sineSeries (positiveModes v t) from rfl,
    integral_sineSeries_sq (hb.summable ht), modalEnergy, one_mul]
  rfl

theorem Solves.power_eq_modal (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) :
    power γ (wave u) t = ∑' n, γ (freq n) * positiveModes v t n ^ 2 := by
  exact tsum_congr fun n => by rw [(hs.coefficients ha hb ht n).2]; rfl

theorem Solves.power_summable (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (ht : t ∈ Ico 0 T) :
    Summable (fun n => γ (freq n) * coeff (velocity (wave u) t) n ^ 2) := by
  apply ((rapid_damping hb.square hG hg).summable ht).congr
  intro n
  rw [(hs.coefficients ha hb ht n).2]
  rfl

theorem Solves.power_smooth (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) :
    ContDiffOn ℝ ∞ (power γ (wave u)) (Ico 0 T) := by
  have hj := damped_jets ha hb (hs.eqns ha).1 (hs.eqns ha).2 hG hg
  have jets (k : ℕ) : Jet T k (fun s n => γ (freq n) * positiveModes v s n ^ 2) := by
    simp only [sq]
    exact jet_damping ((hj k).2.mul (hj k).2) hG hg
  exact (contDiffOn_tsum jets).congr fun _ ht => hs.power_eq_modal ha hb ht

private theorem modal_derivative {a b : ℝ → ℕ → ℝ}
    (ha : RapidOn T a) (hb : RapidOn T b)
    (hda : Derives T a b) (hdb : Derives T b (force γ a b))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (modalEnergy 1 (fun s n => freq n * a s n) b)
      (-4 * ∑' n, γ (freq n) * b t n ^ 2) (Ici 0) t := by
  let x := fun s n => freq n * a s n
  let y := fun s n => freq n * b s n
  let z := fun s n => γ (freq n) * b s n ^ 2
  have hx : RapidOn T x := ha.mul_freq
  have hy : RapidOn T y := hb.mul_freq
  have hz : RapidOn T z := rapid_damping hb.square hG hg
  have hd : Derives T x y := fun r hr n => (hda r hr n).const_mul _
  have hforce : RapidOn T (force γ a b) := (jet_force (k := 0) ha hb hG hg).rapid
  have hs := hx.hasDerivWithinAt_modalStrain hy hd t ht
  have hk := hb.hasDerivWithinAt_modalStrain hforce hdb t ht
  have he : (∑' n, 2 * b t n * force γ a b t n) =
      -(1 + modalStrain x t) * (∑' n, 2 * x t n * y t n) - 4 * ∑' n, z t n := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((((hx.const_mul 2).mul hy).summable ht).mul_left (-(1 + modalStrain x t))).tsum_sub
        ((hz.summable ht).mul_left 4)]
    apply tsum_congr
    intro n
    simp only [force, x, y, z]
    ring
  apply ((hk.add (hs.const_mul 1)).add ((hs.pow 2).div_const 2)).congr_deriv
  rw [he]
  change _ = -4 * ∑' n, z t n
  push_cast
  ring

theorem Solves.energy_derivative (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (doubledEnergy (wave u)) (-4 * power γ (wave u) t) (Ici 0) t := by
  rw [hs.power_eq_modal ha hb ht]
  refine (modal_derivative ha hb (hs.eqns ha).1 (hs.eqns ha).2 hG hg ht).congr_of_eventuallyEq_of_mem ?_ ht.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with s hs₀ hsT
  exact hs.energy_eq_modal ha hb (t := s) ⟨hs₀, hsT⟩

/-- Loss during the whole physical time interval, including the initial endpoint. -/
theorem Solves.energy_balance (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (power γ (wave u)) volume 0 t ∧
      doubledEnergy (wave u) t + 4 * (∫ r in (0 : ℝ)..t, power γ (wave u) r) =
        doubledEnergy (wave u) 0 := by
  have sub : Icc (0 : ℝ) t ⊆ Ico 0 T := fun _ hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hp : IntervalIntegrable (power γ (wave u)) volume 0 t :=
    ((hs.power_smooth ha hb hG hg).continuousOn.mono sub).intervalIntegrable_of_Icc ht.1
  have hc : ContinuousOn (doubledEnergy (wave u)) (Icc 0 t) :=
    fun r hr => (hs.energy_derivative ha hb hG hg (sub hr)).continuousWithinAt.mono Icc_subset_Ici_self
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hc
    (f' := fun r => -4 * power γ (wave u) r)
    (fun r hr => (hs.energy_derivative ha hb hG hg (sub (Ioo_subset_Icc_self hr))).mono
      (fun _ h => (hr.1.trans h).le)) (hp.const_mul (-4))
  rw [intervalIntegral.integral_const_mul] at hi
  exact ⟨hp, by linarith only [hi]⟩

end Damping.String
