module

public import Damping.FrictionTime
public import Damping.SineEquation

@[expose] public section

/-!
# The physical-time Dirichlet equation

A change of time in the spectral solution recovers the positive mass in
front of the acceleration. The derivatives of the real wave below are
taken from the right at time zero, and the Kirchhoff coefficient is the
integral of its squared spatial derivative.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.Friction

open Damping.String

variable {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {ε T t : ℝ}

private theorem time_mem (ht : t ∈ Ico 0 T) : Ico 0 T ∈ 𝓝[Ici 0] t := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with r hr hr' using ⟨hr,hr'⟩

/-- Component identities in positive sine frequencies. -/
theorem Physical.derives (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v) (hu : RapidOn T (positiveModes u)) :
    Derives T (positiveModes u) (positiveModes v) ∧
    Derives T (positiveModes v) (fun r n =>
      ε⁻¹ * force (fun _ => 1/2) (positiveModes u) (positiveModes v) r n) := by
  constructor
  · intro r hr n
    exact ((physical_modes he h (n+1)).2.2 r hr).1.mono_of_mem_nhdsWithin (time_mem hr)
  · intro r hr n
    obtain ⟨z,hz,hz'⟩ := ((physical_modes he h (n+1)).2.2 r hr).2
    have hs := stiffness_eq hu hr
    unfold stiffness at hs
    rw [hs, freq_cast] at hz'
    refine (hz.mono_of_mem_nhdsWithin (time_mem hr)).congr_deriv ?_
    simp only [force, positiveModes] at hz' ⊢
    apply mul_left_cancel₀ he.ne'
    rw [mul_inv_cancel_left₀ he.ne']
    linarith only [hz']

theorem Physical.wave_derivatives (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => wave u s x) (wave v t x) (Ici 0) t ∧
    HasDerivWithinAt (fun s => wave v s x)
      (ε⁻¹ * (-(1 + strain (wave u t)) * laplacian (wave u t) x - wave v t x)) (Ici 0) t := by
  obtain ⟨hdu, hdv⟩ := h.derives he hu
  have hγ : ∀ n, |(1/2:ℝ)| ≤ 1 * Kirchhoff.freq n := by
    intro n
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2), one_mul, Kirchhoff.freq]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  let a := force (fun _ => 1/2) (positiveModes u) (positiveModes v)
  have ha : RapidOn T a :=
    (jet_force (k := 0) (γ := fun _ => 1/2) hu hv zero_le_one hγ).rapid
  refine ⟨derivative_sineSeries hu hv hdu ht x, ?_⟩
  have heq : sineSeries (fun n => ε⁻¹ * a t n) x =
      ε⁻¹ * (-(1 + strain (wave u t)) * laplacian (wave u t) x - wave v t x) := by
    rw [strain_wave hu ht, stiffness_eq hu ht, wave_eq_displacement u,
      laplacian_displacement (hu.mul_freq.summable ht) (hu.mul_freq.mul_freq.summable ht)]
    unfold wave sineSeries
    rw [← tsum_mul_left,
      ← ((summable_sineSeries (hu.mul_freq.mul_freq.summable ht) x).mul_left _).tsum_sub
        (summable_sineSeries (hv.summable ht) x), ← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold a force
    ring
  rw [← heq]
  exact derivative_sineSeries hv (ha.const_mul ε⁻¹) hdv ht x

theorem Physical.wave_velocity (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) : velocity (wave u) t = wave v t := by
  funext x
  exact (h.wave_derivatives he hu hv ht x).1.derivWithin (uniqueDiffOn_Ici 0 t ht.1)

theorem Physical.wave_acceleration (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => velocity (wave u) s x)
      (ε⁻¹ * (-(1 + strain (wave u t)) * laplacian (wave u t) x - wave v t x)) (Ici 0) t := by
  refine (h.wave_derivatives he hu hv ht x).2.congr_of_eventuallyEq_of_mem ?_ ht.1
  filter_upwards [time_mem ht] with s hs using congrFun (h.wave_velocity he hu hv hs) x

/-- The PDE for the actual field. The velocity and acceleration are
computed from the displacement and the strain uses the Lebesgue integral. -/
theorem Physical.wave_equation (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (x : ℝ) :
    ε * acceleration (wave u) t x + velocity (wave u) t x +
      (1 + strain (wave u t)) * laplacian (wave u t) x = 0 := by
  have ha := (h.wave_acceleration he hu hv ht x).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  change acceleration (wave u) t x = _ at ha
  rw [ha, h.wave_velocity he hu hv ht, mul_inv_cancel_left₀ he.ne']
  ring

end Damping.Friction
