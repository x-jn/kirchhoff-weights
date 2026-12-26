module

public import Damping.SineRealization

@[expose] public section

/-!
# The pointwise damped equation on the physical string

Termwise differentiation is justified up to time zero. The Kirchhoff
coefficient is the integral of the square of the spatial derivative.
The damping is evaluated using the sine coefficients of the actual
velocity field.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ : ℝ → ℝ} {T t : ℝ}

theorem wave_eq_displacement (u : ℝ → ℕ → ℝ) (t : ℝ) :
    wave u t = displacement (fun n => freq n * positiveModes u t n) :=
  sine_as_displacement _

/-- This identifies the integral of the physical spatial derivative with
the coefficient defined spectrally in `Local.IsSolution`. -/
theorem strain_wave (hu : RapidOn T (positiveModes u)) (ht : t ∈ Ico 0 T) :
    1 + Kirchhoff.strain (wave u t) = stiffness u t := by
  rw [wave_eq_displacement, strain_displacement (hu.mul_freq.summable ht),
    stiffness_eq hu ht]
  rfl

theorem wave_integrable (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) :
    IntegrableOn (fun x => deriv (wave u t) x ^ 2) (Ioo 0 Real.pi) ∧
    IntegrableOn (fun x => wave v t x ^ 2) (Ioo 0 Real.pi) := by
  rw [wave_eq_displacement u]
  exact ⟨integrableOn_deriv_displacement_sq (hu.mul_freq.summable ht),
    integrableOn_sineSeries_sq (hv.summable ht)⟩

/-- The spectral damping rate acts on the sine coefficients of the field. -/
def dampedVelocity (γ : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  sineSeries (fun n => γ (freq n) * coeff w n) x

/-- The complete acceleration identity, with a convergent series defining
the damping. All spatial derivatives here are actual derivatives on ℝ. -/
theorem Solves.wave_equation_of_rapid (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => wave u s x) (wave v t x) (Ici 0) t ∧
    HasSum (fun n => γ (freq n) * coeff (wave v t) n * sine n x)
      (dampedVelocity γ (wave v t) x) ∧
    HasDerivWithinAt (fun s => wave v s x)
      (-(1 + Kirchhoff.strain (wave u t)) * laplacian (wave u t) x
        - 2 * dampedVelocity γ (wave v t) x) (Ici 0) t := by
  obtain ⟨hdu, hdv⟩ := hs.eqns hu
  have hcoeff : coeff (wave v t) = positiveModes v t :=
    funext (coeff_wave hv ht)
  have hdamp := (rapid_damping hv hG hg).summable ht
  have hacc : RapidOn T (force γ (positiveModes u) (positiveModes v)) :=
    (jet_force (k := 0) hu hv hG hg).rapid
  refine ⟨derivative_sineSeries hu hv hdu ht x, ?_, ?_⟩
  · unfold dampedVelocity
    rw [hcoeff]
    exact (summable_sineSeries hdamp x).hasSum
  · have heq : sineSeries (force γ (positiveModes u) (positiveModes v) t) x =
        -(1 + Kirchhoff.strain (wave u t)) * laplacian (wave u t) x
          - 2 * dampedVelocity γ (wave v t) x := by
      rw [strain_wave hu ht, stiffness_eq hu ht, wave_eq_displacement u,
        laplacian_displacement (hu.mul_freq.summable ht) (hu.mul_freq.mul_freq.summable ht)]
      unfold dampedVelocity
      rw [hcoeff]
      unfold sineSeries
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← ((summable_sineSeries (hu.mul_freq.mul_freq.summable ht) x).mul_left _).tsum_sub
          ((summable_sineSeries hdamp x).mul_left 2)]
      apply tsum_congr
      intro n
      unfold force
      ring
    rw [← heq]
    exact derivative_sineSeries hv hacc hdv ht x

theorem Solves.wave_initial (hs : Solves γ (Ico 0 T) u₀ v₀ u v) :
    wave u 0 = sineSeries (fun n => u₀ (n+1)) ∧
    wave v 0 = sineSeries (fun n => v₀ (n+1)) := by
  constructor
  · exact congrArg sineSeries (funext fun n => (hs.mode (n+1)).initialU)
  · exact congrArg sineSeries (funext fun n => (hs.mode (n+1)).initialV)

end Damping.String
