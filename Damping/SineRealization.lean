module

public import Damping.SineJets

@[expose] public section

/-!
# Reconstruction as a smooth real wave

The common Fourier basis has unit L² norm on (0,π). All series used in
time differentiation have absolutely summable majorants on every closed
preterminal time interval. The endpoint values at 0 and π are
obtained directly by evaluation of the sine series.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ : ℝ → ℝ} {T t : ℝ}

/-- Reconstruction of all positive coefficients. -/
def wave (u : ℝ → ℕ → ℝ) (t x : ℝ) : ℝ :=
  sineSeries (positiveModes u t) x

theorem sine_as_displacement (a : ℕ → ℝ) :
    sineSeries a = displacement (fun n => freq n * a n) := by
  unfold displacement
  simp only [mul_div_cancel_left₀ _ (freq_ne_zero _)]

theorem wave_hasSum (hr : RapidOn T (positiveModes u)) (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasSum (fun n => u t n * basis n x) (wave u t x) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one,
    show basis 0 x = 0 by simp [basis], mul_zero, sub_zero]
  simpa only [basis_succ, positiveModes, wave, sineSeries] using
    (summable_sineSeries (hr.summable ht) x).hasSum

theorem wave_boundary (u : ℝ → ℕ → ℝ) (t : ℝ) :
    wave u t 0 = 0 ∧ wave u t Real.pi = 0 := by
  simp [wave, sineSeries]

/-- Diagonalization of the real Dirichlet Laplacian gives the coefficients
of the actual field, not only a bound on a formal series. -/
theorem coeff_wave (hr : RapidOn T (positiveModes u)) (ht : t ∈ Ico 0 T) (n : ℕ) :
    coeff (wave u t) n = u t (n+1) :=
  coeff_sineSeries (hr.summable ht) n

theorem wave_smooth (hjets : ∀ k, Jet T k (positiveModes u)) :
    ContDiffOn ℝ ∞ (Function.uncurry (wave u)) (Ico 0 T ×ˢ Icc 0 Real.pi) := by
  obtain ⟨X, hx, hrap, hd⟩ := derivative_tower fun k => (hjets k).mul_freq
  have heq : wave u = reconstruct (X 0) := by
    rw [hx]
    funext r
    exact sine_as_displacement _
  rw [heq]
  exact reconstruct_contDiffOn hrap hd

theorem rapid_times_sine {a : ℝ → ℕ → ℝ} (hr : RapidOn T a) (x : ℝ) :
    RapidOn T (fun s n => a s n * sine n x) := by
  apply (hr.bounded_mul (f := fun _ n => sine n x)
    (fun _ _ => ⟨_, fun _ _ n => abs_sine_le n x⟩)).congr
  exact fun _ _ _ => mul_comm _ _

/-- This one-sided derivative holds on the full half-line filter at t=0. -/
theorem derivative_sineSeries {a b : ℝ → ℕ → ℝ}
    (ha : RapidOn T a) (hb : RapidOn T b) (hd : Derives T a b)
    (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => sineSeries (a s) x) (sineSeries (b t) x) (Ici 0) t :=
  (rapid_times_sine ha x).hasDerivWithinAt_tsum (rapid_times_sine hb x)
    (fun s hs n => (hd s hs n).mul_const _) t ht

/-- Smooth realization from uniform rapid decrease of the two basic modes.
The equation supplies every higher time derivative. -/
theorem Solves.smooth_of_rapid (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) :
    SmoothRealization T u v := by
  obtain ⟨hdu, hdv⟩ := hs.eqns hu
  have hj := damped_jets hu hv hdu hdv hG hg
  refine ⟨Function.uncurry (wave u), Function.uncurry (wave v),
    wave_smooth (fun k => (hj k).1), wave_smooth (fun k => (hj k).2), ?_⟩
  intro t ht
  exact ⟨(wave_boundary u t).1, (wave_boundary u t).2, fun x _ =>
    ⟨(derivative_sineSeries hu hv hdu ht x).mono Ico_subset_Ici_self,
      wave_hasSum hu ht x, wave_hasSum hv ht x⟩⟩

end Damping.String
