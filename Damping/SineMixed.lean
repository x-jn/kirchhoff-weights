module

public import Damping.SinePhysical
public import Kirchhoff.SpatialGevrey.SineBounds

@[expose] public section

/-!
# Mixed derivatives on the full spatial line

The reconstructed sine series gives its own odd periodic extension.
We identify the mixed Fourier series with the derivatives of the real
field, using actual one-sided time derivatives of the coefficients.
All finite sums converge uniformly on compact initial time intervals
and on the whole spatial line.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ : ℝ → ℝ} {T t G : ℝ}

/-- The exact derivatives of the positive-frequency coefficients. -/
def timeMode (u : ℝ → ℕ → ℝ) (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  iteratedDerivWithin k (fun s => u s (n+1)) (Ici 0) r

theorem timeMode_jets (h : ∀ k, Jet T k (positiveModes u)) (k j : ℕ) :
    Jet T j (timeMode u k) := by
  induction k generalizing j with
  | zero =>
    exact (h j).congr fun _ _ _ => by simp [timeMode, positiveModes]
  | succ k ih =>
    obtain ⟨_, g, hg, hj⟩ := ih (j+1)
    apply hj.congr
    intro r hr n
    rw [timeMode, iteratedDerivWithin_succ]
    exact ((hg r hr n).derivWithin (uniqueDiffOn_Ici _ r hr.1)).symm

theorem timeMode_derives (h : ∀ k, Jet T k (positiveModes u)) (k : ℕ) :
    Derives T (timeMode u k) (timeMode u (k+1)) := by
  obtain ⟨_, g, hg, _⟩ := timeMode_jets h k 1
  intro r hr n
  refine (hg r hr n).congr_deriv ?_
  rw [timeMode, iteratedDerivWithin_succ]
  exact ((hg r hr n).derivWithin (uniqueDiffOn_Ici _ r hr.1)).symm

/-- Differentiate k times in time and j times in space in each term. -/
def mixedTerm (u : ℝ → ℕ → ℝ) (k j n : ℕ) (p : ℝ × ℝ) : ℝ :=
  timeMode u k p.1 n * (Real.sqrt (2 / Real.pi) * freq n ^ j) *
    Real.sin (freq n * p.2 + j * (Real.pi / 2))

def mixedDerivative (w : ℝ → ℝ → ℝ) (k j : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDerivWithin k (fun r => iteratedDeriv j (w r) p.2) (Ici 0) p.1

structure MixedExpansion (T : ℝ) (u : ℝ → ℕ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry (wave u)) (Ico 0 T ×ˢ univ)
  extension : ∀ t ∈ Ico 0 T, SpatialGevrey.Extension (wave u t) (wave u t)
  moments : ∀ k, RapidOn T (timeMode u k)
  sum : ∀ k j (p : ℝ × ℝ), p.1 ∈ Ico 0 T →
    HasSum (fun n => mixedTerm u k j n p) (mixedDerivative (wave u) k j p)
  uniform : ∀ k j τ, τ ∈ Ico 0 T →
    TendstoUniformlyOn (fun (F : Finset ℕ) p => ∑ n ∈ F, mixedTerm u k j n p)
      (mixedDerivative (wave u) k j) atTop (Icc 0 τ ×ˢ univ)

theorem mixed_of_jets (h : ∀ k, Jet T k (positiveModes u)) :
    MixedExpansion T u := by
  let X := fun k s n => freq n * timeMode u k s n
  have hr (k : ℕ) : RapidOn T (timeMode u k) := (timeMode_jets h k 0).rapid
  have hx (k : ℕ) : RapidOn T (X k) := (hr k).mul_freq
  have hd (k : ℕ) : Derives T (X k) (X (k+1)) :=
    fun r hrt n => (timeMode_derives h k r hrt n).const_mul _
  have hw : wave u = reconstruct (X 0) := by
    funext r
    rw [wave_eq_displacement]
    simp only [X, timeMode, iteratedDerivWithin_zero, positiveModes]
    rfl
  have hm : mixedTerm u = Joint.term X := by
    funext k j n p
    simp only [mixedTerm, Joint.term, X, mul_div_cancel_left₀ _ (freq_ne_zero _)]
  refine ⟨?_, ?_, hr, ?_, ?_⟩
  · rw [hw, ← Joint.series_zero]
    exact Joint.series_contDiffOn hx hd 0 0
  · intro r hrt
    exact ⟨EventuallyEq.rfl, (h 0).rapid.smooth_sineSeries hrt,
      SpatialGevrey.sine_odd _, SpatialGevrey.sine_periodic _⟩
  · intro k j p hp
    rw [hm, mixedDerivative, hw, Joint.mixed_derivative hx hd k j hp]
    exact (Joint.summable hx hp k j).hasSum
  · intro k j τ hτ
    rw [hm, hw]
    exact Joint.tendstoUniformlyOn_mixed_derivative hx hd k j hτ

theorem Solves.mixed (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) :
    MixedExpansion T u ∧ MixedExpansion T v := by
  have hj := damped_jets ha hb (hs.eqns ha).1 (hs.eqns ha).2 hG hg
  exact ⟨mixed_of_jets fun k => (hj k).1, mixed_of_jets fun k => (hj k).2⟩

/-- Every even spatial derivative of the wave and its velocity vanishes on the boundary. -/
theorem Solves.compatible (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (ht : t ∈ Ico 0 T) :
    SpatialGevrey.Compatible (wave u t) ∧ SpatialGevrey.Compatible (velocity (wave u) t) := by
  have hm := hs.mixed ha hb hG hg
  rw [hs.velocity_eq ha hb ht]
  exact ⟨(hm.1.extension t ht).compatible, (hm.2.extension t ht).compatible⟩

end Damping.String
