module

public import Damping.SpectralSelection

@[expose] public section

/-!
# The active frequency floor for the selected windows

A window may have continuous spectrum. Its entire support escapes,
uniformly in all later choices of radii and reference points.
-/

noncomputable section
namespace Damping.Clusters.Narrow
open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Coupled Filter MeasureTheory

variable {p K : ℕ} [NeZero p] {a f g lo hi R C₀ : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p} {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r : Label → ℝ}

def floorAt (R a f lo C₀ : ℝ) (j : ℕ) := R * (f * lo * a ^ (j/4)) - C₀ - 1

theorem floorAt_tendsto (hR : 0 < R) (ha : 1 < a) (hf : 0 < f) (hlo : 0 < lo) (C₀ : ℝ) :
    Tendsto (floorAt R a f lo C₀) atTop atTop := by
  have ht : Tendsto (fun j : ℕ => j/4) atTop atTop := tendsto_atTop.mpr fun n =>
    (eventually_ge_atTop (4*n)).mono fun _ h => by omega
  have hp := (((tendsto_pow_atTop_atTop_of_one_lt ha).comp ht).const_mul_atTop
    (mul_pos hf hlo)).const_mul_atTop hR
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hp.eventually (eventually_ge_atTop (b + C₀ + 1))] with j hj
  change b + C₀ + 1 ≤ R * (f * lo * a ^ (j/4)) at hj
  unfold floorAt
  linarith only [hj]

theorem active_floor (N : Narrow Label U ω γ c r) (H : Chosen F a f g lo hi K z)
    (hR : 0 < R) (hc : ∀ i, |c i - R * Ω a f g (factors z) i| ≤ C₀) :
    ∀ j, ∀ i ∈ activeAt j, floorAt R a f lo C₀ j ≤ N.windows.lo i := by
  intro j i hi'
  have hij : j/4 ≤ i.1 := by
    rcases mem_active_generation hi' with h | h <;> omega
  have hb := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.grows.le hij)
    (mul_pos H.lower H.low).le).trans (H.bounds i).1
  unfold floorAt
  linarith only [mul_le_mul_of_nonneg_left hb hR.le,(abs_le.mp (hc i)).1,N.window_lo i]

end Damping.Clusters.Narrow
