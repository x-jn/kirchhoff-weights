module

public import Weights.ClusterFlatReference
public import Weights.ClusterTiny
public import Damping.SpectralBudget

@[expose] public section

/-!
# A single active comparison tolerance on a signed box

The scalar input error and the full spectral correction are paid from
one fixed tolerance. Its definition is independent of the support,
the frequency scale and the trial.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Set Filter Cascade
open Damping.Arcs (Radius alignSize entrySize entrySize_bounds activePair speedError
  freezeFactor_ge)

def alignLimit (β E b H T ψ : ℝ) := alignSize β E b H T (3*ψ) (2*ψ)

theorem alignLimit_bounds {β E b H T u m ψ : ℝ}
    (hr : Radius β E b H T u m ψ) (hβ : 0 ≤ β) (hE : 0 ≤ E)
    (hb : 0 < b) (hT : 0 ≤ T) :
    let D := alignLimit β E b H T ψ
    ψ ≤ D ∧ ψ + entrySize β E b * (3*ψ+2*ψ) ≤ D ∧
    activePair (Damping.Arcs.ceiling H) T * D < m*u ∧
    speedError (Damping.Arcs.ceiling H) T * D ≤ m := by
  have hp := hr.pos
  have h := hr.small (3*ψ) ⟨by positivity,le_rfl⟩
  have he := zero_le_one.trans (entrySize_bounds hβ hE hb).1
  have hf := zero_le_one.trans (freezeFactor_ge H hT)
  refine ⟨?_,?_,h.small,h.speed.le⟩
  · unfold alignLimit alignSize
    linarith only [hp,mul_nonneg he (show 0 ≤ 3*ψ+2*ψ by positivity),
      mul_nonneg hf (show 0 ≤ 3*ψ by positivity)]
  unfold alignLimit alignSize
  linarith only [hp,mul_nonneg hf (show 0 ≤ 3*ψ by positivity)]

open scoped Topology
open Damping.Waits (cutoff)
open Kirchhoff.Terminal.GaussianMajorant (summable_labels tsum_labels)

theorem eventual_band_sum {a δ K : ℝ} (ha : 1 < a) (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∀ᶠ R : ℝ in atTop, ∀ I : Finset Label,
      K * (∑ j : I, tolerance (Damping.Waits.freq R a j.val.1)) ≤ δ := by
  have h : Tendsto (fun R => K * tubeSum a R) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tubeSum_tendsto a).const_mul K
  filter_upwards [eventually_ge_atTop 14,h.eventually_le_const hδ] with R hR he I
  exact (mul_le_mul_of_nonneg_left (tube_sum hR ha I) hK).trans he

theorem eventual_cut_sum {a δ K α : ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Unified.Stage.Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∀ᶠ R : ℝ in atTop, ∀ I : Finset Label,
      K * (∑ j : I, (cutoff α (𝒮 R) j.val.1)^2) ≤ δ := by
  obtain ⟨hs,ht⟩ := h.moments hα 0 (show (0:ℝ) < 2 by norm_num)
  have hh := (ht.const_mul 2).const_mul K
  simp only [mul_zero] at hh
  filter_upwards [h.schedules,hs,hh.eventually_le_const hδ] with R hR hsum hsmall I
  have hp := hR.moment_nonneg α 0 2
  rw [← tsum_labels hsum hp] at hsmall
  rw [Finset.sum_coe_sort I (fun j => cutoff α (𝒮 R) j.1 ^ 2)]
  have hi := (summable_labels hsum hp).sum_le_tsum I (fun i _ => hp i.1)
  simpa only [Unified.Stage.moment,pow_zero,one_mul,Real.rpow_two] using
    (mul_le_mul_of_nonneg_left hi hK).trans hsmall

end Kirchhoff.Weights.Cluster
