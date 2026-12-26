module

public import Damping.SpectralNarrow
public import Damping.UniquenessLoss
public import Unified.JoinTail

@[expose] public section

/-!
# Fixed-family passive tails on the actual windows

At a fixed scale all polynomial moments are summable simultaneously.
The square of the sum tends to zero for a fixed family of waits.
This is the bound used when passing to the cluster norm.
-/

noncomputable section
namespace Damping.Clusters.Narrow
open MeasureTheory Filter
open Kirchhoff.Cascade Kirchhoff.Unified Kirchhoff.Unified.Join
open Kirchhoff.Terminal.GaussianMajorant (tsum_labels summable_labels)
open Damping.Waits (freq freq_pos)
open Damping.SpectralTail
open scoped Topology

variable {a R α C L E : ℝ} {U S H : ℕ → ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem envelope_tendsto_zero (h : Stage.Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (C : ℝ) :
    Tendsto (fun R => ∑' i : Label, envelope C α (𝒮 R) i) atTop (𝓝 0) := by
  obtain ⟨hs,ht⟩ := h.moments hα 0 one_pos
  have ht' := (ht.const_mul 2).const_mul C
  rw [mul_zero,mul_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hs,h.schedules] with R hsum hR
  rw [← tsum_labels hsum (hR.moment_nonneg α 0 1), ← tsum_mul_left]
  exact tsum_congr fun i => by simp only [envelope,Stage.moment,pow_zero,
    one_mul,Real.rpow_one]

theorem envelope_budget (h : Stage.Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (C β : ℝ) (hE : 0 < E) :
    ∀ᶠ R : ℝ in atTop, 2 * (∑' i : Label, envelope C α (𝒮 R) i) ^ 2 ≤ retained E β / 2 := by
  have ht := ((envelope_tendsto_zero h hα C).pow 2).const_mul 2
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  exact ht.eventually_le_const (half_pos (retained_pos hE β))

variable {Y B : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] {V : B ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
  {ω : Y → ℝ} {γ : ℝ → ℝ} {c r : Label → ℝ}

theorem envelope_moments (N : Narrow Label V ω γ c r) (h : Stage.Schedule a R U S H)
    (hα : 0 < α) (hC : 0 ≤ C) (hcap : ∀ i, N.windows.hi i ≤ L * freq R a i.1)
    (q : ℕ) : Summable (fun i => N.windows.hi i ^ q * envelope C α S i) := by
  have hs := summable_labels (fixed_moment h hα q)
    (fun j => mul_nonneg (pow_nonneg (freq_pos h.rpos h.apos j).le q)
      (Stage.cutoff_pos _ _ _).le)
  have hf (i) : 0 ≤ N.windows.hi i :=
    zero_le_one.trans ((N.windows.positive i).trans (N.windows.ordered i))
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (hf i) _) (envelope_nn hC _ _ _)) ?_
    (hs.mul_left (L ^ q * C))
  intro i
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf i) (hcap i) q)
    (envelope_nn hC _ _ _)).trans_eq ?_
  rw [mul_pow,envelope]
  ring

end Damping.Clusters.Narrow
