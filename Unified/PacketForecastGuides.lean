module

public import Unified.PacketForecastFrame
public import Unified.ForecastMarks

@[expose] public section

/-!
# Both physical marks give packet guides

The central damping used by the active velocities is precisely
the measured spectral damping in the edge time unit. The incoming
mark on the next generation keeps the same unit throughout.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade (Label activeAt)
open Stage MeasureTheory Finset
open Weights.Cluster (Param Band spectralParam)
open Damping.Waits (freq_pos freq_mono freq_add err cutoff old_ratio_small)
open Damping.Transfer (slowThreshold slowThreshold_pos slow_of_threshold)

local notation "λ₀" => Damping.Waits.freq

variable {a R β B L C D α : ℝ} {U S H : ℕ → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {K M : ℕ} {i : Label}
    {r : Label → ℝ} {σ : Label → Param}

variable {J Z : ℝ} {m : ℕ} {P : Parameter → Orbit Label} {Q : Set Parameter}
    {b : Scale σ r}

theorem marked_guide (hb : Frame b a R β K M ω γ)
    (hp : Marked P Q m J Z) (h : EdgeBox a R β B L C U S H ω γ M)
    (ha : a ≤ J) (hD : J^2 ≤ D) (hm : m = M ∨ m = M+1) :
    Guide b (inClock a M m P) Q D (err U R a (M/4)) (J*Z) := by
  have hg := hp.guide h ha hD hm K
  refine ⟨hg.regular,hg.move,?_,?_⟩
  · intro x hx i hi
    have hmem : i ∈ activeAt M := by
      change i ∈ (P x).active at hi
      rw [hp.support x hx] at hi
      exact support_mem hm hi
    rw [hb.central_d,← edge_d h (Restore.active_subset (Nat.lt_succ_self M) hmem) K]
    exact hg.damp _ hx _ hi
  · intro x hx
    rw [hb.old]
    exact hg.apart x hx

end Kirchhoff.Unified.Forecast.Packet
