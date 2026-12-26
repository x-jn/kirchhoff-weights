module

public import Weights.ClusterEnvelope
public import Weights.ClusterRadius

@[expose] public section

/-!
# Choosing the scale before the trial box

The four bounds below hold simultaneously for all lengths of the
finite layout. In particular the radius of the comparison neighborhood
is independent of those lengths.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Filter Cascade Weights.Cluster
open Damping.Waits (cutoff)

variable {M : ℕ} {H T β b ψ m a α : ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

structure Clearance (H T β b ψ m : ℝ) (r ε : support M → ℝ) : Prop where
  energy : energyFactor β H * (∑ j, tolerance (r j)) ≤ b ^ 2 / 4
  input : markFactor β H (b/2) * (∑ j, tolerance (r j)) ≤ ψ
  offset : offsetLimit H T r ε ≤ ψ
  speed : 3 * H * (∑ j, tolerance (r j)) ≤ m

theorem eventual_clearance (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hb : 0 < b) (hψ : 0 < ψ) (hm : 0 < m) (β : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ M : ℕ, Clearance H T β b ψ m
      (fun j : support M => Damping.Waits.freq R a j.val.1)
      (fun j => cutoff α (𝒮 R) j.val.1) := by
  let K := Damping.Arcs.ceiling H
  have hK : 0 ≤ K := hH.trans (Damping.Arcs.ceiling_ge hH)
  have he := eventual_band_sum h.growth (show 0 < b ^ 2 / 4 by positivity)
    (energyFactor_nonneg β H)
  have hi := eventual_band_sum h.growth hψ
    (markFactor_nonneg β H (show 0 < b/2 by positivity))
  have ho := eventual_band_sum h.growth (half_pos hψ) (markError_nonneg hK hT hK)
  have hu := eventual_cut_sum h hα (half_pos hψ)
    (show 0 ≤ 4 * Damping.Arcs.factor K T ^ 2 by positivity)
  have hs := eventual_band_sum h.growth hm (show 0 ≤ 3*H by positivity)
  filter_upwards [he,hi,ho,hu,hs] with R h₁ h₂ h₃ h₄ h₅ M
  exact ⟨h₁ _,h₂ _,(add_le_add (h₃ _) (h₄ _)).trans_eq (add_halves _),h₅ _⟩

variable {r ε : support M → ℝ}

theorem Clearance.velocity (h : Clearance H T β b ψ m r ε) (j : support M) {ρ : ℝ}
    (hH : 0 ≤ H) (hp : ρ ≤ H) :
    ρ * (3 * tolerance (r j)) ≤ m := by
  have hq := (tolerance_pos (r j)).le
  refine (mul_le_mul_of_nonneg_right hp (show 0 ≤ 3 * tolerance (r j) by positivity)).trans ?_
  rw [← mul_assoc,mul_comm H]
  exact (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => (tolerance_pos (r i)).le) (Finset.mem_univ j))
    (by positivity)).trans h.speed

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
