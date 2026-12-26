module

public import Unified.PacketForecastEdge

@[expose] public section

/-!
# One physical scale and the measured law

The packet at every label uses the same inverse edge frequency.
Only the cut determines the set of retained labels. The spectral
centres do not depend on the extra return count.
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


structure Frame (b : Scale σ r) (a R β : ℝ) (K M : ℕ)
    (ω : Label → ℝ) (γ : ℝ → ℝ) : Prop where
  beta : b.β = β
  old : b.old = oldLabels K M
  clock : b.ρ = (λ₀ R a (M/4))⁻¹
  point : ∀ i, σ i = spectralParam β γ (ω i)

theorem edge_frame (a R β : ℝ) (K M : ℕ)
    (ν : ∀ i, Measure (Band (σ i) (r i))) [hν : ∀ i, IsProbabilityMeasure (ν i)]
    (hp : ∀ i, σ i = spectralParam β γ (ω i)) :
    Frame (@edge σ r a R β K M ν hν) a R β K M ω γ :=
  ⟨rfl,rfl,rfl,hp⟩

namespace Frame
variable {b : Scale σ r} (hb : Frame b a R β K M ω γ)

def fibre (q : Band (σ i) (r i)) : Band (spectralParam β γ (ω i)) (r i) :=
  ⟨q.val,by rw [← hb.point]; exact q.property⟩

include hb

theorem central_d (i : Label) :
    b.d i = √β * γ (ω i) / λ₀ R a (M/4) := by
  rw [Scale.d,hb.point,drag,hb.clock]
  change 2 * √β * γ (ω i) * (λ₀ R a (M/4))⁻¹ / 2 = _
  rw [div_eq_mul_inv (√β * _)]
  ring

theorem dissipative (h : Schedule a R U S H)
    (hd : ∀ i ∈ oldLabels K M, ∀ᵐ q ∂b.ν i, 0 ≤ q.val.2) :
    Dissipative b := by
  intro i hi
  rw [hb.old] at hi
  refine (hd i hi).mono fun q hq => div_nonneg (mul_nonneg hq ?_) zero_le_two
  rw [hb.clock]
  exact (inv_pos.mpr (freq_pos h.rpos h.apos _)).le

end Frame
end Kirchhoff.Unified.Forecast.Packet
