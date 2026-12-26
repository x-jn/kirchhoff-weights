module

public import Damping.UniquenessTail
public import Damping.TerminalClock

@[expose] public section

/-!
# Moving spectral clusters and left-hand limits

The active subset can vary during a flight. It need neither be finite nor
consist of eigenfrequencies. The assumptions on its support and mass are
pointwise in physical time on each full generation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

variable {E Y : Type*} [NormedAddCommGroup E] [MeasurableSpace Y]
  {ν : Measure Y} {ω : Y → ℝ} {x v : ℝ → Y → E} {T d : ℝ}
  {τ p : ℕ → ℝ} {A : ℕ → ℝ → Set Y}

theorem escapes_of_active (hτ : StrictMono τ) (h₀ : τ 0 = 0)
    (hlim : Tendsto τ atTop (𝓝 T)) (hd : 0 < d)
    (hdiv : Tendsto p atTop atTop)
    (hi : ∀ t ∈ Ico 0 T, Integrable (mass (x t) (v t)) ν)
    (hfreq : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), ∀ᵐ y ∂ν, y ∈ A j t → p j ≤ ω y)
    (hmass : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), d ≤ ∫ y in A j t, mass (x t) (v t) y ∂ν) :
    Escapes ν ω T x v := by
  refine ⟨d, hd, fun R _ => ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hdiv.eventually (eventually_ge_atTop R))
  filter_upwards [Terminal.eventually_covered hτ hlim k] with t ht
  obtain ⟨j, hj, hmem⟩ := ht
  have ht' : t ∈ Ico 0 T :=
    ⟨h₀ ▸ (hτ.monotone (Nat.zero_le j)).trans hmem.1,
      hmem.2.trans (hτ.gt_of_tendsto hlim (j + 1))⟩
  refine (hmass j t hmem).trans (setIntegral_mono_set (hi t ht').integrableOn
    (Eventually.of_forall (mass_nonneg _ _)) ?_)
  filter_upwards [hfreq j t hmem] with y hy
  exact fun hyA => (hk j hj).trans (hy hyA)

/-- One set of modal functions and a single positive finite time work for
all orders, including the separate obstruction in the energy norm. -/
theorem terminal_of_active (hτ : StrictMono τ) (h₀ : τ 0 = 0)
    (hlim : Tendsto τ atTop (𝓝 T)) (hd : 0 < d)
    (hdiv : Tendsto p atTop atTop) (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y)
    (hi : ∀ t ∈ Ico 0 T, Integrable (mass (x t) (v t)) ν)
    (hh : ∀ b : ℝ, 0 < b → ∀ t ∈ Ico 0 T, Integrable (higher ω b (x t) (v t)) ν)
    (hfreq : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), ∀ᵐ y ∂ν, y ∈ A j t → p j ≤ ω y)
    (hmass : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), d ≤ ∫ y in A j t, mass (x t) (v t) y ∂ν) :
    0 < T ∧
      (∀ b : ℝ, 0 < b → Tendsto (fun t => ∫ y, higher ω b (x t) (v t) y ∂ν)
        (𝓝[<] T) atTop) ∧
      ∀ X V, ¬ HasTrace ν T x v X V := by
  have hT : 0 < T := h₀ ▸ hτ.gt_of_tendsto hlim 0
  have hE := escapes_of_active hτ h₀ hlim hd hdiv hi hfreq hmass
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have hm := ht.mono (fun t h => hi t h)
  exact ⟨hT, fun b hb => hE.full_limit hω hω₀ hm hb (ht.mono (fun t h => hh b hb t h)),
    hE.no_trace hω hm⟩

end Damping.SpectralTail
