module

public import Damping.SpectralModel
public import Damping.UniquenessActive
public import Damping.UniquenessHilbert

@[expose] public section

/-!
# The terminal statements on a real Hilbert space

The frequency is the square root of the spectral parameter of A.
The vectors appearing in the norms are specified through graphs of
multipliers on the original Hilbert space, throughout the actual lifespan.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Spectral

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H}
  {u v : ℝ → H} {T d : ℝ} {τ p : ℕ → ℝ} {B : ℕ → ℝ → Set Y}

theorem unique_image {w : Y → ℝ} {x z z' : H} (h : Multiplies F w x z)
    (h' : Multiplies F w x z') : z = z' := by
  apply F.injective
  apply Lp.ext
  filter_upwards [h, h'] with y hy hy'
  exact hy.trans hy'.symm

theorem power_curve {q : ℝ} (h : ∀ t ∈ Ico 0 T, InPower F ω q (u t)) :
    ∃ U : ℝ → H, ∀ t ∈ Ico 0 T, Multiplies F (fun y => (ω y) ^ (2 * q)) (u t) (U t) := by
  classical
  unfold InPower InDom at h
  let U : ℝ → H := fun t => if ht : t ∈ Ico 0 T then (h t ht).choose else 0
  refine ⟨U, ?_⟩
  intro t ht
  unfold U
  rw [dite_eq_left ht]
  exact (h t ht).choose_spec

/-- The displacement and velocity are evaluated at one and the same
physical time on each active set. Integrability of the mass follows
from membership of u in the square-root domain. -/
theorem terminal_operator (hA : Represents A F ω)
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hd : 0 < d) (hdiv : Tendsto p atTop atTop)
    (hpow : ∀ q : ℝ, 0 ≤ q → ∀ t ∈ Ico 0 T,
      InPower F ω q (u t) ∧ InPower F ω q (v t))
    (hfreq : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), ∀ᵐ y ∂ν, y ∈ B j t → p j ≤ ω y)
    (hmass : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)),
      d ≤ ∫ y in B j t, mass (fun z => ω z • F (u t) z) (F (v t)) y ∂ν) :
    0 < T ∧ (∃ X : ℝ → H, (∀ t ∈ Ico 0 T, Multiplies F ω (u t) (X t)) ∧
      ∀ P Q, ¬ (Tendsto X (𝓝[<] T) (𝓝 P) ∧ Tendsto v (𝓝[<] T) (𝓝 Q))) ∧
    ∀ b : ℝ, 0 < b → ∃ U V : ℝ → H,
      (∀ t ∈ Ico 0 T, Multiplies F (fun y => (ω y) ^ (2 * (1 / 2 + b))) (u t) (U t) ∧
        Multiplies F (fun y => (ω y) ^ (2 * b)) (v t) (V t)) ∧
      Tendsto (fun t => ‖U t‖ ^ 2 + ‖V t‖ ^ 2) (𝓝[<] T) atTop := by
  have hT : 0 < T := h₀ ▸ hτ.gt_of_tendsto hlim 0
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  let x := fun t y => ω y • F (u t) y
  let z := fun t y => F (v t) y
  obtain ⟨X,hX⟩ := power_curve (fun t ht => (hpow (1/2) (by norm_num) t ht).1)
  have hX' (t : ℝ) (ht : t ∈ Ico 0 T) : Multiplies F ω (u t) (X t) := by
    have h := hX t ht
    norm_num at h
    exact h
  have hx (t : ℝ) (ht : t ∈ Ico 0 T) : ∀ᵐ y ∂ν, F (X t) y = x t y := hX' t ht
  have hz (t : ℝ) : ∀ᵐ y ∂ν, F (v t) y = z t y := Eventually.of_forall fun _ => rfl
  have hm (t : ℝ) (ht : t ∈ Ico 0 T) : Integrable (mass (x t) (z t)) ν :=
    (mass_norm _ _ (hx t ht) (hz t)).1
  have he := escapes_of_active hτ h₀ hlim hd hdiv hm hfreq hmass
  refine ⟨hT, ⟨X, hX', he.no_strong (F := F.toLinearIsometry) (U := X) (V := v) hA.1
    (ht.mono hx) (Eventually.of_forall hz)⟩, ?_⟩
  intro b hb
  obtain ⟨U,hU⟩ := power_curve (fun t ht => (hpow (1/2+b) (by positivity) t ht).1)
  obtain ⟨V,hV⟩ := power_curve (fun t ht => (hpow b hb.le t ht).2)
  refine ⟨U,V,fun t ht => ⟨hU t ht, hV t ht⟩,
    he.divergent_norms (F := F.toLinearIsometry) hA.1 hA.2.1 (ht.mono hm) hb ?_ ?_⟩
  · filter_upwards [ht] with t ht'
    filter_upwards [hU t ht'] with y hy
    change F (U t) y = ω y ^ (2 * b) • (ω y • F (u t) y)
    rw [gradient_power (hA.2.1 y) hb.le, ← show 2 * (1 / 2 + b) = 1 + 2 * b by ring]
    exact hy
  · exact ht.mono fun t ht' => hV t ht'

end Damping.SpectralTail
