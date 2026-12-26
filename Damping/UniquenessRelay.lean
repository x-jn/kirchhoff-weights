module

public import Damping.UniquenessEnergy
public import Damping.UniquenessLoss
public import Damping.UniquenessScale
public import Damping.UniquenessStrong

@[expose] public section

/-!
# Escape in a spectral solution with retained energy

Only the actual cumulative dissipative integral and low-frequency
projections are estimated. The energy identity, fixed positive high mass,
nonextension in the graph class, failure of a strong trace and the full
left limit for all positive powers then follow.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Spectral Damping.Clusters Damping.Local

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H}
  {u v : ℝ → Y → ℝ} {u₀ v₀ : Y → ℝ} {U V : ℝ → H}
  {T E β G : ℝ} {τ p : ℕ → ℝ}

private theorem in_interval (hτ : StrictMono τ) (h₀ : τ 0 = 0)
    (hlim : Tendsto τ atTop (𝓝 T)) {t : ℝ} {j : ℕ}
    (ht : t ∈ Ico (τ j) (τ (j + 1))) : t ∈ Ico 0 T :=
  ⟨h₀ ▸ (hτ.monotone (Nat.zero_le j)).trans ht.1,
    ht.2.trans (hτ.gt_of_tendsto hlim (j + 1))⟩

theorem retained_solution (hA : Represents A F ω)
    (hsol : IsSolution ν ω g (fun s => β + s) (Ico 0 T) 0 u₀ v₀ u v)
    (hUV : ∀ t ∈ Ico 0 T, ∀ᵐ y ∂ν, F (U t) y = u t y ∧ F (V t) y = v t y)
    (hpow : ∀ q : ℝ, 0 ≤ q → ∀ t ∈ Ico 0 T,
      InPower F ω q (U t) ∧ InPower F ω q (V t))
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hdiv : Tendsto p atTop atTop)
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hβ : 0 < β) (hE : 0 < E) (hinit : Energy.total ν ω (fun s => β + s) u₀ v₀ = E)
    (hloss : ∀ t ∈ Ico 0 T, 4 * (∫ r in (0 : ℝ)..t,
      ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) ≤ E / 2)
    (hlow : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), ∃ X : H,
      Multiplies F ω (U t) X ∧ ‖projection F ω hA.1 (Iio (p j)) X‖ ^ 2 +
        ‖projection F ω hA.1 (Iio (p j)) (V t)‖ ^ 2 ≤ retained E β / 2) :
    OperatorBlowup F ω T U V ∧ Escapes ν ω T (fun t y => ω y • u t y) v ∧
    ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ∀ p₀ q₀,
      u₀ =ᵐ[ν] p₀ → v₀ =ᵐ[ν] q₀ →
      ¬ ∃ w z, IsSolution ν ω g (fun s => β + s) J 0 p₀ q₀ w z := by
  have hd := half_pos (retained_pos hE β)
  have hm (j : ℕ) (t : ℝ) (ht : t ∈ Ico (τ j) (τ (j + 1))) :
      retained E β / 2 ≤ ∫ y in {y | p j ≤ ω y},
        mass (fun z => ω z • F (U t) z) (F (V t)) y ∂ν := by
    have ht' := in_interval hτ h₀ hlim ht
    obtain ⟨X,hX,hlo⟩ := hlow j t ht
    have hbal := affine_energy hsol hA.1 hA.2.1 hg hg₀ hG hgG hinit ht' (hUV t ht') hX
    exact high_mass_of_loss hA.1 hX (hloss t ht') hbal hlo
  have he : Escapes ν ω T (fun t y => ω y • u t y) v := by
    refine escapes_of_active (A := fun j _ => {y | p j ≤ ω y}) hτ h₀ hlim hd hdiv
      (hsol.integrable_mass hA.1 hA.2.1)
      (fun _ _ _ => Eventually.of_forall fun _ hy => hy) ?_
    intro j t ht
    refine (hm j t ht).trans_eq (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (hUV t (in_interval hτ h₀ hlim ht))] with y hy
    simp only [mass, hy.1, hy.2]
  refine ⟨terminal_operator (B := fun j _ => {y | p j ≤ ω y})
    hA hτ h₀ hlim hd hdiv hpow (fun _ _ _ => Eventually.of_forall fun _ hy => hy) hm,
    he, ?_⟩
  rintro J hJ hT p₀ q₀ hp hq ⟨w,z,hw⟩
  have hl : LipschitzWith 1 (fun s => β + s) :=
    LipschitzWith.of_dist_le_mul (by intro x y; simp)
  exact hsol.no_extension_of_escape hA.1 hA.2.1 hg₀ hl.locallyLipschitz.locallyLipschitzOn
    hβ (fun _ hs => le_add_of_nonneg_right hs) he hp hq hJ hT hw

end Damping.SpectralTail
