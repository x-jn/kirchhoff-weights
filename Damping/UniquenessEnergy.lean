module

public import Damping.EnergyRepresented
public import Damping.UniquenessOperator

@[expose] public section

/-!
# The affine energy identity in Hilbert norm

The velocity loss is computed from the spectral solution. Its equality
with the energy drop follows from the graph-class balance, and hence does
not require interchanging the order of two integrals.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Spectral Damping.Local

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {u v : ℝ → Y → ℝ} {u₀ v₀ : Y → ℝ}
  {T E β G : ℝ}

/-- The powers use ω as the frequency of √A. The damping rate g may
already contain the normalization factor √β. -/
theorem affine_energy (hsol : IsSolution ν ω g (fun s => β + s) (Ico 0 T) 0 u₀ v₀ u v)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y)
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hE : Energy.total ν ω (fun s => β + s) u₀ v₀ = E)
    {t : ℝ} (ht : t ∈ Ico 0 T) {U V X : H}
    (hUV : ∀ᵐ y ∂ν, F U y = u t y ∧ F V y = v t y)
    (hX : Multiplies F ω U X) :
    E - 4 * (∫ r in (0 : ℝ)..t, ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) =
      ‖V‖ ^ 2 + β * ‖X‖ ^ 2 + (‖X‖ ^ 2) ^ 2 / 2 := by
  have hbal := Energy.balance hsol ordConnected_Ico hω₀ hω hg₀ hg hG hgG
    (continuous_const.add continuous_id).continuousOn hsol.start ht ht.1
  have hx : strain ν ω (u t) = ‖X‖ ^ 2 := by
    unfold strain
    symm
    apply Energy.norm_sq_represented F.norm_map
    filter_upwards [hUV,hX] with y hy hz
    rw [hz, hy.1]
  have hv : (∫ y, ‖v t y‖ ^ 2 ∂ν) = ‖V‖ ^ 2 :=
    (Energy.norm_sq_represented F.norm_map (hUV.mono fun _ hy => hy.2)).symm
  rw [Energy.total_initial hsol, hE, Energy.total, Energy.potential_affine, hx, hv] at hbal
  linarith only [hbal]

end Damping.SpectralTail
