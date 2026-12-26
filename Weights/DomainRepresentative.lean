module

public import Weights.KernelRecovery

/-!
# Canonical interior representatives

Taking the radial limit of a normalized average identifies every continuous
local representative on its open patch. The construction does not require
choosing a common exceptional set for all times or all patches.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open MeasureTheory Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)}

def representative (u : H Ω) (x : Space d) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun r => average base r x u / mass d base)

theorem representative_ae (ho : IsOpen Ω) (u : H Ω) :
    representative u =ᵐ[μ Ω] u := by
  filter_upwards [normalized_average_ae_tendsto ho u] with x hx
  exact hx.limUnder_eq

theorem base_mass_pos (d : ℕ) : 0 < mass d base :=
  mass_pos d base base_nonneg (by rw [base_zero]; exact zero_lt_one)

theorem representative_eq_of_local (ho : IsOpen Ω) (u : H Ω) {x : Space d}
    (hx : x ∈ Ω) {V : Set (Space d)} (hV : V ∈ 𝓝 x) {f : Space d → ℝ}
    (hc : ContinuousAt f x) (he : ∀ᵐ y ∂μ Ω, y ∈ V → f y = u y) :
    representative u x = f x := by
  classical
  let g : Space d → ℝ := fun y => if y ∈ V then f y else u y
  have hg : g =ᵐ[μ Ω] u := by
    filter_upwards [he] with y hy
    by_cases hv : y ∈ V
    · simp [g, hv, hy hv]
    · simp [g, hv]
  have hfg : f =ᶠ[𝓝 x] g := by
    filter_upwards [hV] with y hy
    exact (ite_eq_left hy).symm
  have ht := (average_tendsto_of_continuousAt base ho u hg hx (hc.congr hfg)).div_const
    (mass d base)
  rw [← hfg.eq_of_nhds, mul_div_cancel_left₀ _ (base_mass_pos d).ne'] at ht
  exact ht.limUnder_eq

end Kirchhoff.Weights.Domains.Radial
