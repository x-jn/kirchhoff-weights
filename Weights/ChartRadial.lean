module

public import Weights.ChartRadialCoordinates
public import Weights.ChartRadialAction

/-!
# Existence of smooth normal coordinates

Use the Hamiltonian of the cometric close to zero momentum and restrict
the local inverse to a domain on which all the required flow identities
hold simultaneously.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights.Domains.Chart.Characteristics

variable {d : ℕ}

namespace Spray

variable {G : Space d → Space d →L[ℝ] Space d} {a : Space d} (S : Spray G a)

theorem valid : ∀ᶠ z in 𝓝 (a,(0 : Space d)), S.Valid z := by
  have hf : Tendsto (Prod.fst : Phase d → Space d) (𝓝 (a,0)) (𝓝 a) :=
    continuous_fst.continuousAt
  have h0 := hf.eventually S.dX_zero
  filter_upwards [S.near, h0, S.radial_derivatives, S.energy, S.first_variation]
    with z hz hd hr he hv
  exact ⟨hz, hd, hr.2, mul_left_cancel₀ (show (1/2 : ℝ) ≠ 0 by norm_num)
    (he 1 (by constructor <;> norm_num)), hv⟩

end Spray

end Kirchhoff.Weights.Domains.Chart.Characteristics

namespace Kirchhoff.Weights.Domains.Chart

open Characteristics

variable {d : ℕ} {V : Set (Space d)} {a : Space d}

/-- A smooth positive definite cometric defines normal coordinates on a
neighbourhood of each point of the diagonal. -/
theorem exists_radial (G : Space d → Space d →L[ℝ] Space d) (ho : IsOpen V) (ha : a ∈ V)
    (hg : ContDiffOn ℝ ∞ G V)
    (hs : ∀ x ∈ V, ∀ u v, ⟪G x u, v⟫ = ⟪u, G x v⟫)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u, u⟫) : Nonempty (Radial G V a) := by
  obtain ⟨S⟩ := exists_spray ho ha hg hs
  obtain ⟨B,hb⟩ := exists_inversePatch S.smooth_X (S.X_zero S.near.self_of_nhds)
    ho ha (S.endpoint_injective (hp a ha)) S.valid
  exact S.radial_of_patch B hb

end Kirchhoff.Weights.Domains.Chart
