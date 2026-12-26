module

public import Weights.PhaseTame
public import Weights.PhaseBudget
public import Unified.Select

@[expose] public section

/-!
# Simultaneous constants for phase selection and the prepared bands

A single margin is used for the forecast, the lower bounds for the
two prepared bands, and the accumulated loss over all stages. Both
the geometric error bound on corrected returns and the one for the
model cell may be specified independently.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.PassiveRoute Unified.Stage Filter

variable {r : HalfStay.Route} {a α B q F p : ℝ} {K : ℕ}
    {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ}

def UniformBands (r : HalfStay.Route) (S H : ℕ → ℝ) (K : ℕ)
    (B q δ A η C c θ μ : ℝ) : Prop :=
  ∀ (e : ℕ → ℕ) (M : ℕ) (T : Label → ℕ → Op),
    RegularPath r S H e K M T B q δ →
    LocalBounds r S H e K M T A ∧
    (RoutePass r S H e T K M η → PreparedBands r S H e K M T C c θ μ)

/-- Shared constants for all stages. The stepwise perturbation factor J
may be chosen after the margin and after the line accuracy. -/
theorem stage_parameters (hr : Prepared r K) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1)
    (hF : 0 ≤ F) (hp : 0 ≤ p) (hv : p < 1)
    (hw : Family a 𝒱 𝒮 ℋ) (hα : 0 < α) :
    ∃ A D η C c b : ℝ, ∃ L : ℕ,
      1 ≤ A ∧ 1 ≤ D ∧ 0 < η ∧ η < 1 ∧ 1 ≤ C ∧ 0 < c ∧ 0 < b ∧
      EndpointBounds r K D ∧ Adjacent r K η ∧ Unified.Select.Policy r K A F p η b L ∧
      ∀ θ μ : ℝ, 0 < θ → 0 < μ → PreparationRate r μ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ J : ℝ, 0 ≤ J →
      ∀ᶠ R : ℝ in atTop,
        Ready a R α (𝒱 R) (𝒮 R) (ℋ R) K ∧
        (∀ m, L ≤ minimum (𝒮 R) (ℋ R) m) ∧
        Budgeted η (budget a R α (𝒱 R) (𝒮 R) (ℋ R) K A D J) ∧
        UniformBands r (𝒮 R) (ℋ R) K B q δ A η C c θ μ := by
  obtain ⟨A,η,ε,τ,C,c,hA,hη,hη',hε,hτ,hC,hc,hadj,hchoose,hprep⟩ :=
    uniform_preparation hr hK hB hq hu
  obtain ⟨D,hD,hend⟩ := endpoint_bounds hr
  obtain ⟨b,L,hb,hpol⟩ := Unified.Select.select_with hr hchoose hε hτ hF hp hv
  refine ⟨A,D,η,C,c,b,L,hA,hD,hη,hη',hC,hc,hb,hend,hadj,hpol,?_⟩
  intro θ μ hθ hμ hrate
  obtain ⟨N,δ,hδ,hobs⟩ := hprep θ μ hθ hμ hrate
  refine ⟨δ,hδ,?_⟩
  intro J hJ
  filter_upwards [hw.ready hα K,every_wait_large hw L,
    stage_budget hw hα K A D hJ hη,every_wait_large hw N] with R hr' hl hd hn
  exact ⟨hr',hl,hd,fun _ _ _ h => hobs _ _ _ _ _ hn h⟩

end Kirchhoff.Weights.Phase
