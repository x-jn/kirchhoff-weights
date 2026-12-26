module

public import Unified.ForecastStage
public import Unified.BootstrapScale
public import Unified.SelectSigned

@[expose] public section

/-!
# Jump at the common middle with a prescribed bootstrap constant

The ball used for selecting a physical pair may be wider than the
allowance used for the active jump. The omitted tail can be estimated
with either constant. The threshold is taken after fixing the waiting
family, uniformly in the stage, the wait and both marks.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Stage Stage.Bootstrap Filter
open Damping.Waits (incoming err)

variable {a R α β E L η ν J D C : ℝ} {U S H : ℕ → ℝ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {K M W : ℕ} {t : State Label}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {P P' : Parameter → Orbit Label}
    {Q : Set Parameter}

/-- Uniform in the radius used by the selector. -/
def Jumps (α β L : ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ (K M : ℕ) (t : State Label),
    (∀ i ∈ incomingPassive M, ‖t.z i‖ ≤ sizes α S i) →
    ‖parameter (oldLabels K M) β (retain (oldLabels K M) t) -
      parameter (incomingPassive M) β t‖ ≤ allowance L 1 * delta α S K M

theorem jumps (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (β : ℝ) (hL : 0 ≤ L) :
    ∀ᶠ R : ℝ in atTop, Jumps α β L (𝒮 R) :=
  family_jump h hα β (allowance_pos hL zero_le_one)

theorem jump_threshold (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (β : ℝ) (hL : 0 ≤ L) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, Jumps α β L (𝒮 R) := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (jumps h hα β hL)
  exact ⟨max 1 r,zero_lt_one.trans_le (le_max_left ..),
    fun R hR => hr R ((le_max_right ..).trans hR)⟩

theorem Model.candidate
    (h : Model a R α β E D C η U S H ω γ K W M Q P P' t) :
    let g := Select.candidateStart a R β ω γ K M P P' t
    Prediction g.b g.P g.Q g.z (incoming S H M) W (incoming S H (M+1)) (β,E)
      D (err U R a (M/4)) (budget β D W a R U H) η (sizes α S) ∧
    ‖view g.b g.z - parameter (incomingPassive M) β g.t‖ ≤ η * delta α S K M :=
  ⟨h.2.2.2.1,h.2.2.2.2.2.1⟩

theorem Model.candidate_jump
    (h : Model a R α β E D C η U S H ω γ K W M Q P P' t)
    (ht : ∀ i ∈ incomingPassive M, ‖t.z i‖ ≤ sizes α S i)
    (hj : Jumps α β L S) :
    let g := Select.candidateStart a R β ω γ K M P P' t
    ‖view g.b g.z - parameter (incomingPassive M) β g.t‖ ≤
      min η (allowance L 1) * delta α S K M := by
  intro g
  rcases le_total η (allowance L 1) with h₁|h₁
  · rw [min_eq_left h₁]
    exact h.candidate.2
  · rw [min_eq_right h₁]
    exact hj K M t ht

end Kirchhoff.Unified.Forecast
