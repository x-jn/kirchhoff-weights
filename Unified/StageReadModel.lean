module

public import Unified.StagePeriodic
public import Unified.ForecastEligible

@[expose] public section

/-!
# Restricting the two orbit guides to the selected integer

The same support statements as in the original clock remain true
after both periodic arms have been expressed in the source clock.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Finset Damping.Waits
open Forecast (Prediction Guide sizes)

variable {σ : Type} {p M K W s : ℕ} {c : Clock σ p (M+1)}
    {g : Forecast.Start} {a R β α E J H r d η L G : ℝ}
    {V : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {P Q : Forecast.Parameter → Forecast.Orbit Label}
    {Z : Set Forecast.Parameter} {q₀ : Forecast.Parameter}
    {t : Forecast.State Label}

theorem forecast_regular
    (hp : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ H r d η (sizes α c.short))
    (hP : Guide g.b g.P Z H r L) (hQ : Guide g.b g.Q Z H r L)
    (hZ : ∀ x, ‖x - q₀‖ ≤ η → x ∈ Z)
    (hs₁ : ∀ x ∈ Z, (g.P x).active = supportAt M)
    (hs₂ : ∀ x ∈ Z, (g.Q x).active = supportAt (M+1))
    (hw : Allowed c.short c.long W c.out)
    (hs : s ∈ Ico (c.center M) c.N) :
    (c.forecastOrbit g s).Regular H ∧ (c.forecastOrbit g s).active ⊆ activeAt M := by
  have hh : s-c.center M < c.out M+1+incoming c.short c.long (M+1) := by
    have hu : s < middle c.short c.long c.out (M+1) := (mem_Ico.mp hs).2
    rw [middle_succ,edgeSteps] at hu
    unfold center
    omega
  have hn := mem_Icc.mpr (hw M)
  have hx := hZ _ (hp.paths.near _ hn _ hh.le)
  refine ⟨hp.regular hP hQ hZ hn hh,?_⟩
  unfold forecastOrbit Forecast.leg Forecast.mark
  split
  · rw [hs₁ _ hx]
    exact subset_union_left
  · rw [hs₂ _ hx]
    exact subset_union_right

theorem forecast_regular_of_model
    (hm : Forecast.Model a R α β E H L η V c.short c.long ω γ K W M Z P Q t)
    (hP : Forecast.Marked P Z M G J) (hQ : Forecast.Marked Q Z (M+1) G J)
    (hZ : ∀ x, ‖x - (β,E)‖ ≤ η → x ∈ Z)
    (hw : Allowed c.short c.long W c.out)
    (hs : s ∈ Ico (c.center M) c.N) :
    let g := Select.candidateStart a R β ω γ K M P Q t
    (c.forecastOrbit g s).Regular H ∧ (c.forecastOrbit g s).active ⊆ activeAt M := by
  intro g
  exact forecast_regular (g := g) hm.2.2.2.1 hm.2.1 hm.2.2.1 hZ hP.support hQ.support hw hs

end Kirchhoff.Unified.Stage.Restore.Clock
