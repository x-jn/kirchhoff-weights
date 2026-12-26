module

public import Unified.BootstrapRecover

@[expose] public section

/-!
# The half-radius estimate on a completed shot

Use the physical estimates again with the threshold reserved for
the old orbit. No closeness hypothesis on the trial parameters
is needed to obtain this bound.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.CutReference Restore Metric
open Damping.Sparse (FrequencyBox)

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E R μ l T A ν D C L Λ κₜ H₀ B₀ κ F₀ H : ℝ} {ω : Label → ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y₀ : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y₀ T₀} {P : CutAssembly.System a f g β E y₀ T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {q : Passive.Constants} {U : ℕ → ℝ} {γ : ℝ → ℝ}

theorem TrialData.prior_parameters
    (hd : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (y : c.Shot a R β (μ/4) μ E l T ω (dragOf β ω γ))
    (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hp : Allowed c.short c.long W c.out) :
    ∀ k i, c.parameters β y.ε y.z k i ∈ closedBall (β,E) (ν/2) :=
  ((y.dynamics hfreq).estimates hd.scales.prior hp).2.1

end Kirchhoff.Unified.Stage
