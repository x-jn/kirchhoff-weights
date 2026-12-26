module

public import Unified.ForecastFuture
public import Unified.ForecastCollected
public import Unified.TrialClosure
public import Unified.RetimingHistoryCore

@[expose] public section

/-!
# Retained modes of a signed shot

For the recorded solution all retained modes obey the seven-halves
bound at every node from removal to the end of the history. The
reference and both prepared bands come from that same solution.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Weights.Coupled (itinerary)
open Damping.Waits (cutoff)

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ₀ D₀ μ H T d ξ ψ l F₀ C₀ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {e : ℕ → ℕ}

theorem TrialData.old_size
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (hE : L ≤ q.E - 1)
    (hb : Forecast.EdgeBox a R β A F₀ C₀ U c.short c.long ω γ M)
    (htag : c.tag = tags (signs P))
    {z : c.Shot a R β (μ/4) μ E l T ω (dragOf β ω γ)}
    (hy : c.HistoryData X b hf
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true)
      q (itinerary P b) U e K W H d ξ ψ ν D γ z)
    {i : Label} (hi : i ∈ Forecast.oldLabels K (M+1)) {j : ℕ}
    (hs : c.center (removeEdge i+1) ≤ j) (hj : j ≤ c.N) :
    Weights.Old.length (c.state β z.ε z.z j i) ≤
      2*q.E * √(cutoff (μ/4) c.short i.1) * cutoff (μ/4) c.short i.1 ^ 3 := by
  obtain ⟨u⟩ := hy.prepared
  obtain ⟨hp,hf'⟩ := c.selected_periods htag hc
  have he := (h.at_clock (c := c) htag hy.allowed).2.1
  have he' := he.weaken h.scales.trial.const.2.2.2.1 hE h.scales.base.gap.le
  have hq : ∀ k t, c.parameters β z.ε z.z k t ∈ closedBall (β,E) ν := by
    intro k t
    have hd := mem_closedBall.mp (hy.parameters k t)
    have hν : 0 ≤ ν/2 := dist_nonneg.trans hd
    exact mem_closedBall.mpr (hd.trans (by linarith only [hν]))
  exact Forecast.old_size u hy.clock z.equations hy.lines hc.profiles.hyper_left
    hc.profiles.hyper_right z.ε hb
    (fun b hb _ => Forecast.removal_bound h.scales.base h.scales.trial.const.1 hy.pureBound
      hq he' b hb)
    (c.reading_of_products hc.profiles.hyper_left hc.profiles.hyper_right hp hf') hi hs hj

end Kirchhoff.Unified.Stage
