module

public import Unified.InverseOldLines
public import Unified.RetimingHistoryCore
public import Damping.SparseGeometry

@[expose] public section

/-!
# Carrying the two line conditions from the history

The end data of the shot and the measurements of the trial supply
all line estimates, including a terminal band cut short by extension.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Weights.Phase Bootstrap
open Damping.Sparse (runTrace)
open Weights.Coupled (itinerary)

variable {p M K W d' : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E R α μ l T H d ξ ψ ν D δ₀ D₀ : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y₀ : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y₀ T₀} {P : CutAssembly.System a f g β E y₀ T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U : ℕ → ℝ} {e : ℕ → ℕ} {q : Passive.Constants}
    {r : Run} {j : Loss.Input} {κ : Loss.Compact} {u : Forecast.Start}
    {Z : c.State} {X₁ : Parameters c.m (Forecast.State Label)}
    {Y : c.before.Shot a R β α μ E l T ω (dragOf β ω γ)}

local notation "F₁" => periodTable β E a f g b y₀ B false
local notation "G₁" => periodTable β E a f g b y₀ B true
local notation "δ₁" => dragOf β ω γ
local notation "ref₀" => signedTable c.m b X hf

theorem HistoryData.alignment
    (hy : c.before.HistoryData X b hf (periodTable β E a f g b y₀ B false)
      (periodTable β E a f g b y₀ B true) q (itinerary P b) U e K W H d ξ ψ ν D γ Y)
    (hz : (fun e : Fin M => Z e.castSucc) = Y.z.1)
    (hp : forecast (c := c) β X₁ = c.spliceParam u (c.before.parameters β Y.ε Y.z))
    (hn : Z (Fin.last M) = evaluate ref₀ (forecast (c := c) β X₁) (Fin.last M)) :
    Aligned c.m I F₁ G₁ (evaluate ref₀ (forecast (c := c) β X₁)) Z := by
  refine aligned_of_previous (Y := Y) hy.lines hz ?_ hn
  intro i s
  rw [hp,c.param_before]

theorem HistoryData.retention
    (hy : c.before.HistoryData X b hf (periodTable β E a f g b y₀ B false)
      (periodTable β E a f g b y₀ B true) q (itinerary P b) U e K W H d ξ ψ ν D γ Y)
    (hz : (fun e : Fin M => Z e.castSucc) = Y.z.1)
    (htag : c.tag = tags (signs P))
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (ht : Passive.PreparedTrial q a R α μ U c.short c.long e K W (M+1)
      (runTrace c β ω γ r) (c.reduced a R β ω δ₁ r) (itinerary P b))
    (hw : AngleReady a R α U c.short c.long K W (q.C*q.F) q.B q.c
      (boundaryCost q.B q.c μ α (q.C*q.F)) 1)
    (hm : Loss.Moments a R α j.L c.short)
    (hg : Passive.Gains a j.L q.F q.C j.J (κ.radius a μ) K)
    (hβ : 0 ≤ β) (hL : ht.B ≤ j.L)
    (hs : c.Measurements u κ j a R α μ U K d'
      (runTrace c β ω γ r) (runTrace c.before β ω γ Y.r)) :
    RetainedLines c.m I F₁ G₁ (c.bandsAt a R β ω δ₁ e K r) Z
      (radius a R U c.short c.long c.out) (c.trialWeight a R α U K) := by
  obtain ⟨ht'⟩ := hy.prepared
  obtain ⟨hp,hf'⟩ := c.selected_periods htag hc
  have hl := hy.lines
  rw [← hz] at hl
  exact c.retained_lines ht' ht hw hy.clock hm hg hc.profiles.hyper_left
    hc.profiles.hyper_right hp hf' (hs.all_old_arcs ht hy.clock ht' hβ hL) hl

end Kirchhoff.Unified.Stage.Restore.Clock
