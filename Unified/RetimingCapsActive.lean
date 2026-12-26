module

public import Unified.TrialClosure
public import Damping.SparseShot

@[expose] public section

/-!
# External centers and band readings on the signed trial
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox runTrace)
open Weights.Coupled (itinerary)

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ₀ D₀ μ H T d ξ m l ψ F₀ B₁ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {e : ℕ → ℕ}
    {X₁ : Parameters c.m (Forecast.State Label)}

local notation "ref₀" => signedTable c.m b X hf
local notation "F₁" => periodTable β E a f g b y B false
local notation "G₁" => periodTable β E a f g b y B true
local notation "δ₁" => dragOf β ω γ

theorem TrialData.active_size
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (hE : L + 1 ≤ q.E) {box : c.Box}
    (hmodel : c.BoxModel a R (μ/4) β B₁ D U K box X₁ ref₀ (closedBall (β,E) (ν/2)))
    (i : c.Slot) : ‖i.active box.Y₀‖ ≤ q.E * i.factor (μ/4) := by
  have hD := h.scales.trial.const.1
  have hL := h.scales.trial.const.2.2.2.1
  have he : ExternalSize ref₀ I (μ/4) (q.E-1) (closedBall (β,E) ν) :=
    (h.at_clock (c := c) htag hp).2.1.weaken hL (by linarith only [hE]) h.scales.base.gap.le
  have hs := h.scales.base.toSchedule
  have hy := hmodel.earlier.model hs hD
  refine he.actual hy ?_ (hmodel.widen h.scales.trial.room.1.le).inside i.time i.external
  intro k t
  exact (mul_le_mul_of_nonneg_right (hs.err_le _) hD).trans h.scales.base.size

theorem Restore.Clock.signed_readings
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (htag : c.tag = tags (signs P)) (r : Run) (i : c.Slot) :
    c.Reading e K (c.reduced a R β ω δ₁ r) (itinerary P b) i
      (i.product (c.bandsAt a R β ω δ₁ e K r)) (i.vector F₁ G₁) := by
  obtain ⟨hl,hr⟩ := c.selected_periods htag hc
  exact c.reading_of_products hc.profiles.hyper_left hc.profiles.hyper_right hl hr i

end Kirchhoff.Unified.Stage
