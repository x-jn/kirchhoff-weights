module

public import Unified.WaitSteps
public import Unified.RetimingHistorySelected
public import Unified.Retiming

@[expose] public section

/-!
# Reading and returning the signed history on the selected clock

The old shot is transported to the preceding clock of the selected
trial. The complete transfer array and the terminal physical state
are unchanged. Losses agree through the final old node. No assertion
on losses beyond that node is needed.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Directions
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}
    {R : ℝ} {ω : Label → ℝ} {M n : ℕ}

variable {γₐ : ℝ → ℝ} {Uₐ Sₐ Hₐ : ℕ → ℝ} {ϑₐ : ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "δ₁" => dragOf β₁ ω γₐ
local notation "S₁" => Sₐ
local notation "H₁" => Hₐ
local notation "U₁" => Uₐ
local notation "F₁" => periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B false
local notation "G₁" => periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B true

abbrev Plan.RowHist (_u : Plan b μ K z) (R : ℝ) (ω : Label → ℝ)
    (γₐ : ℝ → ℝ) (Sₐ Hₐ : ℕ → ℝ) :=
  History Bool p s.a R β₁ (μ/4) μ E₁ s.d c.T γₐ Sₐ Hₐ ω

abbrev Plan.RowData (u : Plan b μ K z) (R : ℝ) (ω : Label → ℝ)
    (γₐ : ℝ → ℝ) (Uₐ : ℕ → ℝ)
    (cl : Clock Bool p M) (e : ℕ → ℕ)
    (y : cl.Shot s.a R β₁ (μ/4) μ E₁ s.d c.T ω (dragOf β₁ ω γₐ)) :=
  cl.HistoryData s.X (factors z) s.frame F₁ G₁ u.q (itinerary s.P (factors z)) Uₐ
    e K (width K) c.H c.d c.v u.ψ u.ν u.D γₐ y

theorem Plan.row_initial (u : Plan b μ K z) (x : u.RowHist R ω γₐ Sₐ Hₐ 0) :
    x.terminal = Forecast.empty E₁ ∧ x.transfer = (fun _ _ => 1) ∧ x.losses = 0 ∧
      x.extras = 0 ∧ x.terminal.energy = E₁ ∧ ∀ i, x.terminal.z i = 0 := by
  cases x
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

variable {r : HalfStay.Route} {X : Label → ℕ → Op}
    {Z : ℕ → Label → ℕ → Op} {η v : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem Plan.row_project (u : Plan b μ K z) (x : u.RowHist R ω γₐ Sₐ Hₐ M)
    (hx : History.afterShot (u.RowGood R ω γₐ Uₐ Sₐ Hₐ) M x)
    (hs : Select.Selected r S₁ H₁ x.extras K M X Z η v n) (hM : 0 < M) :
    let e := Weights.Phase.schedule S₁ H₁ x.extras M n
    let cl := signedClock s.P p (M+1) S₁ H₁ (Weights.Phase.outgoing S₁ H₁ e)
    ∃ y : cl.before.Shot s.a R β₁ (μ/4) μ E₁ s.d c.T ω δ₁,
      u.RowData R ω γₐ Uₐ cl.before e y ∧
      x.terminal = Forecast.terminal cl.before β₁ y.ε y.z ∧
      x.transfer = cl.before.reduced s.a R β₁ ω δ₁ y.r ∧
      ∀ i ≤ cl.before.N, x.losses i = cl.before.cost s.a R δ₁ y.r i := by
  cases x with
  | empty => exact (lt_irrefl _ hM).elim
  | @solved m e tag y =>
    change u.RowGood R ω γₐ Uₐ Sₐ Hₐ m e tag y at hx
    obtain ⟨rfl,hy⟩ := hx
    change Select.Selected r S₁ H₁ e K (m+1) X Z η v n at hs
    let hr := (selected_clocks s.P p hs).1
    refine ⟨hr.shot y,hy.retime hr (fun j hj => (hs.before j hj).symm) hs.bounded rfl,(hr.shot_terminal y).symm,(hr.shot_reduced y).symm,?_⟩
    intro i hi
    exact (hr.shot_cost_le y (hi.trans_eq hr.N)).symm

set_option maxRecDepth 4096 in
theorem Plan.row_finish (u : Plan b μ K z) (x : u.RowHist R ω γₐ Sₐ Hₐ M) (n : ℕ) :
    let e := Weights.Phase.schedule S₁ H₁ x.extras M n
    let cl := signedClock s.P p (M+1) S₁ H₁ (Weights.Phase.outgoing S₁ H₁ e)
    ∀ y : cl.Shot s.a R β₁ (μ/4) μ E₁ s.d c.T ω δ₁,
      u.RowData R ω γₐ Uₐ cl e y →
      StepClose s.a R (μ/4) U₁ S₁ H₁ e K M X (cl.reduced s.a R β₁ ω δ₁ y.r) u.Z →
      History.Corrects (History.afterShot (u.RowGood R ω γₐ Uₐ Sₐ Hₐ)) U₁ K u.Z x X n := by
  intro e cl y hy hc
  exact ⟨tags (signs s.P),y,show u.RowGood R ω γₐ Uₐ Sₐ Hₐ M e (tags (signs s.P)) y from ⟨rfl,hy⟩,hc⟩

end Damping.Clusters.Certified
