module

public import Unified.PacketBandsChoice
public import Damping.SparseProtected

@[expose] public section

/-!
# Exact finite branches with a single signed clock

A corrected trial need only certify its determinant and retained-step
error. The test margins and band estimates are propagated by the
integer selection, also at the empty stage.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast (Parameter)
open Kirchhoff.Unified.Select (transfers)
open Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M k : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {e : ℕ → ℕ}

variable {Y : ℕ → Type*} (ok : ∀ M, (ℕ → ℕ) → Y M → Prop)
    (link : ∀ M, (ℕ → ℕ) → Y M → ℕ → Y (M+1) → Prop)
    (table : ∀ M, Y M → Label → ℕ → Directions.Op)

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₀" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "route₀" => itinerary s.P b₁
local notation "fees" => u.levels.charges s.a R (μ/4) V₁ S₀ H₁ K u.Z
local notation "withPath" => withReturns ok table route₀ S₀ H₁ K u.levels.C
  u.levels.q u.α₀ fees

def Plan.Extension (u : Plan b μ K z) (R : ℝ) (ω : Label → ℝ)
    (M : ℕ) (e : ℕ → ℕ) (x : Y M) : Prop :=
  ∃ (natural : ℕ → Parameter) (v : ℕ → ℕ → Parameter) (d V ε : ℝ),
    Forecast.Window (minimum (s.trialS R) (s.trialH R) M) (width K) (minimum (s.trialS R) (s.trialH R) (M+1))
      (β₁,E₁) d V ε natural v ∧ ε ≤ u.ξ ∧ V ≤ u.ξ ∧
    let P := transfers s.X b₁ ω R M (middle (s.trialS R) (s.trialH R) e M) (table M x) v
    ∀ n, Select.Selected route₀ (s.trialS R) (s.trialH R) e K M (table M x) P u.levels.η
      (reserve u.levels.η (u.levels.charges s.a R (μ/4) (s.trialU R) (s.trialS R) (s.trialH R) K u.Z) M) n →
      Protected route₀ s.a R (μ/4) (s.trialU R) (s.trialS R) (s.trialH R) e K M n (table M x) (P n) u.levels.η (u.levels.charges s.a R (μ/4) (s.trialU R) (s.trialS R) (s.trialH R) K u.Z)
        u.levels.C u.levels.q u.α₀ u.levels.A u.levels.G u.levels.c u.θ μ u.Z →
      (∀ j ≤ n+1+minimum (s.trialS R) (s.trialH R) (M+1), ‖v n j - (β₁,E₁)‖ ≤ u.ξ) →
      let f := Weights.Phase.schedule (s.trialS R) (s.trialH R) e M n
      ∃ y : Y (M+1), ok (M+1) f y ∧ link M e x n y ∧
        (∀ i j, (table (M+1) y i j).det = 1) ∧
        StepClose s.a R (μ/4) (s.trialU R) (s.trialS R) (s.trialH R) f K M (P n) (table (M+1) y) u.Z

theorem Plan.AtScale.packet_advance (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    {x : Y M} (he : ∀ j, e j ≤ width K)
    (hp : RoutePass route₀ S₀ H₁ e (table M x) K M (reserve u.levels.η fees M))
    (hu : RegularPath route₀ S₀ H₁ e K M (table M x) u.levels.C u.levels.q
      (allowance u.α₀ fees M))
    (h : u.Extension ok link table R ω M e x) :
    Advance withPath link table route₀ S₀ H₁ K u.levels.η fees M e x := by
  obtain ⟨_,_,_,_,_,hwin,hε,hV,hsolve⟩ := h
  obtain ⟨n,hs,hprot,hnear⟩ := hw.packet_choice hω he hp hu hwin hε hV
  obtain ⟨y,hy,hl,hd,hc⟩ := hsolve n hs hprot hnear
  obtain ⟨hr,_,hcarry,_⟩ := hprot.2.2 _ hd hc
  exact ⟨n,y,hs.mem,⟨hy,hr⟩,hl,hcarry⟩

theorem Plan.AtScale.packet_sequence (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (initial : Y 0) (hinit : ok 0 0 initial)
    (hdet : ∀ i j, (table 0 initial i j).det = 1)
    (step : ∀ M e x, ok M e x → (∀ j, e j ≤ width K) →
      RoutePass route₀ S₀ H₁ e (table M x) K M (reserve u.levels.η fees M) →
      RegularPath route₀ S₀ H₁ e K M (table M x) u.levels.C u.levels.q
        (allowance u.α₀ fees M) →
      u.Extension ok link table R ω M e x) :
    ∃ (f : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (x : ∀ M, Y M),
      a 0 = 0 ∧ x 0 = initial ∧ (∀ j, f j ≤ width K) ∧
      (∀ M, (∀ j, a M j ≤ width K) ∧ (∀ j < M, a M j = f j) ∧
        a (M+1) = Weights.Phase.schedule S₀ H₁ (a M) M (Weights.Phase.outgoing S₀ H₁ f M) ∧
        withPath M (a M) (x M) ∧ link M (a M) (x M) (Weights.Phase.outgoing S₀ H₁ f M) (x (M+1))) ∧
      StablePath route₀ S₀ H₁ f K (fun M => table M (x M)) u.levels.η fees := by
  refine Weights.Phase.iterate withPath link table initial
    ⟨hinit,RegularPath.initial hdet⟩ ?_
  intro M e x hx he hp
  exact hw.packet_advance ok link table hω he hp hx.2 (step M e x hx.1 he hp hx.2)

end Damping.Clusters.Certified

