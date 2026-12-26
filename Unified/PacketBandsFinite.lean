module

public import Unified.PacketBandsRun
public import Unified.PacketBandsSolved

@[expose] public section

/-!
# Simultaneous construction of all finite packet stages

The empty problem has no flight. Its external transfer is the identity.
Each positive stage is a genuine trial with positive terminal index.
The induction allows the caller to retain any additional established
estimates on a solved trial.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (FrequencyBudget)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Cluster (stageWeight)

open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified.Forecast (Parameter)
open Kirchhoff.Unified.Select (transfers)

namespace PacketScale

variable {d : PacketScale s U w}
local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P (factors z)
local notation "fees" => u.levels.charges s.a d.R (μ/4) V₁ S₀ H₁ K u.Z

def Step (d : PacketScale s U w) (u : Plan b μ K z) (B C : ℝ)
    (Q : ∀ M, (ℕ → ℕ) → PacketShot d c p M → Prop)
    (M : ℕ) (e : ℕ → ℕ) (T : Label → ℕ → Directions.Op) : Prop :=
  let S := s.trialS d.R
  let H := s.trialH d.R
  let W := s.trialU d.R
  let D := u.levels.charges s.a d.R (μ/4) W S H K u.Z
  ∃ (natural : ℕ → Parameter) (v : ℕ → ℕ → Parameter) (δ V ε : ℝ),
    Forecast.Window (minimum S H M) (width K) (minimum S H (M+1))
      (β₁,E₁) δ V ε natural v ∧ ε ≤ u.ξ ∧ V ≤ u.ξ ∧
    let P := transfers s.X (factors z) d.ω d.R M (middle S H e M) T v
    ∀ n, Select.Selected route₀ S H e K M T P u.levels.η (reserve u.levels.η D M) n →
      Protected route₀ s.a d.R (μ/4) W S H e K M n T (P n) u.levels.η D
        u.levels.C u.levels.q u.α₀ u.levels.A u.levels.G u.levels.c u.θ μ u.Z →
      (∀ j ≤ n+1+minimum S H (M+1), ‖v n j - (β₁,E₁)‖ ≤ u.ξ) →
      let f := Weights.Phase.schedule S H e M n
      ∃ y : PacketShot d c p (M+1), y.Solved u B C f ∧ Q (M+1) f y ∧
        StepClose s.a d.R (μ/4) W S H f K M (P n) y.transfer u.Z

private def Branch (d : PacketScale s U w) (c : ClockBounds s) (p : ℕ) [NeZero p] : ℕ → Type
  | 0 => Unit
  | M+1 => PacketShot d c p (M+1)

private def transfer : ∀ M, Branch d c p M → Label → ℕ → Directions.Op
  | 0, _ => fun _ _ => 1
  | M+1, y => (show PacketShot d c p (M+1) from y).transfer

private def valid (u : Plan b μ K z) (B C : ℝ)
    (Q : ∀ M, (ℕ → ℕ) → PacketShot d c p M → Prop) :
    ∀ M, (ℕ → ℕ) → Branch d c p M → Prop
  | 0, e, _ => e = 0
  | M+1, e, y => PacketShot.Solved y u B C e ∧ Q (M+1) e y

variable (Q : ∀ M, (ℕ → ℕ) → PacketShot d c p M → Prop)

local notation "tbl" => transfer (d := d) (c := c) (p := p)
local notation "link" => fun (_ : ℕ) _ _ _ _ => True

private theorem extend {M : ℕ} {e : ℕ → ℕ} {x : Branch d c p M}
    (h : d.Step u B C Q M e (tbl M x)) :
    u.Extension (valid u B C Q) (link) tbl d.R d.ω M e x := by
  obtain ⟨natural,v,δ,V,ε,hw,hε,hV,hs⟩ := h
  refine ⟨natural,v,δ,V,ε,hw,hε,hV,?_⟩
  intro P n hsel hp hn
  obtain ⟨y,hy,hq,hc⟩ := hs n hsel hp hn
  exact ⟨y,⟨hy,hq⟩,trivial,y.determinant,hc⟩

theorem AtPlan.shots (h : d.AtPlan u B C)
    (hzero : d.Step u B C Q 0 0 (fun _ _ => 1))
    (hsucc : ∀ M (e : ℕ → ℕ) (x : PacketShot d c p M), x.Solved u B C e → Q M e x →
      (∀ j, e j ≤ width K) →
      RoutePass route₀ S₀ H₁ e x.transfer K M (reserve u.levels.η fees M) →
      RegularPath route₀ S₀ H₁ e K M x.transfer u.levels.C u.levels.q (allowance u.α₀ fees M) →
      d.Step u B C Q M e x.transfer) :
    ∀ M : ℕ, 0 < M → ∃ (e : ℕ → ℕ) (x : PacketShot d c p M),
      (∀ j, e j ≤ width K) ∧ x.Valid u B C e ∧ x.cl.Prepared μ x.path := by
  have hdet (i : Label) (j : ℕ) : (tbl 0 () i j).det = 1 := by
    change LinearMap.det ((1 : Directions.Op).toLinearMap) = 1
    rw [ContinuousLinearMap.toLinearMap_one,map_one]
  have next (M : ℕ) (e : ℕ → ℕ) (x : Branch d c p M)
      (hx : valid u B C Q M e x) (he : ∀ j, e j ≤ width K)
      (hp : RoutePass route₀ S₀ H₁ e (tbl M x) K M (reserve u.levels.η fees M))
      (hr : RegularPath route₀ S₀ H₁ e K M (tbl M x) u.levels.C u.levels.q
        (allowance u.α₀ fees M)) :
      u.Extension (valid u B C Q) (link) tbl d.R d.ω M e x := by
    apply extend Q
    cases M with
    | zero =>
      change e = 0 at hx
      subst e
      exact hzero
    | succ n =>
      change PacketShot.Solved x u B C e ∧ Q (n+1) e x at hx
      exact hsucc (n+1) e x hx.1 hx.2 he hp hr
  obtain ⟨_,a,y,_,_,_,hy,_⟩ :=
    h.hw.packet_sequence (valid u B C Q) (link) tbl h.hω () rfl hdet next
  rintro (_|M) hM
  · exact (Nat.lt_irrefl _ hM).elim
  obtain ⟨he,_,_,hx,_⟩ := hy (M+1)
  have hs : PacketShot.Solved (y (M+1)) u B C (a (M+1)) := hx.1.1
  exact ⟨a (M+1),y (M+1),he,hs.toValid,hs.prepared⟩

end PacketScale
end Damping.Clusters.Certified

