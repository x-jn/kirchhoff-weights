module

public import Unified.PacketBandsPath
public import Damping.SparseProtected
public import Unified.PacketBandsChoice
public import Unified.ForecastSigned

@[expose] public section

/-!
# Protected transfer tests for the exact packet trials

Each individual trial gives one extended transfer array, also defined
outside the equations' finite support. The same array is used in the
comparison and the prepared tests.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast (Parameter)
open Kirchhoff.Unified.Select (transfers connectionPeriod)
open Kirchhoff.Weights.Old (Period)
open Kirchhoff.Weights.Cluster (Band Packets)
open Kirchhoff.Gevrey.Averaging (Admissible)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M k : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {e out : ℕ → ℕ}
    {v : ℕ → ℕ → Parameter}
    {U₀ : Label → ℕ → Directions.Op}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₀" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "cl₀" => signedClock s.P p (M+1) S₀ H₁ out
local notation "route₀" => itinerary s.P b₁
local notation "updated" => Kirchhoff.Weights.Phase.schedule S₀ H₁ e M k
local notation "fees" => u.levels.charges s.a R (μ/4) V₁ S₀ H₁ K u.Z
local notation "prop₀" => transfers s.X b₁ ω R M (middle S₀ H₁ e M) U₀ v

variable {cl : Clock Bool p (M+1)} {D : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : cl.PacketSystem D r ν} {X : Type*} [TopologicalSpace X]
    {f : X → cl.Path} {κ : X → ℕ → Packets D r → ℝ}
    {L : ℕ → support (M+1) → ℝ} {B C H I₀ J₀ : ℝ}
    {Pold : ℕ → Period}

local notation "table₀" => Damping.Clusters.Transfer.table s.a R β₁ γ ω S₀ H₁
  (Weights.Phase.outgoing S₀ H₁ e) (middle S₀ H₁ e M) Pold
local notation "cost₀" => Damping.Clusters.Transfer.price s.a b.Z (max s.A s.L)
  ((1+b.Z)*I₀) ((1+b.Z)*J₀) K
local notation "weight₀" => Restore.Clock.trialWeight cl s.a R (μ/4) V₁ K

/-- The clock is abstracted before specialization to avoid unfolding the long
waits while elaborating each packet time. The equality is reflexive for the
signed clock used in the forecast. -/
theorem Plan.AtScale.packet_paths (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (hnear : ∀ j ≤ k+1+minimum S₀ H₁ (M+1), ‖v k j - (β₁,E₁)‖ ≤ u.ξ)
    (hs : Select.Selected route₀ S₀ H₁ e K M U₀ prop₀ u.levels.η
      (reserve u.levels.η fees M) k)
    (hprot : Protected route₀ s.a R (μ/4) V₁ S₀ H₁ e K M k U₀ (prop₀ k) u.levels.η fees
      u.levels.C u.levels.q u.α₀ u.levels.A u.levels.G u.levels.c u.θ μ u.Z)
    (he : Weights.Phase.outgoing S₀ H₁ updated = out)
    (hclock : cl = cl₀)
    (q : g.Trials f κ L H B C) (hb : g.β = β₁)
    (hh : Arcs.ceiling H ≤ b.Z)
    (ht : ∀ x, ∀ j < cl.N, Admissible b.Z (g.phaseTime (f x) (κ x) j))
    (hprice : cost₀ ≤ u.Z)
    (hU : U₀ = table₀)
    (hold : ∀ x, ∀ j < cl.center M, g.TracksPeriod (f x) (κ x) j b.Z
      (I₀ * weight₀ j) (Pold j))
    (hnew : ∀ x, ∀ d d' : cl.Time (Fin.last M), d'.val = d.val+1 →
      let j := cl.stamp (Fin.last M) d
      g.TracksPeriod (f x) (κ x) j b.Z (J₀ * weight₀ j)
        (connectionPeriod s.X ω R M (v k (d.val+(k:ℤ)).toNat) d.val)) :
    ∀ x, StepClose s.a R (μ/4) V₁ S₀ H₁ updated K M (prop₀ k)
        (g.external s.a R β₁ γ ω (f x) (κ x)) u.Z ∧
      PreparedBands route₀ S₀ H₁ updated K (M+1)
        (g.external s.a R β₁ γ ω (f x) (κ x)) u.q.B u.q.c u.θ μ := by
  subst cl
  exact fun x =>
    let hf := hw.frequencies ω hω
    let hShear := (hf.tests b.constants hw.transfer
      ((le_max_left _ _).trans u.secondary.freq)).1
    let hc := packet_path_step_close (p := p) (k := p) (c := cl₀) (M := M) (K := K)
      (X := s.X) (z := z) (n := k) (Ds := D) (rs := r) (νs := ν) (sys := g)
      (v := v) (U := U₀) (e := e) (G := max s.A s.L)
      (fs := f) (ks := κ) (F₀ := b.Z) (I₀ := I₀) (J₀ := J₀) (Pold := Pold)
      hw.phase.setup hω hnear hs he.symm q x hb hf le_rfl hShear b.constants.large
      hh (ht x) hU (hold x) (hnew x)
    let hstep := Sparse.step_weaken hc hw.phase.setup.ready.ready.clock hprice
    let hprep := (hprot.2.2 (g.external s.a R β₁ γ ω (f x) (κ x))
      (g.external_det s.a R β₁ γ ω (f x) (κ x)) hstep).2.2.2
    ⟨hstep,Sparse.bands_weaken hprep u.secondary.upper u.secondary.lower le_rfl⟩

end Damping.Clusters.Certified

