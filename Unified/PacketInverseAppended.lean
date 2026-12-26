module

public import Unified.PacketInverseNew
public import Unified.PacketForecastModel
public import Unified.TrialPlan
public import Unified.ForecastSigned

@[expose] public section

/-!
# The two inverse inputs at a chosen physical scale

All radii, constants of the passive test and signed reference functions
are taken from the fixed plan.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters evaluate Prefix)
open Kirchhoff.Unified.Forecast (Parameter Orbit inClock)
open Kirchhoff.Unified.Forecast.Packet (trajectory leg retainedPoint)
open Kirchhoff.Weights.Inverse (Energy EndComparisons budget)
open Kirchhoff.Weights.Cluster (Band Packets)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {e out : ℕ → ℕ}
    {cl : Clock Bool p (M+1)} {D₁ : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν₁ : ∀ j, Measure (Band (D₁ j) (r j))} [∀ j, IsProbabilityMeasure (ν₁ j)]
    {sys : cl.PacketSystem D₁ r ν₁} {model : Parameters cl.m (ℝ × ℝ)}
    {Z : cl.SideValues}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₀" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R

variable {X : Type*} [TopologicalSpace X] {f : X → cl.Path}
    {stop : X → ℕ → Packets D₁ r → ℝ} {L : ℕ → support (M+1) → ℝ}
    {σ₀ : Label → Weights.Cluster.Param} {r₀ : Label → ℝ}
    {h : Forecast.Packet.Scale σ₀ r₀} {y : Forecast.Packet.State σ₀ r₀}
    {P Q : Parameter → Orbit Label} {B C A J η : ℝ} {region : Set Parameter} {flight : ℕ}

local notation "P₀" => inClock s.a M M P
local notation "Q₀" => inClock s.a M (M+1) Q
local notation "δ₀" => Stage.envelope u.q.envelopeA u.q.envelopeB μ flight
  (cl.trialWeight s.a R (μ/4) V₁ K)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Plan.AtScale.packet_appended (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (hp : Allowed S₀ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₀ H₁ out)
    (htrial : sys.Trials f stop L c.H B C) (ht : sys.T ≤ c.T)
    (hcentre : ∀ x, sys.Centre β₁ γ ω (f x) (stop x) s.a R)
    (hb : Forecast.Packet.Frame h s.a R β₁ K M ω γ)
    (hmodel : Forecast.Packet.Model s.a R (μ/4) β₁ E₁ A b.Z J η V₁ S₀ H₁ K (width K) M
      h region P Q y)
    (hz : ∀ i : cl.Slot, i.future = true → (cl.slotLabel i).1+K+3 ≤ M/4 →
      ∀ v : i.Local cl.N, cl.center M ≤ i.index v →
        Z i v = retainedPoint h (trajectory h P₀ Q₀ y (out M) (i.index v - cl.center M)) (cl.slotLabel i))
    (hfield : ∀ x, ∀ j ∈ Finset.Ico (cl.center M) cl.N,
      let w := leg h P₀ Q₀ y (out M) (j-cl.center M)
      |sys.phaseTime (f x) (stop x) j - w.duration| ≤ δ₀ j ∧
        ∀ t, t ∈ Set.Icc 0 (sys.phaseTime (f x) (stop x) j) → t ∈ Set.Icc 0 w.duration →
          |sys.phaseField (f x) (stop x) j t - w.coeff t| ≤ δ₀ j)
    (x : X) (i : cl.Slot) (hi : i.future = true) (ho : (cl.slotLabel i).1+K+3 ≤ M/4) :
    Passive.NewComparison u.q s.a R (μ/4) μ V₁ S₀ H₁ out K M (cl.slotLabel i).1 cl.N
      (sys.external s.a R β₁ γ ω (f x) (stop x) (cl.slotLabel i))
      (sys.exponent (f x) (stop x) i) (i.model (Z i)) := by
  subst cl
  have hfreq := hw.frequencies ω hω
  have htests := (hfreq.tests b.constants hw.transfer (le_max_left s.A s.L)).2
  have hu : Arcs.factor b.Z b.Z ≤ u.κ.U :=
    (le_mul_of_one_le_right (Arcs.factor_nonneg
      ((Real.exp_pos _).trans_le b.large).le _) c.large.le).trans u.primary.scaled
  exact htrial.new_comparisons (flight := flight) hcentre hw.energy.toReady.toSchedule
    b.ceiling (ht.trans b.time) u.primary.duration hu u.secondary.price htests
    (fun i => (hfreq.labels i).sign) u.secondary.reference hp hb hmodel.prediction
    (fun _ hu => hmodel.regular (Finset.mem_Icc.mpr (hp M)) hu) hz hfield x i hi ho

end Damping.Clusters.Certified
