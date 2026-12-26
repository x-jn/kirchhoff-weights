module

public import Unified.PacketBandsHeld
public import Unified.PacketFutureTrial

@[expose] public section

/-!
# Phase tests and passive data in one spectral trial box

The selected integer and its forecast are fixed throughout the entire
trial box. Both directions use the same family of retained periods.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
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
open Kirchhoff.Unified.Select (transfers connectionPeriod)

namespace PacketScale

variable {d : PacketScale s U w} {X : Type*}
    [TopologicalSpace X] {e out : ℕ → ℕ} {T : Label → ℕ → Directions.Op}

variable {cl : Clock Bool p (M+1)} {hN : 0 < cl.N}
    {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    {f : X → cl.Path} {κ : X → ℕ → d.fibers (support (M+1)) → ℝ}

local notation "a₀" => d.system c cl hN (fun _ => 1) hs
local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R

local notation "route₀" => itinerary s.P (factors z)
local notation "cl₀" => signedClock s.P p (M+1) S₀ H₁ out
local notation "L₁" => stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))
local notation "fees" => u.levels.charges s.a d.R (μ/4) V₁ S₀ H₁ K u.Z

variable {v : ℕ → ℕ → Parameter} {k : ℕ} {τ : ℕ → ℝ} {req : PacketDemand}

local notation "prop₀" => transfers s.X (factors z) d.ω d.R M (middle S₀ H₁ e M) T v
local notation "updated" => Weights.Phase.schedule S₀ H₁ e M k
local notation "weight₀" => cl.trialWeight s.a d.R (μ/4) V₁ K

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem AtPlan.packet_tests (h : d.AtPlan u B C) (hr : u.Rates req)
    (hnear : ∀ j ≤ k+1+minimum S₀ H₁ (M+1), ‖v k j - (β₁,E₁)‖ ≤ u.ξ)
    (hsel : Select.Selected route₀ S₀ H₁ e K M T prop₀ u.levels.η
      (reserve u.levels.η fees M) k)
    (hprot : Protected route₀ s.a d.R (μ/4) V₁ S₀ H₁ e K M k T (prop₀ k) u.levels.η fees
      u.levels.C u.levels.q u.α₀ u.levels.A u.levels.G u.levels.c u.θ μ u.Z)
    (he : Weights.Phase.outgoing S₀ H₁ updated = out) (hc : cl = cl₀)
    (hτ : cl.Centers s.P (factors z) s.frame τ)
    (q : (a₀).Trials f κ L₁ c.H B C)
    (ht : (a₀).Stops f τ (fun _ => c.d) (fun _ => c.v) κ)
    (hold : d.Held u cl hN hs f κ e T)
    (hnew : ∀ x, ∀ i i' : cl.Time (Fin.last M), i'.val = i.val+1 →
      let j := cl.stamp (Fin.last M) i
      (a₀).TracksPeriod (f x) (κ x) j b.Z (req.newRate u.κ u.C u.D u.j u.q * weight₀ j)
        (connectionPeriod s.X d.ω d.R M (v k (i.val+(k:ℤ)).toNat) i.val)) :
    ∀ x, StepClose s.a d.R (μ/4) V₁ S₀ H₁ updated K M (prop₀ k)
        ((a₀).external s.a d.R β₁ γ d.ω (f x) (κ x)) u.Z ∧
      PreparedBands route₀ S₀ H₁ updated K (M+1)
        ((a₀).external s.a d.R β₁ γ d.ω (f x) (κ x)) u.q.B u.q.c u.θ μ := by
  obtain ⟨P,hT,_,hp⟩ := hold
  have ht' := b.packet_times u.band.chosen hτ q ht (fun _ _ => c.aperture.radius)
  exact h.hw.packet_paths (M := M) (k := k) (ω := d.ω) (e := e) (out := out)
    (v := v) (U₀ := T) (cl := cl)
    (D := Narrow.centres β₁ γ d.ω (support (M+1)))
    (r := fun i : support (M+1) => d.radius i.val)
    (ν := d.F.truncatedLaw beta_one d.inside (support (M+1)))
    (g := a₀) (X := X) (f := f) (κ := κ)
    (L := L₁) (H := c.H) (B := B) (C := C)
    (Pold := P) (I₀ := u.oldRate)
    (J₀ := req.newRate u.κ u.C u.D u.j u.q)
    h.hω hnear hsel hprot he hc q rfl b.ceiling ht' hr.price hT hp hnew

open Kirchhoff.Unified.Stage.Bootstrap (tameSum pureWeight)
open Damping.Transfer.Modal (PacketSample)
open Metric

variable {A ρ : ℝ} {t : PacketSample cl s.X (factors z) (closedBall Weights.Coupled.anchor ρ)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem Held.data {e' : ℕ → ℕ} (hold : d.Held u cl hN hs f κ e T)
    (h : d.AtPlan u B C) (hp : u.Past C d.R)
    (he : Weights.Phase.outgoing S₀ H₁ e' = out)
    (ha : Allowed S₀ H₁ (width K) out) (hc : cl = cl₀)
    (hτ : cl.Centers s.P (factors z) s.frame τ)
    (q : (a₀).Trials f κ L₁ c.H B C)
    (ht : (a₀).Stops f τ (fun _ => c.d) (fun _ => c.v) κ)
    (x : X) (hr : ρ ≤ s.r)
    (hclose : t.PacketClose d.R A V₁ ((a₀).phasePeriod (f x) (κ x)))
    (hsmall : 2*b.Y^2 * (max 1 A * (2 * tameSum (pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out)
      t.params t.Y t.refState)) ≤ 1)
    (hband : PreparedBands route₀ S₀ H₁ e' K (M+1)
        ((a₀).external s.a d.R β₁ γ d.ω (f x) (κ x)) u.q.B u.q.c u.θ μ) :
    Passive.PacketData u.q (μ/4) μ S₀ H₁ e' K (M+1)
      ((a₀).external s.a d.R β₁ γ d.ω (f x) (κ x)) ((a₀).phaseTime (f x) (κ x)) route₀ := by
  obtain ⟨P,_,hj,hh⟩ := hold
  exact h.trial_data (e := e') (out := out) (cl := cl) (hN := hN)
    (hs := hs) (θ := fun _ => 1) (f := f) (κ := κ) (A := A)
    (ρ := ρ) (I₀ := u.oldRate) (t := t) (Pold := P) he ha hc hτ q ht x hp.jump
    (hh x) hj hr hclose hsmall hband

end PacketScale
end Damping.Clusters.Certified
