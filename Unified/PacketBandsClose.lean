module

public import Unified.PacketBandsStepClose
public import Unified.PacketBandsTests

@[expose] public section

/-!
# Packet tests for normalized connection estimates

A time and coefficient estimate on the normalized unit interval
suffices on the new edge. The retained period table and the budget
for testing the external matrices are unchanged.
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
open Kirchhoff.Weights.Old (Period)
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
set_option maxHeartbeats 500000 in
theorem AtPlan.packet_tests_of_close (h : d.AtPlan u B C) (hr : u.Rates req)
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
      let p₀ := connectionPeriod s.X d.ω d.R M (v k (i.val+(k:ℤ)).toNat) i.val
      Period.Valid b.Z p₀ ∧ Period.Close p₀ ((a₀).phasePeriod (f x) (κ x) j)
        (req.newRate u.κ u.C u.D u.j u.q * weight₀ j)) :
    ∀ x, StepClose s.a d.R (μ/4) V₁ S₀ H₁ updated K M (prop₀ k)
        ((a₀).external s.a d.R β₁ γ d.ω (f x) (κ x)) u.Z ∧
      PreparedBands route₀ S₀ H₁ updated K (M+1)
        ((a₀).external s.a d.R β₁ γ d.ω (f x) (κ x)) u.q.B u.q.c u.θ μ := by
  subst cl
  obtain ⟨P,hT,_,hp⟩ := hold
  have ht' := b.packet_times u.band.chosen hτ q ht (fun _ _ => c.aperture.radius)
  have hf := h.hw.frequencies d.ω h.hω
  have hShear := (hf.tests b.constants h.hw.transfer
    ((le_max_left _ _).trans u.secondary.freq)).1
  let g := d.system c cl₀ hN (fun _ => 1) hs
  intro x
  have hstep₀ := packet_path_step_of_close (p := p) (k := p) (c := cl₀) (M := M) (K := K)
    (X := s.X) (z := z) (n := k)
    (Ds := Narrow.centres β₁ γ d.ω (support (M+1)))
    (rs := fun i : support (M+1) => d.radius i.val)
    (νs := d.F.truncatedLaw beta_one d.inside (support (M+1))) (sys := g)
    (v := v) (U := T) (e := e) (G := max s.A s.L) (fs := f) (ks := κ)
    (F₀ := b.Z) (I₀ := u.oldRate) (J₀ := req.newRate u.κ u.C u.D u.j u.q) (Pold := P)
    h.hw.phase.setup h.hω hnear hsel he.symm q x hf le_rfl hShear b.constants.large
    b.ceiling (ht' x) hT (hp x) (hnew x)
  have hstep := Sparse.step_weaken hstep₀ h.hw.phase.setup.ready.ready.clock hr.price
  have hprep := (hprot.2.2 (g.external s.a d.R β₁ γ d.ω (f x) (κ x))
    (g.external_det s.a d.R β₁ γ d.ω (f x) (κ x)) hstep).2.2.2
  exact ⟨hstep,Sparse.bands_weaken hprep u.secondary.upper u.secondary.lower le_rfl⟩

end PacketScale
end Damping.Clusters.Certified
