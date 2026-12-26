module

public import Unified.StageEquations
public import Unified.InverseClocks
public import Weights.ClusterSolve
public import Weights.ClusterTrialCompare
public import Damping.SpectralTransferSystem

@[expose] public section

/-!
# Data for the inverse on actual spectral packets

The passive inverse sees the central matrices, the flight times and
the damping parameters. The stiffness used to compute those matrices
still includes every spectral point.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Directions Cascade.PassiveRoute
open Cascade.HalfStay (Endpoint)
open Weights.Phase
open Damping.Waits (nodeGen err)
open Damping.Transfer.Modal (Trace)

namespace Passive

/-- Product bounds on the two relevant intervals. The divisors
are computed from exactly the same table as the centre equations. -/
structure PacketData (q : Constants) (α μ : ℝ)
    (S H : ℕ → ℝ) (e : ℕ → ℕ) (K N : ℕ)
    (A : Label → ℕ → Op) (D : ℕ → ℝ) (r : HalfStay.Route) : Prop where
  past : ∀ i : Label, introEdge i < N → 1 ≤ i.1 → ∀ v : Plane, ‖v‖ = 1 →
    Endpoint (r.U i (introEdge i)) .past v →
    PastData (A i) D (pastDivisors r S H e K A i) v (pastStart S H e K i)
      (pastStop S H e i) q.A q.B q.c q.d μ α (H (i.1-1))
  future : ∀ i : Label, introEdge i < N → removeEdge i+1 ≤ N → ∀ v : Plane, ‖v‖ = 1 →
    Endpoint (r.U i (removeEdge i+1)) .future v →
    FutureData (A i) D (futureDivisors r S H e K N A i) v (futureStart S H e i)
      (futureStop S H e K N i) (middle S H e N) q.B q.c α (S i.1)

/-- Bounds that remain meaningful when the central trajectories
are driven by the stiffness of a nontrivial spectral distribution. -/
structure PacketStep (a R : ℝ) (V : ℕ → ℝ) (K l j : ℕ) (C z D D' : ℝ) (T U : Op) : Prop where
  time : |D-D'| ≤ C*z
  near : l ≤ j+K+1 → ‖T-U‖ ≤ C*z
  past : ‖T-U‖ ≤ C * Damping.Waits.freq R a l * z
  future : ‖T-U‖ ≤ C * Damping.Waits.freq R a l * (err V R a j * z)

end Passive

namespace Restore.Clock
open MeasureTheory
open Weights.Cluster (Band Param Packets central)
open scoped Classical

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]

namespace PacketSystem

variable (g : c.PacketSystem D r ν) (β : ℝ) (γ : ℝ → ℝ) (ω : Label → ℝ)
    (z : c.Path) (κ : ℕ → Packets D r → ℝ)

/-- Actual central readings. Only frequencies, damping and elapsed
times are used in the inverse. The transfer matrices are obtained
from the full coefficient through `external`. -/
def phaseTrace : Trace Label where
  modes := support M
  active j := activeAt (c.owner j)
  generation := Prod.fst
  frequency := ω
  friction := γ
  base := β
  duration := g.phaseTime z κ
  x j i t := if h : i ∈ support M then (central (g.arc z κ j t) ⟨i,h⟩).1 else 0
  v j i t := if h : i ∈ support M then (central (g.arc z κ j t) ⟨i,h⟩).2 else 0

/-- Two identities needed to replace the extended table by the
central transfer in the passive update. -/
structure Centre (a R : ℝ) : Prop where
  table : ∀ i ∈ support M, g.external a R β γ ω z κ i = g.matrix z κ i
  loss : g.exponent z κ = fun b => Stage.exponent a R β (γ (ω (c.slotLabel b)))
    c.short c.long c.out (g.phaseTime z κ)

end PacketSystem

open Damping.Clusters (Narrow phaseWindow)
open Damping.Waits (ups)

variable {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {cent d : Label → ℝ}
  {a R m T β : ℝ}

theorem stage_centre
    (F : Narrow Label U ω γ cent (fun i => Damping.Waits.freq R a i.1))
    (hb : 0 < β) (hβ : β ≤ 1) (hT : 0 ≤ T)
    (hd : ∀ i, d i ∈ phaseWindow γ (cent i) (Damping.Waits.freq R a i.1))
    (hN : 0 < c.N) (θ : ℕ → ℝ) (hs : Schedule a R (ups γ R a m) c.short c.long)
    (z : c.Path) (κ : ℕ → Packets (Damping.Clusters.Narrow.centres β γ d (support M))
      (fun j => Damping.Waits.freq R a j.val.1) → ℝ) :
    (c.stageSystem F hb hβ hT hd hN θ hs).Centre β γ d z κ a R := by
  refine ⟨stage_external F hb hβ hT hd hN θ hs z κ,?_⟩
  funext i j
  exact stage_exponent F hb hβ hT hd hN θ hs z κ i j

end Restore.Clock

end Kirchhoff.Unified.Stage
