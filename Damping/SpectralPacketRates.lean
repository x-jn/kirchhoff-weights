module

public import Unified.PacketArcRadii
public import Unified.PacketLossBudget
public import Unified.PacketInverseStep
public import Unified.PacketBandsScale
public import Damping.SpectralOldBudget
public import Damping.SpectralTransferStep

@[expose] public section

/-!
# The constants chosen before the cluster scale

An extra bound for the old charges is chosen after the radius of the
active coordinates. The transfer comparison can then charge the full
new period using all constants fixed by these two choices.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

/-- Extra demands may depend on earlier allocations, never on the large scale
or the length of the finite section. -/
structure PacketDemand where
  B₀ : ℝ := 0
  D₁ : ℝ := 0
  θ₁ : ℝ := 1
  U₀ : ℝ := 0
  C₀ : ℝ := 0
  P₀ : ℝ := 0
  extraL : Loss.Compact → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ => 0
  newRate : Loss.Compact → ℝ → ℝ → Loss.Input → Passive.Constants → ℝ :=
    fun _ _ _ j _ => j.D
  extraZ : Loss.Compact → ℝ → ℝ → Loss.Input → Passive.Constants → ℝ :=
    fun _ _ _ _ _ => 0

def PacketDemand.size (req : PacketDemand) (c : ClockBounds s) :=
  max 1 (max req.B₀ (max s.a (2*c.H+4)))

theorem PacketDemand.one (req : PacketDemand) (c : ClockBounds s) : 1 ≤ req.size c :=
  le_max_left ..

theorem PacketDemand.lower (req : PacketDemand) (c : ClockBounds s) : req.B₀ ≤ req.size c :=
  (le_max_left ..).trans (le_max_right ..)

theorem PacketDemand.freq (req : PacketDemand) (c : ClockBounds s) : s.a ≤ req.size c :=
  (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

theorem PacketDemand.bound (req : PacketDemand) (c : ClockBounds s) : 2*c.H+4 ≤ req.size c :=
  (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))

def Plan.oldRate (u : Plan b μ K z) :=
  Weights.Cluster.oldRate (1/2000) c.H c.T (s.d/2) s.A c.v (energyCap s.a u.κ.leading μ) u.q.J

theorem Plan.oldRate_one (u : Plan b μ K z) : 1 ≤ u.oldRate := Weights.Cluster.oldRate_one ..

structure Plan.Rates (u : Plan b μ K z) (req : PacketDemand) : Prop where
  bounds : PacketLoss.Bounds u.κ b.Z (req.size c)
  large : req.U₀ ≤ u.κ.U
  duration : c.T ≤ u.κ.T
  gain : req.C₀ ≤ u.C
  leading : Loss.Leading u.κ u.C (max s.J req.P₀) u.η
  rate : u.C * (u.j.J + max s.J req.P₀ + (u.κ.radius s.a μ + 1)) ≤ u.j.D
  scale : 2 ≤ u.j.L
  cost : max 1 (Passive.packetCost c.H c.T) * u.oldRate ≤ u.j.L
  extra : req.extraL u.κ u.C u.D u.q.J ≤ u.j.L
  price : Transfer.price s.a b.Z (max s.A s.L)
    ((1+b.Z)*u.oldRate) ((1+b.Z)*req.newRate u.κ u.C u.D u.j u.q) K ≤ u.Z
  budget : req.extraZ u.κ u.C u.D u.j u.q ≤ u.Z
  dual : req.D₁ ≤ u.D
  small : 0 < req.θ₁ → u.θ ≤ req.θ₁
  arcs : u.radii.PacketFits s.a μ s.A c.H c.T s.d c.v u.ψ u.κ.leading u.q.J

variable {u : Plan b μ K z} {req : PacketDemand}

theorem Plan.Rates.old (h : u.Rates req) : u.oldRate ≤ u.j.L :=
  (le_mul_of_one_le_left (zero_le_one.trans u.oldRate_one) (le_max_left ..)).trans h.cost

theorem Plan.Rates.loss (h : u.Rates req) :
    u.oldRate ≤ u.κ.secondary u.j s.a μ :=
  Loss.Compact.covers (zero_lt_one.trans s.grows) u.band.positive h.old

theorem Plan.Rates.inverse (h : u.Rates req) :
    max 1 (Passive.packetCost c.H c.T) * u.oldRate ≤ u.j.L * u.q.F :=
  h.cost.trans (le_mul_of_one_le_right u.j.hL
    ((le_add_of_nonneg_left (add_nonneg u.j.hJ
      (u.κ.radius_pos (zero_lt_one.trans s.grows) u.band.positive).le)).trans
      u.secondary.gains.chart))

end Damping.Clusters.Certified
