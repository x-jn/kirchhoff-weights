module

public import Unified.PacketSamplePlan
public import Unified.PacketFutureRead
public import Unified.TrialClosure
public import Unified.ForecastSigned

@[expose] public section

/-!
# The moving source sample on a signed clock

The trial estimate is applied after the stronger smallness threshold
has been fixed. A common additive error is not carried through
earlier flights.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors anchor)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Filter Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}

open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Weights.Cluster (Band Packets)
open Kirchhoff.Cascade.EdgeTypes (I)
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix EdgeDrift pureWeight tameSum)
open Damping.Transfer.Modal (PacketSample)
open MeasureTheory

variable {R : ℝ} {out : ℕ → ℕ}
    {cl : Clock Bool p (M+1)} {D₁ : support (M+1) → Weights.Cluster.Param}
    {r : support (M+1) → ℝ}
    {ν₁ : ∀ j, Measure (Band (D₁ j) (r j))} [∀ j, IsProbabilityMeasure (ν₁ j)]
    {sys : cl.PacketSystem D₁ r ν₁} {model : Parameters cl.m (ℝ × ℝ)}
    {Y : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}

local notation "S₁" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "box₀" => cl.trial s.a R (μ/4) μ u.κ.leading u.q.J (1001/2000) V₁ K Y Z E₀
local notation "ref₀" => signedTable cl.m (factors z) s.X s.frame

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Plan.AtScale.sample_table (hw : u.AtScale R) (hs : u.SampleAt R)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a R (μ/4) u.D V₁ Y ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall anchor (u.ν/2))
    (hd : EdgeDrift model (pureWeight cl.m s.a R V₁ cl.short cl.long cl.out) b.drift)
    (t : (box₀).box) (stop : ℕ → Packets D₁ r → ℝ)
    (hshift : ∀ e (i : cl.Time e),
      dist (model e i) (sys.sourceParams t.val stop e i) ≤
        weight s.a R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (energyCap s.a u.κ.leading μ+1)) :
    ∃ w : PacketSample cl s.X (factors z) (closedBall anchor u.ν),
      w.Y = t.val.1 ∧ w.params = sys.sourceParams t.val stop ∧
        2*b.Y^2 * (max 1 c.sampleGain * (2 * tameSum
          (pureWeight cl.m s.a R V₁ cl.short cl.long cl.out) w.params w.Y w.refState)) ≤ 1 := by
  subst cl
  let cl := signedClock s.P p (M+1) S₁ H₁ out
  obtain ⟨hr,he,_,_,_⟩ := hw.data.data.at_clock (c := cl) rfl hp
  have hs' : Bootstrap.TrialScale s.a R (μ/4) μ (1/2000) u.ν u.D u.q.J u.κ.leading
      s.J b.drift b.sampleTolerance K (width K) V₁ S₁ H₁ := hs
  obtain ⟨hq,_,ht⟩ := hs'.packet_all (c := cl) (g := sys) (k := stop) (t := t)
    hp hm hin hd hr he hshift
  refine ⟨⟨s.frame,t.val.1,sys.sourceParams t.val stop,
    mem_closedBall_self u.fits.budget.inside.le,hq⟩,rfl,rfl,?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (zero_le_one.trans (le_max_left _ _))) (mul_nonneg zero_le_two (sq_nonneg _))).trans b.sample_small

end Damping.Clusters.Certified
