module

public import Unified.PacketFutureOutputNear
public import Unified.PacketFutureOutputBounds
public import Unified.PacketArcBand
public import Unified.PacketArcNew

@[expose] public section

/-!
# Physical output at every step of a packet trial

Only the fixed clock and frequency caps enter the price. The solved
specialization obtains the entrance comparison from the coarse active
bound, before tightening that bound by the inverse.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Inverse (NodeBound OutputComparison)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (pureWeight)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "V₁" => s.trialU d.R

namespace PacketScale

variable {cl : Clock Bool p M} {θ τ : ℕ → ℝ} {hN : 0 < cl.N}
    {hs : Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    {X : Type*} [TopologicalSpace X] {f : X → cl.Path}
    {κ : X → ℕ → d.fibers (support M) → ℝ} {L : ℕ → support M → ℝ}

local notation "g₁" => d.system c cl hN θ hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem AtPlan.output (hw : d.AtPlan u B C) (hp : u.Past C d.R)
    (hS : cl.short = s.trialS d.R) (hH : cl.long = s.trialH d.R)
    (hτ : cl.Centers s.P (factors z) s.frame τ) (hθ : θ = fun _ => 1)
    (q : (g₁).Trials f κ L c.H B C)
    (ht : (g₁).Stops f τ (fun _ => c.d) (fun _ => c.v) κ)
    (x : X) (hz : cl.Matches (f x))
    (hmargin : ∀ n ≤ cl.N, s.d^2/2 ≤ cl.margin β₁ (f x) n)
    (hpas : cl.Small (μ/4) (f x))
    (hq : ∀ l i, (g₁).sourceParams (f x) (κ x) l i ∈ closedBall (β₁,E₁) u.ν)
    (hy : ∀ l (i : cl.Time l),
      ‖(f x).1 l i - signedPath s.P (factors z) s.frame (cl.m.kind l) i.val‖ ≤ u.ψ)
    (l : Fin M) (i j : cl.Time l) (hj : j.val = i.val+1) :
    OutputComparison (UniformInverse.Profile.weight (μ/4) (Wiring.external I (cl.m.kind l)) i.val)
      ((f x).1 l i) (cl.report ((g₁).response (f x) (κ x)) l i)
      ((signedCut s.P (cl.m.kind l)).F
        ((g₁).sourceParams (f x) (κ x) l i,EdgeTypes.freq s.a 1 (18/5) (factors z) (cl.m.kind l))
        i.val ((f x).1 l i))
      (pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out l i.val *
        packetNew s.A c.H c.T c.v) := by
  obtain ⟨hrate,hdrag,hρ,hd',hunit,hspeed⟩ :=
    hw.output_rates (θ := θ) (hN := hN) (hs := hs) hS hH l i j hj
  obtain ⟨hD,hu,hω,he,hcut,hm⟩ := hw.output_window hS hH (cl.stamp l i)
  obtain ⟨hd,hk,hb⟩ := hw.hw.output_source _ (hq l i)
  have hψ : u.ψ ≤ u.radii.source :=
    (le_mul_of_one_le_left u.fits.uniform.radius.pos.le
      (by norm_num : (1:ℝ) ≤ β₁+3)).trans u.fits.room
  have hc : 2 ≤ c.H := by linarith only [c.limits.lower]
  have hclear := hp.clearance M
  refine q.packet_output (t := x) (e := l) (i := i) (j := j)
    (A := s.A) (δ' := s.d/2) (cut := fun k => Waits.cutoff (μ/4) cl.short k.val.1)
    (ε := Stage.radius s.a d.R V₁ cl.short cl.long cl.out (cl.stamp l i))
    ht (zero_lt_one.trans s.grows) u.band.chosen.2.2.2.1 c.aperture.margin
    c.aperture.radius u.fits.sources hτ (u.output_nominal hτ hθ)
    (fun n _ => congrFun hθ n) (by norm_num) beta_one u.fits.uniform.radius hψ hc
    hj hz hd (hy l i) hk hb ?_ (hclear.omitted c.aperture.margin _)
    (zero_le_one.trans s.cap) hD hu hω ?_ he hcut hm hrate hdrag hρ hd' hunit hspeed (μ/4)
  · exact ((add_le_add le_rfl hclear.energy).trans_eq
      (by ring : (s.d/2)^2 + s.d^2/4 = s.d^2/2)).trans (hmargin _ (cl.stamp_le l i))
  intro k hk
  obtain ⟨a,v,ha,hv⟩ := cl.passive_at l i (Finset.mem_sdiff.mpr ⟨k.property,hk⟩)
  rw [← ha,← hv,cl.read_passive hz]
  exact (hpas a v).trans (le_mul_of_one_le_left (cutoff_pos ..).le one_le_two)

end PacketScale

namespace PacketShot

variable {x : PacketShot d c p M} {e : ℕ → ℕ}

local notation "w₀" => pureWeight x.cl.m s.a d.R V₁ x.cl.short x.cl.long x.cl.out

theorem Solved.output (h : x.Solved u B C e) (hw : d.AtPlan u B C) (hp : u.Past C d.R)
    (hq : ∀ l i, x.g.sourceParams x.path x.κ l i ∈ closedBall (β₁,E₁) (u.ν/2))
    (hy : NodeBound x.cl.m I (μ/4) w₀ (x.path.1 - x.target)
      (Bootstrap.coarse s.a μ u.κ.leading u.D u.q.J s.J))
    (l : Fin M) (i j : x.cl.Time l) (hj : j.val = i.val+1) :
    OutputComparison (UniformInverse.Profile.weight (μ/4) (Wiring.external I (x.cl.m.kind l)) i.val)
      (x.path.1 l i) (x.cl.report (x.g.response x.path x.κ) l i)
      ((signedCut s.P (x.cl.m.kind l)).F
        (x.g.sourceParams x.path x.κ l i,EdgeTypes.freq s.a 1 (18/5) (factors z) (x.cl.m.kind l))
        i.val (x.path.1 l i))
      (w₀ l i.val * packetNew s.A c.H c.T c.v) :=
  hw.output (hN := x.start) (hs := x.schedule) (κ := x.stop) hp x.short x.long h.centers
    h.sign h.trials h.stops x.t h.matches_path h.margin
    (fun a v => (x.t.property.2.2.1.1 a v).trans (h.radius a v))
    (fun e i => closedBall_subset_closedBall (half_le_self u.fits.budget.inside.le) (hq e i))
    (h.output_near hw hq hy) l i j hj

end PacketShot
end Damping.Clusters.Certified
