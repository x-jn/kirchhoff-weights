module

public import Unified.PacketArcCompare
public import Unified.PacketArcFixed
public import Unified.PacketArcRates
public import Unified.PacketArcPrices
public import Unified.PacketArcRows
public import Unified.PacketArcBand
public import Unified.BridgeScale
public import Damping.SpectralOldFrozen
public import Damping.SpectralPacketPrefix

@[expose] public section

/-!
# Old row comparisons for the physical signed packet trial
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

open Kirchhoff.Weights.Cluster (stageWeight spectralParam)
open Kirchhoff.Weights.Phase (outgoing)
open MeasureTheory

namespace PacketScale

variable {B C : ℝ} {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e f out : ℕ → ℕ} {τ : ℕ → ℝ}
    {cl : Clock Bool p (M+1)}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "sys" => d.system c cl hN (fun _ => 1) hs

variable {x : PacketShot d c p M}

local notation "g₀" => x.pastData K
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (PastData.Y g₀ cl z) (PastData.Z g₀ cl) (PastData.E g₀ cl)


open Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Cluster (mem_retained retained)
open Kirchhoff.Weights.Inverse (reserve)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

local notation "ideal₀" => fun e (i : cl.Time e) =>
  signedPath s.P (factors z) s.frame (cl.m.kind e) i.val

set_option warningAsError true
set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem AtPlan.old_rows (hw : d.AtPlan u B C) (hp : u.Past C d.R)
    {req : PacketDemand} (hcost : u.Rates req)
    (harcs : ArcScale s.a d.R (μ/4) s.A c.H c.T u.ψ S₁)
    (hx : x.Solved u B C e)
    (hc : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (ho : outgoing S₁ H₁ f = out) (he : ∀ j < M, f j = e j)
    (hb : ∀ j, f j ≤ width K)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hop : d.Opened u B C cl box₀ hN hs τ stop)
    (hE : ∀ j, |(g₀).E cl j - E₁| ≤ 3*u.ψ/4)
    (hX : ∀ l (i : cl.Time l), ‖(g₀).Y cl z l i - (ideal₀) l i‖ ≤ u.ψ)
    (hY : ∀ t : (box₀).box, ∀ l (i : cl.Time l), ‖t.val.1 l i - (ideal₀) l i‖ ≤ u.ψ) :
    ∀ t : (box₀).box, OldComparisons (m := cl.m) s.a 1 (18/5) (factors z) (signedCut s.P)
      (fun _ _ => (β₁,E₁)) ((g₀).Y cl z) t.val.1 (cl.report ((sys).response t.val (stop t)))
        (box₀).w (μ/4) u.radii.B₁ (reserve u.radii.ρ u.radii.H₂ u.q.J) := by
  intro t l hl i j hj
  let n := cl.stamp l i
  have hr := hx.toValid.retained hc ho he
  have hS : cl.short = S₁ := congrArg Clock.short hc
  have hH : cl.long = H₁ := congrArg Clock.long hc
  have ht : n < cl.center (l.val+1) := (cl.stamp_succ l hj).symm.trans_le (cl.stamp_mem l j).2
  have hn : n < x.cl.N := (ht.trans_le (cl.strict.monotone hl)).trans_eq (hr.center le_rfl).symm
  obtain ⟨step,hgap⟩ := hx.toValid.frozen (hN := hN) (hs := hs) (κ := stop)
    hw hp hc ho he hb hop.centers ((g₀).Y_old cl z)
    ((g₀).Z_old cl) (hx.toValid.E_history hr) hop.trials hop.stops t n hn
  have flight := step.toCommonFlight
  have hA := active_subset hl
  have howner : cl.owner n = l.val := active_at_stamp (c := cl) (i := i) (j := j) l hj
  have hold := (hr.owner hn).trans howner
  have hlow : (cl.inputAxis l i).val = (x.cl.marked x.start n).val :=
    ((sys).marked_input l i).trans flight.low.symm
  have hhigh : (cl.inputAxis l j).val = (x.cl.marked x.start (n+1)).val := by
    rw [(sys).marked_input l j,cl.stamp_succ l hj]
    exact flight.high.symm
  have hθ : x.g.θ n = 1 := congrFun hx.sign n
  have hσ : x.g.θ (n+1) = 1 := congrFun hx.sign (n+1)
  have h₂ : 2 ≤ c.H := by linarith only [c.limits.lower]
  have hz := cl.matches_box hop.anchored t
  obtain ⟨hrate,hdrag,hfreq,hdr,hunit,_⟩ :=
    hw.output_rates (hN := hN) (hs := hs) (θ := fun _ => 1) hS hH l i j hj
  obtain ⟨hp₀,hd₀,hfq₀,hdr₀,_⟩ :=
    flight.rates (η := localFreq s.a 1 (18/5) (factors z) l.val) hA (hw.packet_step hH hs n) hrate hdrag hfreq hdr hunit
  have hface := hop.trials.face hop.stops t l hj h₂ hunit hrate hdrag
  have htime := hx.toValid.retained_times hc ho he hop.centers n hn
  have hface₀ := hx.trials.prefix_face (c := cl) (e := l) (i := i) (j := j)
    hx.stops x.t hn hlow hhigh htime hσ flight.scale hA h₂ hunit hp₀ hd₀
  have hpass (k : support M) (hk : k ∉ retained M (activeAt l.val)) :
      ‖(x.cl.packetPath x.path x.κ).base n k‖ ≤ Waits.cutoff (μ/4) x.cl.short k.val.1 :=
    hx.passive n hn k (by rw [hold]; exact fun h => hk ((mem_retained k).mpr h))
  have hψ := u.fits.uniform.radius.pos
  have henergy : |x.cl.energyAt x.path n - E₁| ≤ u.ψ := by
    let k : Fin (cl.N+1) := ⟨n,Nat.lt_succ_of_le (cl.stamp_le l i)⟩
    have hr' := hx.toValid.E_history hr k (hn.le.trans_eq (hr.center le_rfl))
    exact (congrArg (fun v : ℝ => |v-E₁|) hr'.symm).trans_le
      ((hE k).trans (by linarith only [hψ]))
  obtain ⟨hroot,hprice,hbound,hR,heps,hcut⟩ :=
    hw.packet_prices (cl := x.cl) (A := activeAt l.val) (x := (x.cl.packetPath x.path x.κ).base n)
      (V := x.cl.energyAt x.path n) (ρ := (sys).ρ n) harcs x.short x.long hpass henergy hunit
  obtain ⟨y,v,href⟩ := u.output_nominal hop.centers (θ := fun _ => 1) rfl l i j hj
  have hoff := (hp.clearance M).offset
  rw [← x.short] at hoff
  have hfit := hcost.arcs.precision
  obtain ⟨V,Z,T,a,d₁,d₀,hm,hi₀,hi₁,hZ,h0,hen,hpas,hchart,hsign⟩ :=
    hx.trials.freeze (H := c.H) (τ := τ n) (u := c.d) (m := c.v)
      (E := E₁) (δ := s.d) (ψ := u.ψ) (ρ := (sys).ρ n) (η := localFreq s.a 1 (18/5) (factors z) l.val)
      (ε := fun k => Waits.cutoff (μ/4) x.cl.short k.val.1) (R := fun k => s.A * d.radius k.val)
      (c := cl) (e := l) (i := i) (j := j) (X := (g₀).Y cl z)
      (y := t.val.1 l i) (w := (ideal₀) l i) x.t hn hj hθ flight.scale hlow
      ((g₀).Y_old cl z l hl i) hface₀ h₂ (active_one hold) hunit hp₀ hd₀ hpass heps hcut
      href u.fits.uniform.radius (by norm_num) c.aperture.margin hfq₀ hdr₀ hoff
      (by norm_num) beta_one (hY t l i) (hX l i) hroot hbound hR hprice hfit.absorb
  have hwgt : 0 ≤ cl.trialWeight s.a d.R (μ/4) V₁ K n :=
    (hs.weight_pos (μ/4) cl.out K M n).le
  rw [show activeSet cl n = _ from active_set_at_stamp (c := cl) (i := i) (j := j) l hj] at hgap
  -- Name both finite supports and their laws explicitly before applying
  -- the old distance comparison to the two initial states.
  have hfc := flight.fixed_input (σ := Bool) (σ₀ := Bool) (p := p) (p₀ := p)
    (M := M) (N := M+1) (c := cl) (c₀ := x.cl)
    (D := fun j => spectralParam β₁ γ (d.ω j)) (r := d.radius)
    (ν := d.F.windows.law (d.F.curve beta_one d.inside))
    (a := sys) (a₀ := x.g) (H := c.H) (B := B) (C := C) (B₀ := B) (C₀ := C)
    (X := (box₀).box) (X₀ := x.box.box)
    (z := fun v : (box₀).box => v.val) (z₀ := fun v : x.box.box => v.val)
    (κ := stop) (κ₀ := x.stop)
    (L := stageWeight d.R s.a cl.short cl.long cl.out (support (M+1)))
    (L₀ := stageWeight d.R s.a x.cl.short x.cl.long x.cl.out (support M))
    (ε := Stage.radius s.a d.R V₁ cl.short cl.long cl.out n)
    (τ := τ n) (w := c.d) (m := c.v) (δ := s.d/2)
    (η := s.A) (E := Stage.energyCap s.a u.κ.leading μ) (W := cl.trialWeight s.a d.R (μ/4) V₁ K n) (e := l) (i := i) (j := j)
    (x := t) (x₀ := x.t) (V := V) (Z := Z) (t := T)
  have hfc₁ := hfc hx.trials hop.trials hz hj
  have hfc₂ := hfc₁ hface a step.bounds (active_one howner) step.small
  have hfc₃ := hfc₂ hZ h0 hen hpas hchart
  have hclose := hfc₃ (half_pos c.aperture.margin) hsign step.speed hwgt hgap
  have hstart := x.g.prefix_reads (c := cl) (e := l) (i := i) (j := j)
    (X := (g₀).Y cl z) x.path x.κ hx.agreement hn hj ((g₀).Y_old cl z l hl j) hface₀
  have hs₀ : u.ψ ≤ u.radii.source :=
    (le_mul_of_one_le_left hψ.le (by norm_num : (1:ℝ) ≤ β₁+3)).trans u.fits.room
  refine old_row («sys» := sys) (z := t.val) (κ := stop t) (e := l) (i := i) (j := j)
    (x := (g₀).Y cl z l i) (X := (g₀).Y cl z l j)
    (α := μ/4) (zero_lt_one.trans s.grows) u.band.chosen.2.2.2.1 c.aperture.margin
    c.aperture.radius u.fits.sources hop.centers hj hz rfl rfl hface
    ((hX l i).trans hs₀) ((hY t l i).trans hs₀) d₁ d₀ a.signal hface₀.signal
    hm hclose hfit.stop ?_ hfit.exterior ?_ hi₀ hi₁ hstart
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfit.mixed (norm_nonneg _)
  rw [← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left hcost.arcs.old hwgt

end PacketScale
end Damping.Clusters.Certified
