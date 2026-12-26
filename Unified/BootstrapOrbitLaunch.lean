module

public import Unified.BootstrapOrbit
public import Unified.RestoreCalibration
public import Damping.SparseFactory

@[expose] public section

/-!
# Opening all physical arcs on the selected windows

A solution specified only up to its successive stops is compared
with a single extension of each of its arcs. This supplies the
common time interval needed by the modal calibration.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.CutReference
open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Restore Metric Damping.Sparse
open Damping.Transfer.Modal (relative)
open Damping.Waits (err)

variable {p M W : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E R α μ A F H T d ν D δ D₀ ξ C B₀ ψ η L η₀ L₀ ε : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ v, (P v).b.frame = CutFrame.frame v}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {z : c.Path}
    {r : Restore.Run}

theorem Dynamics.passage_of_bound
    (h : Dynamics c a R α β E A T U ω (dragOf β ω γ) 1 z r)
    (hs : OrbitScale a R α β E A T η ψ L D W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hb : ∀ k : K p Bool, Ideal.Bounds (base β E a f g b k) H ξ)
    (hw : Ideal.Aperture D₀ H T δ d ν ξ)
    (hu : Arc.Uniform β E H T δ ν d δ C B₀ ψ)
    (hfreq : FrequencyBox a R β A F H ω γ U c.short c.long)
    (hrel : ∀ n l, l ∈ activeAt n →
      |relative a R (n/4) ω l - localFreq a f g b n l| ≤ err U R a (n/4))
    (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hreg : Regular (signedTable c.m b X hf) I α L (closedBall (β,E) η))
    (hroom : Room X η₀ L₀)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 η₀)
    (h₄ : FourthBound a R α ε c.short)
    (hε : ε ∈ Set.Icc 0 1) (hsmall : H*ε ≤ 1)
    (hmargin : Damping.Arcs.boost H T * (Damping.Arcs.ceiling H * ε) ≤ 1)
    (hy : bound c a R α β U 1 z (signedTable c.m b X hf) D) :
    ∃ (τ : ℕ → ℝ) (Y : Unit → Restore.Run), c.Centers P b hf τ ∧
      c.Passage a R β ω (dragOf β ω γ) 1 (fun _ => T) τ (fun _ => d) (fun _ => ν)
        (fun _ : Unit => z) Y ∧
      (∀ s < c.N, η₀^2/2 ≤ c.margin β z s) ∧
      (runTrace c β ω γ (Y ())).Valid a R A F H T ε U c.short c.long c.out c.N := by
  have hr := hs.physical
  obtain ⟨τ,hτ,hN⟩ := c.selected_nominal hr.apos hc hb hw
  have he (s : ℕ) (hs' : s < c.N) := h.energy_near hs hp s hs'.le
  have hx := h.chart_near hs hp hD hη hreg (signed_nominal hroom hr.apos hf hz c.m) hy
  obtain ⟨Y,hY⟩ := hN.paired (z := fun _ : Unit => z) hfreq hs.charts.fourth hrel
    (fun _ _ => abs_one) hu.energy hw.margin (fun _ _ => hu.radius)
    hs.charts.rate (fun _ => h.equations.agrees) (fun _ => h.small)
    (fun _ => he) (fun _ => hx)
  refine ⟨τ,Y,hτ,hY.toPassage,?_,?_⟩
  · intro s hlt
    obtain ⟨e,i,j,rfl,hj⟩ := c.locate hlt
    obtain ⟨x,v,hi⟩ := hN.inputs hfreq hrel (fun _ _ => abs_one)
      (hτ.lower hc hw.margin hw.radius) hs.charts.rate hs.charts.fourth (e := e) hj
    have hin := hi z h.equations.agrees h.small (he _ hlt) _ (hx e i)
    have hn := Clock.near_input hs.charts.fourth h.equations.agrees h.small β 1 e i
      (signedPath P b hf (c.m.kind e) i.val) hin.near.rate (he _ hlt) (hx e i)
    exact Clock.margin_of_windows hc hroom hr.apos hz hu hn hin.band
  · refine runTrace_valid (hY.launch ()) (hY.stop ()) h.equations.agrees h.small
      h₄ (fun j _ => hfreq.at_node j) (fun j _ => congrFun (hY.time ()) j)
      (fun _ _ => abs_one) (fun s ht => (hY.margin () s ht).le) ?_ hε hsmall hmargin
    intro s hlt
    obtain ⟨e,_,_,_,_⟩ := c.locate hlt
    have h₀ := costFactor_nonneg hr.apos hr.beta hr.coefficient hs.time E
    rw [c.energyAt_eq z hlt.le]
    have hle := (cumulative_fin hr.toSchedule hp h₀ h.initial h.equations.account
      ((h.controls hr).cost_le h.time) ⟨s,Nat.lt_succ_of_le hlt.le⟩).1
    exact (sub_nonneg.mp hle).trans (hb (c.m.kind e)).energy

end Kirchhoff.Unified.Stage.Bootstrap
