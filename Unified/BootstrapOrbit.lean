module

public import Unified.BootstrapOrbitScale
public import Unified.BootstrapOrbitAgree
public import Unified.BootstrapOutput
public import Unified.RestoreLaunch

@[expose] public section

/-!
# Physical defects for a single finite orbit

The orbit need only have stopped on the designated windows. The
comparison trajectories are constructed anew from its actual data.
The input parameter and the input active coordinate are each estimated
against the original signed cut before the frozen map is evaluated.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Restore Metric Damping.Sparse
open Damping.Transfer.Modal (relative)
open Damping.Waits (err)

variable {p M W : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E R α μ A F H T d ν D δ D₀ ξ C B₀ ψ η L ρ : ℝ}
    {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {P : CutAssembly.System a f g β E y T₀}
    {b : Values p} {hf : ∀ v, (P v).b.frame = CutFrame.frame v}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {z : c.Path}
    {r : Restore.Run} {P₀ : Reference c.m S (ℝ × ℝ)}

/-- The endpoint is in the original cut window. -/
def OnGate (c : Clock Bool p M) (P : CutAssembly.System a f g β E y T₀)
    (b : Values p) (hf : ∀ v, (P v).b.frame = CutFrame.frame v) (d : ℝ)
    (r : Restore.Run) : Prop :=
  ∃ τ, c.Centers P b hf τ ∧ ∀ s < c.N, r.D s ∈ Set.Icc (τ s-d) (τ s+d)

theorem OnGate.at_centers (h : OnGate c P b hf d r)
    {τ : ℕ → ℝ} (hτ : c.Centers P b hf τ) (s : ℕ) (hs : s < c.N) :
    r.D s ∈ Set.Icc (τ s-d) (τ s+d) := by
  obtain ⟨τ',hτ',hg⟩ := h
  obtain ⟨e,i,j,rfl,hj⟩ := c.locate hs
  rw [(hτ e i j hj).trans (hτ' e i j hj).symm]
  exact hg _ hs

theorem Dynamics.defect
    (h : Dynamics c a R α β E A T U ω (dragOf β ω γ) 1 z r)
    (hs : OrbitScale a R α β E A T η ψ L D W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hb : ∀ k : K p Bool, Ideal.Bounds (base β E a f g b k) H ξ)
    (hw : Ideal.Aperture D₀ H T δ d ν ξ)
    (hsrc : Clock.Sources P b hf ρ)
    (hu : Arc.Uniform β E H T δ ν d δ C B₀ ψ)
    (hψ : (β+3)*ψ ≤ ρ)
    (hfreq : FrequencyBox a R β A F H ω γ U c.short c.long)
    (hrel : ∀ n l, l ∈ activeAt n →
      |relative a R (n/4) ω l - localFreq a f g b n l| ≤ err U R a (n/4))
    (hg : OnGate c P b hf d r)
    (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hreg : Regular P₀ I α L (closedBall (β,E) η))
    (hn : ∀ e i, P₀ e i (β,E) = signedPath P b hf (c.m.kind e) i.val)
    (hy : bound c a R α β U 1 z P₀ D) :
    Defect c a R α β f g B₀ b (signedCut P) U 1 z r := by
  have hr := hs.physical
  obtain ⟨τ,hτ,hN⟩ := c.selected_nominal hr.apos hc hb hw
  have he (s : ℕ) (hs' : s < c.N) := h.energy_near hs hp s hs'.le
  have hx := h.chart_near hs hp hD hη hreg hn hy
  obtain ⟨Y,hY⟩ := hN.paired (z := fun _ : Unit => z) hfreq hs.charts.fourth hrel
    (fun _ _ => abs_one) hu.energy hw.margin (fun _ _ => hu.radius)
    hs.charts.rate (fun _ => h.equations.agrees) (fun _ => h.small)
    (fun _ => he) (fun _ => hx)
  have hρ : ψ ≤ ρ :=
    (le_mul_of_one_le_left hs.radius.le (by linarith only [hr.beta] : 1 ≤ β+3)).trans hψ
  intro e i j hj
  have hq := mem_closedBall.mp ((h.estimates hr hp).2.1 e i)
  have hq' := (le_min_iff.mp hq).2.trans ((openingGap_bound hs.radius hs.regular).1.trans
    (show ψ/4 ≤ ψ by linarith only [hs.radius]))
  obtain ⟨x,v,hi⟩ := hN.inputs hfreq hrel (fun _ _ => abs_one)
    (hτ.lower hc hw.margin hw.radius) hs.charts.rate hs.charts.fourth (e := e) hj
  have hin := hi z h.equations.agrees h.small (he _ (c.source_lt e hj)) _ (hx e i)
  obtain ⟨y,w,X,V,S,S',hstep⟩ := hY.step hu () h.equations.agrees hj hin
  rw [h.same_output hr.apos hr.rpos hr.beta (hg.at_centers hτ) hY.toPassage e hj]
  exact Clock.frozen_output hr.apos hc hw.margin hw.radius hsrc hτ hj
    (hq'.trans hρ) ((hx e i).trans hρ) (hY.launch ()) hstep hu.bound.frozen α

end Kirchhoff.Unified.Stage.Bootstrap
