module

public import Unified.BootstrapFrozen
public import Unified.BootstrapPhysical
public import Unified.InverseIdealOutput
public import Unified.RestoreSlices
public import Unified.Trial

@[expose] public section

/-!
# The actual signed cut at the frozen trial parameter

The zero-initialized low velocity in the chart is restored with the
same offset and active energy as the physical shot. The identified
arrival is consequently a value of the desired signed cut.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.UniformInverse Cascade.EdgeTypes Cascade.EdgeSampling
open Cascade.Factors Cascade.MarkTemplates Weights.Inverse Damping.Arcs
open Damping.Waits (err nodeGen_of_edge)

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E δ₀ D μ H T d ν R ρ S S' C B₀ α : ℝ} {B : Fin 4 → Return}
    {y₀ : Key → Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y₀ T₀}
    {b : Values p} {hf : ∀ u, (P u).b.frame = CutFrame.frame u}
    {τ U : ℕ → ℝ} {ω δ : Label → ℝ} {y w Y V : Label → ℝ → ℝ}
    {e : Fin M} {i j : c.Time e} {z : c.Path} {r : Run}

theorem frozen_output
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ₀ D μ b hf)
    (hδ : 0 < δ₀) (hd : d ≤ δ₀) (hsrc : Sources P b hf ρ) (hτ : c.Centers P b hf τ)
    (hj : j.val = i.val+1)
    (hq : dist (c.parameters β 1 z e i) (β,E) ≤ ρ)
    (hz : ‖z.1 e i - signedPath P b hf (c.m.kind e) i.val‖ ≤ ρ)
    (hl : c.Launched a R β ω δ 1 z r)
    (hs : c.TrialStep a R β E H T d ν C ω δ (localFreq a f g b) U 1 τ z e i j (z.1 e i)
      (r.x (c.stamp e i)) (r.v (c.stamp e i)) y w Y V (r.D (c.stamp e i)) S S')
    (hcost : stepCost H T ν ≤ B₀) (α : ℝ) :
    let k := c.m.kind e
    OutputComparison (Profile.weight α (Wiring.external I k) i.val)
      (z.1 e i) (c.activeOut r e i)
      ((signedCut P k).F (activeParameter a f g b k (c.parameters β 1 z e i)) i.val (z.1 e i))
      (radius a R U c.short c.long c.out (c.stamp e i) * B₀) := by
  intro k
  have hp := c.parameter_eq_of_pairs (β := β) (ε := 1) (z := z)
    e i rfl (hl _ (c.source_lt e hj)).2
  rw [← passive_union e] at hp
  rw [hp] at hq
  have hi := hs.initial
  have he := selected_readings ha hc hδ hd hsrc hτ hj hq hz hs.frozen.ideal hi hs.frozen.refHit α
  rw [c.read_output r e hj,hp,radius,
    nodeGen_of_edge _ _ _ (c.stamp_mem e i).1 (c.stamp_lt hj)]
  exact (c.slots α e hj).compare_frozen hs.stopped.toStartAt hs.frozen he.2.1 hcost

end Kirchhoff.Unified.Stage.Restore.Clock
