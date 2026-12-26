module

public import Unified.PacketArcSelected
public import Unified.PacketArcSource
public import Unified.PacketArcOld

@[expose] public section

/-!
# Active rows in the signed-cut coordinates

Both comparisons use the actual report of the stopped packet trial.
Only an active slot which is retained under the physical labelling
is compared by its two-dimensional transfer.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Set MeasureTheory Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Cascade.MarkTemplates Cascade.UniformInverse Weights.Inverse Arc
open Weights.Cluster (Band Packets tolerance energyFactor reading)
open scoped Classical

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E δ D μ H d ξ R : ℝ} {B : Fin 4 → Return}
    {y : Key → Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y T₀}
    {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {τ : ℕ → ℝ} {e : Fin M} {i j : c.Time e}
    {D₀ : support M → Weights.Cluster.Param} {r : support M → ℝ}
    {ν : ∀ k, Measure (Band (D₀ k) (r k))} [∀ k, IsProbabilityMeasure (ν k)]
    {sys : c.PacketSystem D₀ r ν} {z : c.Path} {κ : ℕ → Packets D₀ r → ℝ}
    {α W ε K : ℝ}

local notation "n₀" => c.stamp e i
local notation "β₀" => (β,E)
local notation "s₀" => UniformInverse.Profile.weight α (Wiring.external I (c.m.kind e)) i.val
local notation "z₀" => signedPath P b hf (c.m.kind e) i.val

theorem old_row
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ) (hsrc : Sources P b hf R) (hτ : c.Centers P b hf τ)
    (hj : j.val = i.val+1) (hz : c.Matches z)
    (hθ : sys.θ n₀ = 1) (hσ : sys.θ (n₀+1) = 1)
    (h : sys.faceAt z κ e i j (Damping.Arcs.ceiling H) (τ n₀) d ξ)
    {x X : Space (c.Axis e)} {ρ d' : Label → ℝ} {Λ D' : ℝ}
    (hx : ‖x-z₀‖ ≤ R) (hy : ‖z.1 e i-z₀‖ ≤ R)
    (v : c.signedFlight a f g b e i j H sys.T (τ n₀) d (sys.θ (n₀+1)) ξ (sys.θ n₀)
      β₀ (z.1 e i))
    (w : c.signedFlight a f g b e i j H sys.T (τ n₀) d (sys.θ (n₀+1)) ξ (sys.θ n₀)
      β₀ x)
    (u u₀ : StoppedSignal (activeAt e.val) (Damping.Arcs.ceiling H) sys.T (τ n₀) d
      (sys.θ (n₀+1)) ξ (c.inputAxis e j) ρ d')

    (mixed : StoppedSignal.FourSignals u u₀ v.signal w.signal ε D')
    (close : h.signal.Close u Λ)
    (hs : StoppedSignal.signalLimit (Damping.Arcs.ceiling H) sys.T ξ * ε ≤ ξ/2)
    (hm : StoppedSignal.signalRate (Damping.Arcs.ceiling H) sys.T ξ * ε * D' ≤ K * ‖z.1 e i - x‖)
    (he : StoppedSignal.operatorFactor (Damping.Arcs.ceiling H) sys.T *
      (StoppedSignal.alignFactor (Damping.Arcs.ceiling H) sys.T ξ * ε) ≤ K)
    (hb : StoppedSignal.outputFactor (Damping.Arcs.ceiling H) sys.T * Λ ≤ W)
    (hi : u₀.receives (c.retainActive e i) x) (hi' : u.receives (c.retainActive e i) (z.1 e i))
    (hX : X = u₀.reads (c.retainActive e j)) :
    let k := c.m.kind e
    let v₀ := activeParameter a f g b k β₀
    let cut := signedCut P k
    ∃ (F : Space (c.Axis e) → Space (c.Axis e)) (r : ℝ), r ≤ K ∧ F x = X ∧
      OutputComparison s₀ (z.1 e i) (c.report (sys.response z κ) e i) (F (z.1 e i)) W ∧
      Mixed (cut.F v₀ i.val)
        (fun l => rowTransfer cut (CutFrame.axis (EdgeTypes.phase k)) (Cut.tag i.val) l v₀)
        s₀ F x (z.1 e i) r := by
  have hr := (norm_nonneg _).trans hx
  have hq : dist β₀ β₀ ≤ R := by simpa using hr
  obtain ⟨hv,hv'⟩ := selected_signal ha hc hδ hd hsrc hτ hj hq hy v hθ hσ α
  obtain ⟨hw,hw'⟩ := selected_signal ha hc hδ hd hsrc hτ hj hq hx w hθ hσ α
  exact mixed.old close hs hm he hb hi hi' (sys.face_receives z κ hz e hj h)
    (c.slots α e hj).same hX (sys.face_report z κ e hj h) hw hv hw' hv'

variable {X : Type*} [TopologicalSpace X] {path : X → c.Path}
    {stop : X → ℕ → Packets D₀ r → ℝ}
    {L : ℕ → support M → ℝ} {J C δ' : ℝ}



set_option maxHeartbeats 420000 in
theorem Trials.new_row
    (q : sys.Trials path stop L H J C)
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ) (hsrc : Sources P b hf R) (hτ : c.Centers P b hf τ)
    (t : X) (hj : j.val = i.val+1) (hz : c.Matches (path t))
    (hθ : sys.θ n₀ = 1) (hσ : sys.θ (n₀+1) = 1)
    (h : sys.faceAt (path t) (stop t) e i j (Damping.Arcs.ceiling H) (τ n₀) d ξ)
    (hq : dist (sys.sourceParams (path t) (stop t) e i) β₀ ≤ R) (hy : ‖(path t).1 e i - z₀‖ ≤ R)
    (v : c.signedFlight a f g b e i j H sys.T (τ n₀) d (sys.θ (n₀+1)) ξ (sys.θ n₀)
      (sys.sourceParams (path t) (stop t) e i) ((path t).1 e i))
    (hr : δ'^2 + energyFactor sys.β H * (∑ j, tolerance (r j)) ≤ c.margin sys.β (path t) n₀)
    (ht : tolerance (r (c.marked sys.start n₀)) ≤ δ')
    (hρ : ∀ k ∈ activeAt e.val, |sys.labelRate n₀ k - localFreq a f g b e.val k| ≤ ε)
    (hd' : ∀ k ∈ activeAt e.val, sys.labelDrag n₀ k ≤ ε)
    (hv : ∀ s ∈ Icc 0 sys.T, |(reading ν (packetActive e) sys.β
      (sys.arc (path t) (stop t) n₀ s)).1 - ((sys.sourceParams (path t) (stop t) e i)).1| ≤ ε)
    (hB : StoppedSignal.outputFactor (Damping.Arcs.ceiling H) sys.T *
      (StoppedSignal.alignFactor (Damping.Arcs.ceiling H) sys.T ξ * ε) ≤ W) :
    let k := c.m.kind e
    let v₀ := activeParameter a f g b k (sys.sourceParams (path t) (stop t) e i)
    OutputComparison s₀ ((path t).1 e i) (c.report (sys.response (path t) (stop t)) e i)
      (((signedCut P k).F v₀ i.val) ((path t).1 e i)) W := by
  obtain ⟨hread,_⟩ := selected_signal ha hc hδ hd hsrc hτ hj hq hy v hθ hσ α
  dsimp only
  rw [hread]
  exact q.measured_output (η := localFreq a f g b e.val) (Q := sys.sourceParams (path t) (stop t) e i)
    t hz α e hj h v rfl hr ht hρ hd' hv hB

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
