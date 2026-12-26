module

public import Unified.BootstrapOrbitBudget
public import Unified.BootstrapOrbitLaunch
public import Unified.BootstrapOrbitPeriods
public import Damping.TransferConnections

@[expose] public section

/-!
# Recovery of the actual comparison periods from a coarse bound

The auxiliary extension of every arc provides the calibrated signed
guide. Its comparison period uses the actual frequencies of the
selected modes. The estimate is transferred back through the common
stop, so all phase tests refer to the original orbit.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Restore Metric Weights.CutReference Damping.Sparse Damping.Transfer.Modal

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E R α A F H T d ν D δ D₀ μ J ξ C B₀ ψ ρ L η Δ G σ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ v, (P v).b.frame = CutFrame.frame v}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {z : c.Path} {r : Restore.Run}
    {e₀ : ℕ → ℕ} {v : OrbitBudget a β E A H T δ d J ρ η}

theorem Dynamics.stopped_periods
    (h : Dynamics c a R α β E A T U ω (dragOf β ω γ) 1 z r)
    (hs : v.Large R α ψ L D Δ G σ K W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hb : ∀ k : EdgeTypes.K p Bool, Ideal.Bounds (base β E a f g b k) H ξ)
    (hw : Ideal.Aperture D₀ H T δ d ν ξ)
    (hu : Arc.Uniform β E H T δ ν d δ C B₀ ψ)
    (hfreq : FrequencyBox a R β A F H ω γ U c.short c.long)
    (hrel : ∀ j i, i ∈ activeAt j → |relative a R (j/4) ω i - localFreq a f g b j i| ≤
      Damping.Waits.err U R a (j/4))
    (hD : 0 ≤ D)
    (hreg : Regular (signedTable c.m b X hf) I α L (closedBall (β,E) v.η))
    (hext : ExternalSize (signedTable c.m b X hf) I ρ L (closedBall (β,E) v.η))
    (hcal : Calibrated X ρ L H T J)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 ρ)
    (hf₀ : 0 < f) (hfg : f < g)
    (ho : ∀ i, |ω i - R * Ω a f g b i| ≤ J)
    (hq : ∀ j, Select.actualQuad a f g ω R j ∈ closedBall (1 : Profile.Quad) ρ)
    (hclock : c.out = Weights.Phase.outgoing c.short c.long e₀)
    (hg : OnGate c P b hf d r)
    (hy : bound c a R α β U 1 z (signedTable c.m b X hf) D) :
    Select.StoppedPeriods X c ω R U e₀ r (Damping.Arcs.ceiling (control a β E A)) v.N
      (v.cost D) η := by
  obtain ⟨τ,Y,hτ,hpass,hm,hv⟩ := h.passage_of_bound hs.opens hp hc hb hw hu hfreq hrel
    hD v.room.le hreg hcal.room hz hs.fourth ⟨v.fourth.le,v.unit⟩ v.small v.margin hy
  obtain ⟨s,hz',hsteps,hdev⟩ := h.sample_steps hs.opens hp hs.ready hs.calm hcal hz
    v.room.le v.one v.inside v.gate v.tiny ho hD hext hτ hpass hm hv hy
  refine h.periods (C := J^2+v.F*(D+2)) hs.opens hp hc hw.margin hw.radius hg hτ hpass
    hclock v.near v.lower v.modal.stop ?_
  intro e i j hj
  rw [← hz']
  exact s.connection hcal hz (closedBall_subset_closedBall v.inside) hf₀ hfg ho hq
    hsteps hv hdev v.modal v.floor le_rfl e hj

end Kirchhoff.Unified.Stage.Bootstrap
