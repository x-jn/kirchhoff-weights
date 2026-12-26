module

public import Kirchhoff.Cascade.FarSolve
public import Kirchhoff.Cascade.TrialBandCells

@[expose] public section

set_option linter.concreteInstances false

/-!
# Uniform finite sections on a passive route

The finite input consists of reference sections with transverse windows,
the active linear solve and a local comparison of the individual transfers.
Products over whole bands, the estimates beyond them and the simultaneous
matching of the full trial table are obtained from these inputs.
-/

noncomputable section

namespace Kirchhoff.Cascade.Far

open Trial Parameters Set Filter
open Gluing (Pair)

variable {N J K S : ℕ} {w : ℕ → ℕ} {β E a α κ L U l u m v r D₀ η D : ℝ}
  {Ω : Label → ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ} {d : Data N w Pair}
  {τ time : Table N w Pair → Node N w → ℝ} {e : Node N w → Mode N → Directions.Plane}
  {p : HalfStay.Route}

/-- Comparison on a single step. The sum over the visits to the band
is taken later, uniformly over all truncated itineraries. -/
def CellComparison (β E a κ L U l u m v r D : ℝ) (K J : ℕ) (p : HalfStay.Route)
    (Ω : Label → ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ) (d : Data N w Pair)
    (τ : Table N w Pair → Node N w → ℝ) : Prop :=
  ArcEstimates β E a κ L U u m J Ω ω σ d →
  ∀ time, Flights β E a κ L U l u m v r J Ω ω σ d τ time →
    ∀ x ∈ d.box, ∀ s t : Node N w, Step s t → ∀ i : Mode N, edge s ∈ bands K i.val →
      ‖Directions.ofPairOp (trialTransfer β E ω σ time x (stamp s) i).toContinuousLinearMap -
        BandTransport.cell p w i.val (edge s) (index s)‖ ≤ D * δ κ J (gen s)

/-- Local data on every section at one cut. No agreement of the evolved
states across sections is assumed. -/
def LocalSections [Kirchhoff.Cascade.Growth] (β E a α κ L U l u m v r D₀ η D : ℝ)
    (K J N : ℕ) (w : ℕ → ℕ) (p : HalfStay.Route) (Ω : Label → ℝ)
    {S : ℕ} (h : Frequencies.Admissible S Ω) : Prop :=
  let ω := fun i : Mode N => freq (h.embedding i.val)
  let σ := fun j : ℕ => S * a^j
  ∃ (d : Data N w Pair) (τ : Table N w Pair → Node N w → ℝ)
      (e : Node N w → Mode N → Directions.Plane),
    Calibration β E a α κ U u S J Ω d ∧ Reference β E a l u m v r Ω d τ ∧
    SwitchDirections p e ∧
    ActiveSolve β E a κ L U l u m v r D₀ η K J Ω ω σ d τ e ∧
    CellComparison β E a κ L U l u m v r D K J p Ω ω σ d τ

/-- Shared local constants for a fixed itinerary of signed connections.
In particular the derivative bound `D₀` and row tolerance `η` are fixed
before the initial index and the number of generations. -/
def Sections [Kirchhoff.Cascade.Growth] (β E a α κ L U u : ℝ) (K : ℕ) (p : HalfStay.Route) (Ω : Label → ℝ) : Prop :=
  ∃ l m v r D₀ η D : ℝ, 0 < l ∧ l ≤ u ∧ 0 < m ∧ 0 < v ∧ 0 < r ∧
    0 ≤ D₀ ∧ 0 < η ∧ 0 ≤ D ∧
    ∀ᶠ J : ℕ in atTop, ∀ S : ℕ, Real.exp (4*κ*J) ≤ S →
      ∀ (h : Frequencies.Admissible S Ω) (w : ℕ → ℕ), Waits K J w →
        ∀ N, 0 < N → LocalSections β E a α κ L U l u m v r D₀ η D K J N w p Ω h

/-- The hypotheses of the finite fixed point argument, with the actual
rounded frequencies and stopping times. -/
def TrialMaps [Kirchhoff.Cascade.Growth] (β E a α l u : ℝ) (J N : ℕ) (w : ℕ → ℕ) {Ω : Label → ℝ}
    {S : ℕ} (h : Frequencies.Admissible S Ω) : Prop :=
  let ω := fun i : Mode N => freq (h.embedding i.val)
  let σ := fun j : ℕ => S * a^j
  ∃ (d : Data N w Pair) (time : Table N w Pair → Node N w → ℝ)
      (c : Table N w Pair → Table N w Pair),
    d.box.Nonempty ∧ d.R = R α J ∧
    (∀ s t, Step s t → ContinuousOn (fun x => time x s) d.box) ∧ ContinuousOn c d.box ∧
    (∀ x ∈ d.box, ActiveBounds d (c x)) ∧
    (∀ x ∈ d.box, PropagationBounds d (c x) (trialTransfer β E ω σ time x)) ∧
    (∀ x ∈ d.box, ∀ s t, Step s t → StepControl β E l u ω σ x (c x) s t (time x s))

/-- A bound on the normalized products yields the full trial map at every
finite cut. The tolerance for the individual products is independent of
the cut, the choice of scale and the trial table. -/
theorem Width.solve_sections [Kirchhoff.Cascade.Growth] [Speed a] (h : Width β E a α κ L U u K)
    (hβ : 0 < β) (hE : 0 ≤ E) (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ)
    (hk : κ = Real.log a / 3) (hL : 0 < L) (hU : 0 < U)
    (hΩ : ∀ i, L * a ^ i.1 ≤ Ω i ∧ Ω i ≤ U * a ^ i.1)
    (hp : PassiveRoute.Prepared p K) (hs : Sections β E a α κ L U u K p Ω)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 2) :
    ∃ ξ l : ℝ, 0 < ξ ∧ 0 < l ∧ l ≤ u ∧
      ∀ᶠ J : ℕ in atTop, ∀ S : ℕ, Real.exp (4*κ*J) ≤ S →
        ∀ (hS : Frequencies.Admissible S Ω) (w : ℕ → ℕ), Waits K J w → ∀ B,
        BandEstimates p.model p.transfer p.multiplier K w c B ξ →
        ∀ N, 0 < N → TrialMaps β E a α l u J N w hS := by
  obtain ⟨l,m,v,r,D₀,η,D,hl,hlu,hm,hv,hr,hD₀,hη,hD,hlocal⟩ := hs
  have hu := hl.trans_le hlu
  obtain ⟨M,hM,htol⟩ := uniform_trial_cost h.positive hp.returns hp.finite hc hc'
  obtain ⟨ξ,hξ,hcost⟩ := htol η hη
  refine ⟨ξ,l,hξ,hl,hlu,?_⟩
  filter_upwards [hlocal, h.uniform (TrialArc.jumpFactor β E D₀)
    (TrialArc.jumpFactor_nonneg β hE hD₀) M hM,
    eventually_flights ha hα hκ hk hβ hE hL hU hl.le hu hm hv hr,
    eventually_cellError p K hκ (by rw [hk,Speed.slope_eq (a := a)]) hξ hD] with J hj hwidth hflight hcell S hs hS w hw B hband N hN
  obtain ⟨d,τ,e,hd,href,he,hsolve,hcompare⟩ := hj S hs hS w hw N hN
  have hsetup := hd.setup hS hΩ hw
  obtain ⟨hb,time,ht,hf⟩ := hflight hs hsetup hd.constant.le href
  obtain ⟨c,hcont,hout⟩ := hsolve.exists_trialBounds
    (show 0 ≤ d.α by rw [hd.alpha]; exact hα.le) hκ.le hd.delta hl.le hv he.1 hb ht hf
    (M := M) (fun x hx => hcost hband he (hcell hw (hcompare hb time hf x hx)))
  exact ⟨d,time,c,hsetup.nonempty (zero_lt_one.trans ha) hu, hd.radii, ht, hcont,
    fun x hx => (hout x hx).active, fun x hx => hwidth.propagationBounds hsetup hl.le hx (hout x hx),
    fun x hx => (hout x hx).step⟩

end Kirchhoff.Cascade.Far
