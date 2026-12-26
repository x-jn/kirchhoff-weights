module

public import Damping.SparseStepCandidate
public import Damping.SparseNewEdge

@[expose] public section

/-!
# All unsolved comparison points against one protected proposal

No new numerical choices depend on the stage, factor vector or sign
profile. The cost of the new period comparison is fixed before K.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four)
open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Select (Levels Known Selected transfers readings candidateStart connectionPeriod)
open Kirchhoff.Unified.Forecast (Parameter Orbit State)
open Kirchhoff.Weights.Coupled (Param factors)
open Metric

variable {p M K k : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E R μ τ G₀ N : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {A₁ A₂ : Parameter → Orbit Label} {v₀ : State Label}
    {W₁ : Label → ℕ → Directions.Pair} {loss : ℕ → ℝ}
    {z : Param p} {b : Levels} {q : Passive.Constants} {U : ℕ → ℝ}
    {e : ℕ → ℕ} {U₀ : Label → ℕ → Directions.Op} {D' : ℕ → ℝ}
    {D₀ L₁ J₁ E₁ ρ τ₁ Z₁ ξ δ₁ B₂ F₂ W₂ J₂ Y₂ : ℝ}

local notation "prop₀" => transfers X (factors z) ω R M (middle c.short c.long e M) U₀
  (readings a R β ω γ K M A₁ A₂ v₀)
local notation "updated" => schedule c.short c.long e M k
local notation "route₀" => itinerary P (factors z)
local notation "fees" => b.charges a R (μ/4) U c.short c.long K Z₁
local notation "samples₀" => Forecast.Start.samples c (candidateStart a R β ω γ K M A₁ A₂ v₀) W₁ E loss
local notation "drag₀" => (fun i => Real.sqrt β * γ (ω i))

open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Unified.Stage.Bootstrap
open Damping.Transfer.Modal (Calibrated Tiny)

variable {W : ℕ} {δ A L C T J Y₁ ν D Λ κₜ H₀ B₀ κ G d F ε r m B₁ : ℝ}
    {frame : ∀ j, (P j).b.frame = CutFrame.frame j} {t₀ : ℕ → ℝ}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₀" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀

theorem steps_of_system
    (h : Known X K z b τ μ δ₁ ξ (μ/4) D₀ Z₁ R U c.short c.long B₂ F₂ W₂ J₂ Y₂ q ρ τ₁ γ)
    (hw : ∀ i, |ω i - R * Ω a f g (factors z) i| ≤ D₀)
    (hmodel : Forecast.Model a R (μ/4) β E W₂ (J₂*J₂) ξ U c.short c.long ω γ K (width K) M
      (closedBall (β,E) ρ) A₁ A₂ v₀)
    (hs : Selected route₀ c.short c.long e K M U₀ prop₀ b.η (reserve b.η fees M) k)
    (hprot : Protected route₀ a R (μ/4) U c.short c.long e K M k U₀ (prop₀ k) b.η fees
      b.C b.q δ₁ b.A b.G b.c τ μ Z₁)
    (he : outgoing c.short c.long updated = c.out)
    (hB₂ : B₂ ≤ G₀) (hF₂ : F₂ ≤ G₀) (hShear : (G₀ * total a R U c.long)^2 ≤ (2*1)⁻¹)
    (hmom : Loss.Moments a R (μ/4) L₁ c.short)
    (hgain : Passive.Gains a L₁ q.F q.C J₁ E₁ K)
    (hB : b.G ≤ q.B) (hC : q.c ≤ b.c)
    (hZ : stepCost a N G₀ (q.C * q.F)
      (periodCost J Y₁ (coarse a μ H₀ D q.J L) (energyCap a H₀ μ + 1)) K ≤ Z₁)
    (hdata : TrialData X (factors z) frame R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (htag : c.tag = tags (signs P)) (hcal : Calibrated X δ L G T J)
    (hc : Transfer.Constants G T (G⁻¹*δ/2) J Y₁ N) (hN : N⁻¹ ≤ δ)
    (hcap : VisitCap X δ N) (hz : ∀ j, Profile.factors (factors z) j ∈ closedBall 1 δ)
    (hρ : ρ ≤ δ)
    (hν : ν ≤ r) (hr : r ≤ δ) (hd : J * r ≤ d/4)
    (htiny : Tiny G T J (G⁻¹*δ/2) δ d κₜ)
    (ho : ∀ l, |ω l - R * Ω a f g (factors z) l| ≤ J)
    (hf : FrequencyBox a R β A F G ω γ U c.short c.long)
    (h₄ : FourthBound a R (μ/4) ε c.short)
    (hε : ε ∈ Set.Icc 0 1) (hsmall : G*ε ≤ 1)
    (hmargin : Arcs.boost G T * (Arcs.ceiling G * ε) ≤ 1)
    (hp : Allowed c.short c.long W c.out)
    (h0 : c.BoxModel a R (μ/4) β B₁ D U K box₀ samples₀ (signedTable c.m (factors z) X frame)
      (closedBall (β,E) ν))
    (hin : ∀ i j, Clock.forecast (c := c) β samples₀ i j ∈ closedBall (β,E) (ν/2))
    (hdrift : EdgeDrift (Clock.forecast (c := c) β samples₀)
      (pureWeight c.m a R U c.short c.long c.out) Λ)
    (hcenter : c.Centers P (factors z) frame t₀)
    {runs : (box₀).box → Run}
    (hpass : c.Passage a R β ω (fun i => Real.sqrt β * γ (ω i))
      1 (fun _ => T) t₀ (fun _ => d) (fun _ => m) (fun t : (box₀).box => t.val) runs)
    (hE : ∀ j, (box₀).E₀ j + (box₀).energyRad j ≤ G)
    (hm : ∀ t : (box₀).box, ∀ s ≤ c.N, δ^2/2 ≤ c.margin β t.val s)
    (hold : ∀ t, Bootstrap.OldTransfers a R (μ/4) β L₁ J₁ E₁ U c.short c.long updated
      K M ω (fun i => γ (ω i)) (runs t).D D' U₀ (c.reduced a R β ω drag₀ (runs t))) :
    ∀ t, StepClose a R (μ/4) U c.short c.long updated K M (prop₀ k)
        (c.reduced a R β ω drag₀ (runs t)) Z₁ ∧
      PreparedBands route₀ c.short c.long updated K (M+1)
        (c.reduced a R β ω drag₀ (runs t)) q.B q.c τ μ := by
  have hnew := last_of_system (c := c) (x := samples₀) (Y := Y) (Z := Z) (E₀ := E₀)
    hdata htag hcal hc hN hcap hz h.setup.fpos h.setup.ordered
    (closedBall_subset_closedBall hρ (h.setup.quad ω hw M)) hν hr hd htiny ho
    hf h₄ hε hsmall hmargin hp h0 hin hdrift hcenter hpass hE hm
  exact steps_of_candidates (W₁ := W₁) (loss := loss) h hw hmodel hs hprot he hB₂ hF₂ hShear
    hmom hgain hB hC hpass hc.large hc.bound hZ hold hnew

end Damping.Sparse

