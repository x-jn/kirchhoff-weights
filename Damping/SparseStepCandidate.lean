module

public import Damping.SparseCandidate
public import Damping.SparseProtected

@[expose] public section

/-!
# Closeness to a signed proposal and preservation of all protected tests

The candidate and the physical trial use the same integer on the last
edge. The older comparisons refer to the actual previous array.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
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

open Kirchhoff.Weights.Old (Period)
open Kirchhoff.Gevrey.Averaging (Admissible)
open Damping.Arcs (Control stiffness)

variable {ι : Type*} {sign T t₀ w m : ℕ → ℝ} {y : ι → c.Path}
    {runs : ι → Run} {H C : ℝ}

theorem steps_of_candidates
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
    (hpass : c.Passage a R β ω drag₀ sign T t₀ w m y runs)
    (hN : 1 ≤ N) (hH : H ≤ N) (hZ : stepCost a N G₀ (q.C * q.F) C K ≤ Z₁)
    (hold : ∀ t, Bootstrap.OldTransfers a R (μ/4) β L₁ J₁ E₁ U c.short c.long updated
      K M ω (fun i => γ (ω i)) (runs t).D D' U₀ (c.reduced a R β ω drag₀ (runs t)))
    (hnew : ∀ t, ∀ i l : c.Time (Fin.last M), l.val = i.val+1 →
      let j := c.stamp (Fin.last M) i
      let u := Clock.forecast (c := c) β samples₀ (Fin.last M) i
      let p₀ := connectionPeriod X ω R M u i.val
      Control H ((runs t).T j) (stiffness (support (M+1)) β ((runs t).x j)) ∧
      Admissible N ((runs t).D j) ∧ Period.Valid N p₀ ∧
      Period.Close p₀ (Transfer.physical (stiffness (support (M+1)) β ((runs t).x j))
        ((runs t).D j)) (C * c.trialWeight a R (μ/4) U K j)) :
    ∀ t, StepClose a R (μ/4) U c.short c.long updated K M (prop₀ k)
        (c.reduced a R β ω drag₀ (runs t)) Z₁ ∧
      PreparedBands route₀ c.short c.long updated K (M+1)
        (c.reduced a R β ω drag₀ (runs t)) q.B q.c τ μ := by
  refine bands_of_steps hpass h.setup.ready.ready.clock hprot ?_ hZ hB hC
  intro t
  refine signed_step_close h hw hmodel hs he.symm (hpass.launch t) (hpass.stop t)
    (fun _ => rfl) hB₂ hF₂ hShear hmom hgain q.hF hN hH (hold t) ?_
  intro i l hi
  dsimp only
  rw [candidate_at_last X A₁ A₂ v₀ W₁ loss (hs.centers he.symm).1 i]
  exact hnew t i l hi

end Damping.Sparse

