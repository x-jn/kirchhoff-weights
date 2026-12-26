module

public import Unified.SelectModel
public import Unified.SelectSetup
public import Unified.SelectStamp
public import Unified.ForecastReadings
public import Weights.FactorsOperators

@[expose] public section

/-!
# The coefficient and frequency of each newly appended step

The selector uses the undamped equation on a continued cut. The
forecast supplies its parameter at the current source. Restricting
the forecast to old modes gives exactly the same parameter as the
enlarged passive set. The choice is compatible with the signed node
coordinates, including the change of units at the next middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors Weights.CutReference
open Weights.Coupled Weights.Phase Set Metric Modal.Mark
open Forecast (Parameter Orbit State)

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J L Y : ℝ} {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M n j : ℕ} [NeZero p] {z : Param p}
    {Q : Set Parameter} {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ}
    {U : Label → ℕ → Op} {A A' : Parameter → Orbit Label} {t : State Label}

def candidateStart (a R β : ℝ) (w : Label → ℝ) (γ : ℝ → ℝ) (K M : ℕ)
    (A A' : Parameter → Orbit Label) (t : State Label) : Forecast.Start :=
  ⟨Forecast.edge a R β w γ K M,Forecast.inClock a M M A,Forecast.inClock a M (M+1) A',t⟩

theorem source_parameter :
    let g := candidateStart a R β w γ K M A A' t
    Forecast.parameter (Stage.Restore.passive (M+1) M) β (g.state n j) =
      readings a R β w γ K M A A' t n j := by
  intro g
  exact g.param_eq (K := K) (M := M) rfl n j

def connectionPeriod (X : Four m P) (w : Label → ℝ) (R : ℝ) (M : ℕ)
    (u : Parameter) (k : ℤ) : Weights.Old.Period :=
  let r := Fin.ofNat 4 M
  let p := (u,physicalRates w R a M)
  Weights.Old.cutPeriod (P r).b (Cut.tag k) (p,(X r).x p k)

theorem Setup.native {u : Parameter}
    (h : Setup X K z b θ μ δ ν α D Z R 𝒱 S H B F W J L Y q Q ρ τ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D) (hu : ‖u-(β,E)‖ ≤ ν) (M : ℕ) :
    let r := Fin.ofNat 4 M
    let p := (u,physicalRates w R a M)
    (P r).b.Orbit p ((X r).x p) := by
  intro r p
  have hp : u ∈ closedBall (β,E) ρ :=
    mem_closedBall.mpr ((dist_eq_norm _ _).le.trans (hu.trans h.near))
  have he : p = input a f g r (u,actualQuad a f g w R M) :=
    Prod.ext rfl (rates_eq h.ready.ready.clock.apos h.fpos h.ordered
      h.ready.ready.clock.rpos w M)
  have hm : p ∈ closedBall ((β,E),nominalRates a f g r) (X r).d := by
    rw [he]
    exact closedBall_subset_closedBall (half_le_self (X r).radius.le)
      (h.room.inside r u hp _ (h.quad w hw M))
  exact ((X r).continued _ hm).toOrbit

theorem Setup.step_period
    (h : Setup X K z b θ μ δ ν α D Z R 𝒱 S H B F W J L Y q Q ρ τ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hm : Forecast.Model a R α β E W (J*L) ν 𝒱 S H w γ K (width K) M Q A A' t)
    (hn : n ∈ window S H K M) (U : Label → ℕ → Op) (e : ℕ → ℕ)
    (i : Label) (hj : j ≤ n+1+minimum S H (M+1)) :
    let v := readings a R β w γ K M A A' t
    let s := middle S H e M
    transfers X (factors z) w R M s U v n i (s+j) =
      ofPairOp ((connectionPeriod X w R M (v n j) ((j:ℤ)-n)).U
        (w i / Damping.Waits.freq R a (M/4))) := by
  intro v s
  have hv : ‖v n j - (β,E)‖ ≤ ν := hm.2.2.2.1.paths.near n hn j hj
  have ho := h.native hw hv M
  rw [transfers_after]
  simp only [fill,suffix,Nat.add_sub_cancel_left]
  exact matrixStep_period ho _ _

variable {σ : Type} {c : Stage.Restore.Clock σ p (M+1)}
    {r : HalfStay.Route} {η level : ℝ}

/-- The entire retained array uses one and the same cut period at
each signed position. The endpoint value of the extended array is
only a continuation and is never needed as an old step. -/
theorem Setup.signed_period
    (h : Setup X K z b θ μ δ ν α D Z R 𝒱 c.short c.long B F W J L Y q Q ρ τ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hm : Forecast.Model a R α β E W (J*L) ν 𝒱 c.short c.long w γ K (width K) M Q A A' t)
    (hs : Selected r c.short c.long e K M U
      (transfers X (factors z) w R M (middle c.short c.long e M) U
        (readings a R β w γ K M A A' t)) η level n)
    (hc : c.out = Weights.Phase.outgoing c.short c.long (schedule c.short c.long e M n))
    (i : Label) (d : c.Time (Fin.last M)) :
    let v := readings a R β w γ K M A A' t
    let s := middle c.short c.long e M
    let g := candidateStart a R β w γ K M A A' t
    let u := Forecast.parameter (Stage.Restore.passive (M+1) M) β
      (g.state n (d.val+(n:ℤ)).toNat)
    transfers X (factors z) w R M s U v n i (c.stamp (Fin.last M) d) =
      ofPairOp ((connectionPeriod X w R M u d.val).U
        (w i / Damping.Waits.freq R a (M/4))) := by
  intro v s g u
  obtain ⟨he,hj,ht⟩ := hs.stamp hc d
  have hu : u = v n (d.val+(n:ℤ)).toNat := source_parameter
  have hstep := h.step_period hw hm hs.mem U e i ht
  rw [he,hu]
  rw [hj] at hstep
  exact hstep

end Kirchhoff.Unified.Select
