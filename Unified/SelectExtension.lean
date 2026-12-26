module

public import Unified.SelectClock
public import Unified.SelectPrefix
public import Unified.ForecastRestored

@[expose] public section

/-!
# The integer selection step for a stopped prefix

The previous endpoint, losses and reduced transfers all come from
the same physical trajectory. The prescribed scalar level and
prospective loss use this prefix. Construction of the correction
is separate from the universal estimates for the trials.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Modal.Mark Metric Set
open Stage.Restore (Clock Run)

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J Y L C H level : ℝ}
    {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {σ : Type}
    {p k K M : ℕ} [NeZero p] [NeZero k] {c : Clock σ k M}
    {z : Param p} {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 ε : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ} {x : c.Path} {r : Run}

local notation "drag" => (fun i => Real.sqrt β * γ (w i))
local notation "cutLoss" => b.localLoss a R α 𝒱 c.short c.long e K M Z

/-- One upper bound for the scale choice covers any smaller actual
comparison constant, in particular after increasing it to one. -/
theorem relax_step {U U' : Label → ℕ → Op} {S H : ℕ → ℝ}
    (hw : Stage.Schedule a R 𝒱 S H) (hC : C ≤ Z)
    (h : StepClose a R α 𝒱 S H e K M U U' C) :
    StepClose a R α 𝒱 S H e K M U U' Z :=
  fun i m hm j hj hk => (h i m hm j hj hk).trans
    (mul_le_mul_of_nonneg_right hC (hw.weight_pos ..).le)

theorem Known.clock_tests
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 c.short c.long B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hc : c.out = Weights.Phase.outgoing c.short c.long e)
    (hl : c.Launched a R β w drag ε x r) (ht : c.Stopped a R w ε r)
    (hL : 1 ≤ L) (hh : H ≤ L) (hC : 0 ≤ C)
    (hsmall : RoomForPeriods a R D L C (max B F) δ ν K 𝒱 c.long)
    (hold : StoppedPeriods X c w R 𝒱 e r H L C ν)
    (hlevel : level ∈ Icc b.η (2*b.η)) (hnext : b.η ≤ level - cutLoss)
    (hp : RoutePass (itinerary P (factors z)) c.short c.long e
      (c.reduced a R β w drag r) K M level)
    (hin : Forecast.Input q a R α β E Y 𝒱 c.short c.long w γ c.out K (width K) M
      (c.cost a R drag r) (Forecast.terminal c β ε x)) :
    let A := Forecast.Native.physical m a f g w R
    let t := Forecast.terminal c β ε x
    let s := middle c.short c.long e M
    let U := c.reduced a R β w drag r
    let v := readings a R β w γ K M (A M) (A (M+1)) t
    let T := transfers X (factors z) w R M s U v
    let path := itinerary P (factors z)
    Forecast.Model a R α β E W (J*J) ν 𝒱 c.short c.long w γ K (width K) M
      (closedBall (β,E) ρ) (A M) (A (M+1)) t ∧
    ∃ n ∈ window c.short c.long K M,
      let e' := schedule c.short c.long e M n
      Stage.Allowed c.short c.long (width K) (Function.update c.out M n) ∧
      Damping.Waits.middle c.short c.long (Function.update c.out M n) (M+1) =
        c.N + n + 1 + minimum c.short c.long (M+1) ∧
      Selected path c.short c.long e K M U T b.η level n ∧
      (∀ i j, j < n+1+minimum c.short c.long (M+1) →
        T n i (s+j) = ofPairOp ((connectionPeriod X w R M (v n j) ((j:ℤ)-n)).U
          (w i / Damping.Waits.freq R a (M/4)))) ∧
      PreparedBands path c.short c.long e' K (M+1) (T n) b.G b.c θ μ ∧
      ∀ U' : Label → ℕ → Op, (∀ i j, (U' i j).det = 1) →
        StepClose a R α 𝒱 c.short c.long e' K M (T n) U' Z →
        RoutePass path c.short c.long e' U' K (M+1) (level - cutLoss) ∧
        NewPass K path.H M (scores path c.short c.long e' U') (2*b.η) ∧
        PreparedBands path c.short c.long e' K (M+1) U' b.G b.c θ μ := by
  intro A t s U v T path
  have hst := h.old_steps hw hL hsmall (hold.toOld hc hl ht (fun _ => rfl) hh K)
  rw [hc] at hin
  obtain ⟨hm,n,hs,hu,hb,htrial⟩ := h.prefix_tests hw hlevel hnext hp
    (stepCost_nonneg _ _ _ _ _ hC) hsmall.1 hst hin
  refine ⟨hm,n,hs.mem,?_,?_,hs,hu,hb,htrial⟩
  · rw [hc]
    exact hs.clock.1
  rw [Clock.N,Clock.center,hc]
  exact hs.clock.2

end Kirchhoff.Unified.Select
