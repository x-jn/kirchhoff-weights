module

public import Unified.SelectLevel
public import Unified.SelectReturns

@[expose] public section

/-!
# One count for all tests of an arbitrary old physical prefix

The previous solution enters through its forecast data and estimates
on its individual physical steps. Neither its method of construction
nor the previously used scalar reserves appear here. The loss at
this stage is the maximum for this prefix alone.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Metric Set Modal.Mark
open Forecast (State)

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J Y L level : ℝ}
    {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M : ℕ} [NeZero p]
    {z : Param p} {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H loss : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ}
    {U : Label → ℕ → Op} {t : State Label}

theorem Known.prefix_tests
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hl : level ∈ Icc b.η (2*b.η))
    (hnext : b.η ≤ level - b.localLoss a R α 𝒱 S H e K M Z)
    (hp : RoutePass (itinerary P (factors z)) S H e U K M level)
    (hL : 0 ≤ L) (hsmall : RoomForSteps a R D L δ ν K 𝒱 H)
    (hold : OldSteps X w R 𝒱 S H e K M U L ν)
    (hin : Forecast.Input q a R α β E Y 𝒱 S H w γ (Weights.Phase.outgoing S H e)
      K (width K) M loss t) :
    let A := Forecast.Native.physical m a f g w R
    let r := itinerary P (factors z)
    let v := readings a R β w γ K M (A M) (A (M+1)) t
    let s := middle S H e M
    let T := transfers X (factors z) w R M s U v
    let η' := level - b.localLoss a R α 𝒱 S H e K M Z
    Forecast.Model a R α β E W (J*J) ν 𝒱 S H w γ K (width K) M (closedBall (β,E) ρ)
      (A M) (A (M+1)) t ∧
    ∃ n : ℕ,
      let e' := schedule S H e M n
      Selected r S H e K M U T b.η level n ∧
      (∀ i j, j < n+1+minimum S H (M+1) →
        T n i (s+j) = ofPairOp ((connectionPeriod X w R M (v n j) ((j:ℤ)-n)).U
          (w i / Damping.Waits.freq R a (M/4)))) ∧
      PreparedBands r S H e' K (M+1) (T n) b.G b.c θ μ ∧
      ∀ U' : Label → ℕ → Op, (∀ i j, (U' i j).det = 1) →
        StepClose a R α 𝒱 S H e' K M (T n) U' Z →
        RoutePass r S H e' U' K (M+1) η' ∧
        NewPass K r.H M (scores r S H e' U') (2*b.η) ∧
        PreparedBands r S H e' K (M+1) U' b.G b.c θ μ := by
  intro A r v s T η'
  have he : ∀ j, e j ≤ width K := fun j => Nat.le_of_add_le_add_left (hin.allowed j).2
  have hr := h.old_regular hw he hL hsmall hold
  obtain ⟨hm,n,hs,_,hbands,htrial⟩ := h.at_level hw hl hnext hp
    (hr.mono (h.setup.ready.half.allowance_bounds M).1) hin
  exact ⟨hm,n,hs,fun i _ hj => h.setup.step_period hw hm hs.mem U e i hj.le,
    hbands,fun U' hd hx => (htrial U' hd hx).2⟩

end Kirchhoff.Unified.Select
