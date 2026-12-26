module

public import Unified.SelectKnown
public import Weights.PhaseInduction

@[expose] public section

/-!
# Initialisation for real frequencies and protection of a selected step

At the first edge the state is prescribed and the old transfer array
is the identity. No signed history, integer encoding of the frequencies
or correction estimate is needed to select the first model and prove
the estimates for all subsequent trials in the allowed error bound.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Metric Set Modal.Mark

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J Y : ℝ} {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M n : ℕ} [NeZero p] {z : Param p}
    {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ}
    {U : Label → ℕ → Op} {A : ℕ → Label → ℕ → Op}

local notation "fees" => b.charges a R α 𝒱 S H K Z

theorem Known.protected_step
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hs : Selected (itinerary P (factors z)) S H e K M U A b.η (reserve b.η fees M) n)
    (hr : RegularPath (itinerary P (factors z)) S H (schedule S H e M n) K (M+1)
      (A n) b.C b.q (allowance δ fees M)) :
    Protected (itinerary P (factors z)) a R α 𝒱 S H e K M n U (A n) b.η fees
      b.C b.q δ b.A b.G b.c θ μ Z := by
  have h₀ := h.setup.ready
  exact protect_trials h₀.ready.clock h₀.setup.localBound h₀.correction h₀.setup.ends
    h₀.ready.loss h₀.half rfl h₀.ready.regular hs hr

theorem Known.initial
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D) :
    let A := Forecast.Native.physical m a f g w R
    let t := Forecast.empty E
    let r := itinerary P (factors z)
    let U : Label → ℕ → Op := fun _ _ => 1
    let v := readings a R β w γ K 0 (A 0) (A 1) t
    let T := transfers X (factors z) w R 0 (middle S H 0 0) U v
    Forecast.Model a R α β E W (J*J) ν 𝒱 S H w γ K (width K) 0
      (closedBall (β,E) ρ) (A 0) (A 1) t ∧
    ∃ n : ℕ, Selected r S H 0 K 0 U T b.η (reserve b.η fees 0) n ∧
      RegularPath r S H (schedule S H 0 0 n) K 1 (T n) b.C b.q (allowance δ fees 0) ∧
      Protected r a R α 𝒱 S H 0 K 0 n U (T n) b.η fees b.C b.q δ b.A b.G b.c θ μ Z := by
  intro A t r U v T
  have hin := Forecast.empty_input
    (common_allowed S H (e := 0) (W := width K) (fun _ => Nat.zero_le _))
    q a R α β E Y 𝒱 w γ K
  have hd (i : Label) (j : ℕ) : (U i j).det = 1 := by
    change LinearMap.det ((1 : Op).toLinearMap) = 1
    rw [ContinuousLinearMap.toLinearMap_one,map_one]
  have hp : RoutePass r S H 0 U K 0 (reserve b.η fees 0) :=
    pass_zero K r.H (scores r S H 0 U) (reserve b.η fees 0)
  obtain ⟨hm,n,hs,hr⟩ := h.step hw hp (RegularPath.initial hd) hin
  exact ⟨hm,n,hs,hr,h.protected_step hs hr⟩

end Kirchhoff.Unified.Select
