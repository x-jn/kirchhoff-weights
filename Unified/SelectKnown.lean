module

public import Unified.SelectStep
public import Unified.SelectBoxes
public import Unified.SelectPatches
public import Unified.ForecastActual

@[expose] public section

/-!
# Physical forecast and selector without modal-box hypotheses

The common patch contains both marks of each displaced edge. The
actual frequency supplies the parameter path. The only induction
inputs are the state and the estimates on the previous stage.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Metric Set Filter Modal.Mark
open Forecast (Parameter Orbit State)

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J Y : ℝ} {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M : ℕ} [NeZero p] {z : Param p}
    {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H loss : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ}
    {U : Label → ℕ → Op} {t : State Label}

def Measured (m : MovingMarks β E B₀ V y T) (a f g ρ J : ℝ) : Prop :=
  ∀ w : Label → ℝ, ∀ R : ℝ, ∀ M : ℕ, 0 < R →
    actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) ρ →
    ∀ d : Bool, Forecast.Marked (Forecast.Native.physical m a f g w R (M+d.toNat))
      (closedBall (β,E) ρ) (M+d.toNat) J J

theorem measured (H : JointRoom X ρ τ) (ha : 0 < a) (hf : 0 < f) (hfg : f < g) :
    ∀ᶠ J : ℝ in atTop, Measured m a f g ρ J :=
  (marked_patches H).both ha hf hfg

structure Known (X : Four m P) (K : ℕ) (z : Param p)
    (b : Levels) (θ μ δ ν α D Z R : ℝ) (𝒱 S H : ℕ → ℝ)
    (B F W J Y : ℝ) (q : Stage.Passive.Constants)
    (ρ τ : ℝ) (γ : ℝ → ℝ) : Prop where
  setup : Setup X K z b θ μ δ ν α D Z R 𝒱 S H B F W J J Y q (closedBall (β,E) ρ) ρ τ
  marks : Measured m a f g ρ J
  boxes : ∀ w : Label → ℝ, (∀ i, |w i - R * Ω a f g (factors z) i| ≤ D) →
    ∀ M, Forecast.EdgeBox a R β B F (max (β⁻¹) (B^2)) 𝒱 S H w γ M

theorem Known.model
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hin : Forecast.Input q a R α β E Y 𝒱 S H w γ (Weights.Phase.outgoing S H e)
      K (width K) M loss t) :
    let A := Forecast.Native.physical m a f g w R
    Forecast.Model a R α β E W (J*J) ν 𝒱 S H w γ K (width K) M (closedBall (β,E) ρ)
      (A M) (A (M+1)) t := by
  have hp := h.marks w R M h.setup.ready.ready.clock.rpos (h.setup.quad w hw M)
  exact h.setup.forecast hin (h.boxes w hw M) (hp false) (hp true)

/-- The single integer, the unchanged old scores and the full
regularity of the proposed path come from the same old data. -/
theorem Known.step
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hp : RoutePass (itinerary P (factors z)) S H e U K M
      (reserve b.η (b.charges a R α 𝒱 S H K Z) M))
    (hu : RegularPath (itinerary P (factors z)) S H e K M U b.C b.q
      (allowance δ (b.charges a R α 𝒱 S H K Z) M))
    (hin : Forecast.Input q a R α β E Y 𝒱 S H w γ (Weights.Phase.outgoing S H e)
      K (width K) M loss t) :
    let A := Forecast.Native.physical m a f g w R
    let r := itinerary P (factors z)
    let v := readings a R β w γ K M (A M) (A (M+1)) t
    let T := transfers X (factors z) w R M (middle S H e M) U v
    let d := b.charges a R α 𝒱 S H K Z
    Forecast.Model a R α β E W (J*J) ν 𝒱 S H w γ K (width K) M (closedBall (β,E) ρ)
      (A M) (A (M+1)) t ∧
    ∃ n : ℕ, Selected r S H e K M U T b.η (reserve b.η d M) n ∧
      RegularPath r S H (schedule S H e M n) K (M+1) (T n) b.C b.q (allowance δ d M) := by
  have he : ∀ j, e j ≤ width K := fun j => Nat.le_of_add_le_add_left (hin.allowed j).2
  have hm := h.model hw hin
  exact ⟨hm,h.setup.ready.model hw he hp hu hm⟩

end Kirchhoff.Unified.Select
