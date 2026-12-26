module

public import Unified.SelectModel
public import Unified.SelectSetup

@[expose] public section

/-!
# Step 2 with the actual input to Step 1

The incoming orbit, two marked curves and the modal box determine
the candidate paths. The output includes the forecast itself, the
selected count and the model estimates used on the correction box.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors Weights.CutReference
open Weights.Coupled Weights.Phase Set Metric Modal.Mark
open Forecast (Parameter Orbit State)

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J L Y C : ℝ} {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M n : ℕ} [NeZero p] {z : Param p}
    {Q : Set Parameter} {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H loss : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ}
    {U : Label → ℕ → Op} {A A' : Parameter → Orbit Label} {t : State Label}

theorem Setup.step
    (h : Setup X K z b θ μ δ ν α D Z R 𝒱 S H B F W J L Y q Q ρ τ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (he : ∀ j, e j ≤ width K)
    (hp : RoutePass (itinerary P (factors z)) S H e U K M
      (reserve b.η (b.charges a R α 𝒱 S H K Z) M))
    (hu : RegularPath (itinerary P (factors z)) S H e K M U b.C b.q
      (allowance δ (b.charges a R α 𝒱 S H K Z) M))
    (hin : Forecast.Input q a R α β E Y 𝒱 S H w γ (Weights.Phase.outgoing S H e)
      K (width K) M loss t)
    (hbox : Forecast.EdgeBox a R β B F C 𝒱 S H w γ M)
    (h₁ : Forecast.Marked A Q M J L) (h₂ : Forecast.Marked A' Q (M+1) J L) :
    let r := itinerary P (factors z)
    let v := readings a R β w γ K M A A' t
    let T := transfers X (factors z) w R M (middle S H e M) U v
    let d := b.charges a R α 𝒱 S H K Z
    Forecast.Model a R α β E W (J*L) ν 𝒱 S H w γ K (width K) M Q A A' t ∧
    ∃ n : ℕ, Selected r S H e K M U T b.η (reserve b.η d M) n ∧
      RegularPath r S H (schedule S H e M n) K (M+1) (T n) b.C b.q (allowance δ d M) := by
  have hmodel := h.forecast hin hbox h₁ h₂
  exact ⟨hmodel,h.ready.model hw he hp hu hmodel⟩

/-- Every transfer in the new prediction is evaluated at its own
current parameter and in the units of the edge, including the
generation change immediately after the flight. -/
theorem Setup.propagator
    (h : Setup X K z b θ μ δ ν α D Z R 𝒱 S H B F W J L Y q Q ρ τ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hm : Forecast.Model a R α β E W (J*L) ν 𝒱 S H w γ K (width K) M Q A A' t)
    (hn : n ∈ window S H K M) (U : Label → ℕ → Op) (e : ℕ → ℕ)
    (i : Label) (j : ℕ) (hj : j < n+1+minimum S H (M+1)) :
    let v := readings a R β w γ K M A A' t
    let s := middle S H e M
    let r := Fin.ofNat 4 M
    let k := (j:ℤ) - n
    let p := (v n j,physicalRates w R a M)
    let x := (X r).x p
    let c := (P r).b
    let ω := scaled w R a (M/4) i
    transfers X (factors z) w R M s U v n i (s+j) =
      PassiveTransfer.euclidean (Factors.profile p.1.1 p.2 (start (p,x 0))) ω
        (c.clock p x k) (c.clock p x (k+1)) ∧
      c.time (Cut.tag k) (p,x k) ∈ Icc ρ τ := by
  intro v s r k p x c ω
  have hv : ‖v n j - (β,E)‖ ≤ ρ :=
    (hm.2.2.2.1.paths.near n hn j hj.le).trans h.near
  exact transfers_clock h.room h.ready.ready.clock.apos h.fpos h.ordered
    h.ready.ready.clock.rpos (h.quad w hw M) hv

end Kirchhoff.Unified.Select
