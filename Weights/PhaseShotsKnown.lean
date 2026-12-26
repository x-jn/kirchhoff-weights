module

public import Weights.PhaseShotsSetup
public import Weights.PhaseShotsScale
public import Unified.SelectKnown

@[expose] public section

/-!
# Shooting at the rounded physical frequencies

Both native marks are evaluated on the frequencies read by the old
state. The rounded frequency and its lower and upper bounds are kept
fixed through the full induction.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.History

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Unified Unified.Stage Unified.Select
open Weights.CutReference Weights.Coupled Modal.Mark
open Forecast (Parameter Orbit)
open Metric Filter Set
open Damping.Waits (short long Admissible)

variable {σ : Type} {p k : ℕ} [NeZero p] [NeZero k]
    {a f g R β α μ E d T : ℝ} {γ : ℝ → ℝ} {idx : Modes}
    {V S H : ℕ → ℝ} {M K : ℕ} {b : Levels}
    {θ δ ν D Z W L B F J Y ρ τ : ℝ} {𝒱 : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {u : Key → ℝ} {P : CutAssembly.System a f g β E y u}
    {m : MovingMarks β E B₀ 𝒱 y u} {X : Four m P} {z : Param k}
    {Q : Set Parameter} {q : Passive.Constants} {A : ℕ → Parameter → Orbit Label}

local notation "Hist" => History σ p a R β α μ E d T γ S H idx

theorem shoot_known
    (h : Known X K z b θ μ δ ν α D Z R V S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |carrier idx i - R * Ω a f g (factors z) i| ≤ D)
    (G : ∀ (M : ℕ) (e : ℕ → ℕ) (tag : ℕ → σ),
      OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag → Prop)
    (adequate : ∀ M e tag y, G M e tag y → Adequate q Y V K (.solved e tag y : Hist (M+1)))
    (solve : Solver X K z b θ δ ν Z W (J*J) Y V q (closedBall (β,E) ρ)
      (Forecast.Native.physical m a f g (carrier idx) R) (afterShot G)) :
    PrefixShots σ p a R β α μ E d T (width K) γ S H idx :=
  shoot_after h.setup hw (fun M => ⟨_,h.boxes _ hw M⟩)
    (fun M => h.marks _ _ M h.setup.ready.ready.clock.rpos (h.setup.quad _ hw M) false)
    G adequate solve

variable {lo hi ν₀ : ℝ} {φ : ℝ → ℝ} {k₀ : ℕ} {ι : Type*}
    {F₀ : Cascade.PassiveRoute.Family ι}

theorem rounded (h : Chosen F₀ a f g lo hi K z)
    (hγ : Damping.RegularDamping γ) (hβ : β ∈ Ioc 0 (1/2))
    (hL : 1 ≤ L) (hα : 0 < α) (hD : 1/2 ≤ D)
    (hw : Admissible γ φ a L ν₀ k₀) :
    ∀ᶠ N : ℕ in atTop, ∀ idx : Label ↪ ℕ,
      (∀ i, carrier idx i = (Frequencies.ω N (Ω a f g (factors z)) i : ℝ)) →
      (∀ i, carrier idx i ≤ L * Damping.Waits.freq N a i.1) →
      let V := Damping.Waits.ups γ N a L
      let S := short γ N a L
      let H := long γ φ (Damping.Waits.tail γ φ) N a L k₀
      Known X K z b θ μ δ ν α D Z N V S H B F W J Y q ρ τ γ →
      ∀ G : ∀ (M : ℕ) (e : ℕ → ℕ) (tag : ℕ → σ),
        OrbitShot p a N β α μ E d T γ S H idx (M+1) e tag → Prop,
      (∀ M e tag y, G M e tag y → Adequate q Y V K
        (.solved e tag y : History σ p a N β α μ E d T γ S H idx (M+1))) →
      Solver X K z b θ δ ν Z W (J*J) Y V q (closedBall (β,E) ρ)
        (Forecast.Native.physical m a f g (carrier idx) N) (afterShot G) →
      Join.Returns a L β E d T (Restore.profileConstant a L β E) α μ 4
        (width K) k₀ γ φ N idx := by
  have hr := prefix_returns (σ := σ) (p := p) (E := E) (μ := μ) (d := d) (T := T)
    (W := width K) h hγ hβ hL hα hw
  filter_upwards [h.admissible,hr] with N hN hret
  intro idx he hcap V S H hk G ha hs
  refine hret idx he hcap (shoot_known hk ?_ G ha hs)
  intro i
  rw [he]
  exact (hN.rounding i).trans hD

end Kirchhoff.Weights.Phase.History
