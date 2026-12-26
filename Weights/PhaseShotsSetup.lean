module

public import Weights.PhaseShotsInput
public import Weights.PhaseShotsModel
public import Unified.SelectStep

@[expose] public section

/-!
# Iterating the actual forecast and a protected shooting step

The nonlinear part needs only a local construction for one selected
integer. All stage counts, including those used for the estimates on
the restored chain, then come from a single infinite schedule.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.History

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Unified Unified.Stage Unified.Select
open Weights.CutReference Weights.Coupled Modal.Mark
open Forecast (Parameter Orbit)

variable {σ : Type} {p k : ℕ} [NeZero p] [NeZero k]
    {a f g R β α μ E d T : ℝ} {γ : ℝ → ℝ} {idx : Modes}
    {V S H : ℕ → ℝ} {M K : ℕ} {b : Levels}
    {θ δ ν D Z W L B F J Y ρ τ : ℝ} {𝒱 : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {u : Key → ℝ} {P : CutAssembly.System a f g β E y u}
    {m : MovingMarks β E B₀ 𝒱 y u} {X : Four m P} {z : Param k}
    {Q : Set Parameter} {q : Passive.Constants} {A : ℕ → Parameter → Orbit Label}

local notation "Hist" => History σ p a R β α μ E d T γ S H idx
local notation "Rdy" => Setup X K z b θ μ δ ν α D Z R V S H B F W J L Y q Q ρ τ

/-- An invariant specified only on nonempty solutions needs no
fictitious path or choice of tags at the empty stage. -/
def afterShot
    (G : ∀ (M : ℕ) (e : ℕ → ℕ) (tag : ℕ → σ),
      OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag → Prop) :
    ∀ M, Hist M → Prop
  | _, .empty => True
  | _, .solved e tag y => G _ e tag y

def Solver (X : Four m P) (K : ℕ) (z : Param k) (b : Levels)
    (θ δ ν Z W L Y : ℝ) (V : ℕ → ℝ) (q : Passive.Constants) (Q : Set Parameter)
    (A : ℕ → Parameter → Orbit Label) (good : ∀ M, Hist M → Prop) : Prop :=
  let r := itinerary P (factors z)
  ∀ M (x : Hist M), good M x → Previous r K b θ δ Z V x →
    Forecast.Input q a R α β E Y V S H (carrier idx) γ (outgoing S H x.extras)
      K (width K) M x.losses x.terminal →
    Forecast.Model a R α β E W L ν V S H (carrier idx) γ K (width K) M Q (A M) (A (M+1))
      x.terminal →
    CanCorrect good r K b θ δ Z V x (x.proposal X (factors z) K (A M) (A (M+1)))

theorem shoot_setup (h : Rdy)
    (hw : ∀ i, |carrier idx i - R * Ω a f g (factors z) i| ≤ D)
    (hbox : ∀ M, ∃ C, Forecast.EdgeBox a R β B F C V S H (carrier idx) γ M)
    (hmark : ∀ M, Forecast.Marked (A M) Q M J L)
    (good : ∀ M, Hist M → Prop) (h₀ : good 0 .empty)
    (adequate : ∀ M (x : Hist (M+1)), good (M+1) x → Adequate q Y V K x)
    (solve : Solver X K z b θ δ ν Z W (J*L) Y V q Q A good) :
    PrefixShots σ p a R β α μ E d T (width K) γ S H idx := by
  refine shoot_at_scale h.ready hw good h₀ ?_
  intro M x hg hx
  have ha : Adequate q Y V K x := by
    cases M with
    | zero => exact adequate_initial q Y V K x
    | succ m => exact adequate m x hg
  have hi := ha.input hx.allowed
  obtain ⟨_,hb⟩ := hbox M
  have hm := h.forecast hi hb (hmark M) (hmark (M+1))
  exact ⟨W,J*L,Q,A M,A (M+1),hm,solve M x hg hx hi hm⟩

theorem shoot_after (h : Rdy)
    (hw : ∀ i, |carrier idx i - R * Ω a f g (factors z) i| ≤ D)
    (hbox : ∀ M, ∃ C, Forecast.EdgeBox a R β B F C V S H (carrier idx) γ M)
    (hmark : ∀ M, Forecast.Marked (A M) Q M J L)
    (G : ∀ (M : ℕ) (e : ℕ → ℕ) (tag : ℕ → σ),
      OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag → Prop)
    (adequate : ∀ M e tag y, G M e tag y → Adequate q Y V K (.solved e tag y : Hist (M+1)))
    (solve : Solver X K z b θ δ ν Z W (J*L) Y V q Q A (afterShot G)) :
    PrefixShots σ p a R β α μ E d T (width K) γ S H idx := by
  refine shoot_setup h hw hbox hmark (afterShot G) trivial ?_ solve
  intro M x hg
  cases x with
  | solved e tag y => exact adequate M e tag y hg

end Kirchhoff.Weights.Phase.History
