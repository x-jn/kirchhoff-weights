module

public import Weights.PhaseShotsSpectrum

@[expose] public section

/-!
# A unit displacement allowance in the nonlinear construction

The window bounds are chosen before the scale, while the auxiliary
parameters for Known may depend on the scale. A single continuation
at the chosen frequencies suffices, independently of the Hilbert
space, the spectral representation or the packet radii.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Unified Unified.Stage Unified.Select
open Weights.CutReference Weights.Coupled Modal.Mark
open Filter Set
open Damping.Waits (short long Admissible ups)

variable {p k K : ℕ} [NeZero p]
    {a f g β α μ E d T M L θ : ℝ} {γ φ : ℝ → ℝ}
    {𝒱 : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {u : Key → ℝ} {P : CutAssembly.System a f g β E y u}
    {m : MovingMarks β E B₀ 𝒱 y u} {X : Four m P} {z : Param p}

def ChainsAt (γ φ : ℝ → ℝ) (a R M β E α μ d T : ℝ) (K k : ℕ)
    (c : Label → ℝ) :=
  History.Chains a R β α μ E d T M K (ups γ R a M) (short γ R a M)
    (long γ φ (Damping.Waits.tail γ φ) R a M k) γ c

def ScalarConstruction (γ φ : ℝ → ℝ) (a M β E α μ d T : ℝ) (K k : ℕ)
    (target : Label → ℝ) : Prop :=
  ∃ᶠ R : ℝ in atTop, ∀ c : Label → ℝ, (∀ i, |c i - R * target i| ≤ 1) →
    ChainsAt γ φ a R M β E α μ d T K k c

def Solvers (X : Four m P) (z : Param p) (γ φ : ℝ → ℝ) (K k : ℕ)
    (M L α μ d T : ℝ) : Prop :=
  ∃ᶠ R : ℝ in atTop,
    let V := ups γ R a M
    let S := short γ R a M
    let H := long γ φ (Damping.Waits.tail γ φ) R a M k
    ∃ (b : Levels) (ϑ δ ν Z W J Y ρ τ : ℝ) (q : Passive.Constants),
      Known X K z b ϑ μ δ ν α 1 Z R V S H M L W J Y q ρ τ γ ∧
      ∀ c : Label → ℝ, (∀ i, |c i - R * Ω a f g (factors z) i| ≤ 1) →
        History.Continues Bool p X K z b ϑ μ δ ν α Z W J Y ρ d T R V S H q γ c

theorem construction_of_solver (ha : 1 < a) (hβ : β ∈ Ioc 0 (1/2))
    (hM : 1 ≤ M) (hL : 0 < L) (hα : 0 < α)
    (had : Admissible γ φ a M θ k) (hs : Solvers X z γ φ K k M L α μ d T) :
    ScalarConstruction γ φ a M β E α μ d T K k (Ω a f g (factors z)) := by
  have hf := Stage.Family.of_admissible ha had
  have hp := prefix_chain_bounds (σ := Bool) (p := p) (E := E) (μ := μ)
    (d := d) (T := T) (W := width K) (γ := γ) hf hβ hM (inv_pos.mpr hL) hα
  refine (hs.and_eventually hp).mono ?_
  rintro R ⟨⟨b,ϑ,δ,ν,Z,W,J,Y,ρ,τ,q,hk,hc⟩,hR⟩ c hclose
  have hl := History.all_labels hk hclose
  exact hR c (fun i => (hl i).2.1) (fun i => (hl i).2.2.1)
    (fun i => (hl i).2.2.2) ((hc c hclose).prefix hk hclose)


end Kirchhoff.Weights.Phase.Atomic
