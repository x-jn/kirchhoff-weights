module

public import Weights.PhaseSpectralChains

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

variable {lo hi ε : ℝ} {σ : Type*} {D : Cascade.PassiveRoute.Family σ}
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {A : B →ₗ.[ℝ] B}

open Damping Damping.Spectral

theorem example_of_solver
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) (hcover : Covered A)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : 0 < E) (hα : 0 < α) (hμ : 0 < μ)
    (hd : 0 < d) (hT : 0 < T) (hM : 1 ≤ M) (hL : 0 < L)
    (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1)) (had : Admissible γ φ a M θ k)
    (hw : WindowBounds γ φ a f g lo hi M L k) (hz : Chosen D a f g lo hi K z)
    (hs : Solvers X z γ φ K k M L α μ d T) (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε := by
  obtain ⟨s,μ₀,_,U,ω,hU⟩ := exists_representation hA hn
  exact example_of_chains_at hA hn hU hcover hγ hφ hfin hβ.1 (hβ.2.trans (by norm_num))
    hE hα hμ hd hT hM hL hk hshift had hw hz
    (construction_of_solver hz.grows hβ hM hL hα had hs) hε

end Kirchhoff.Weights.Phase.Atomic
