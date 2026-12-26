module

public import Damping.SparseRounded

@[expose] public section

/-!
# The chosen string under the finite integral condition

The actual rounded index and the admissible schedule are fixed before
the central trajectories. The only decay input from the dynamics is the
bound on the central pair at time zero.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Coupled Damping.Waits Set Filter

variable {γ φ : ℝ → ℝ} {p K : ℕ} [NeZero p] {a f g lo hi : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p}

theorem selected_string_data (H : Chosen F a f g lo hi K z)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : criterion γ φ < ⊤) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k-1) ∧ Admissible γ φ a A θ k ∧
        ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ∧
          ∃ e : Label ↪ ℕ, (∀ i, e i = Frequencies.index N (Ω a f g (factors z)) i) ∧
            (∀ i, Kirchhoff.freq (e i) ≤ A * freq N a i.1) ∧
            (∀ m i, i ∈ activeAt m → Kirchhoff.freq (e i) ≤ A * freq N a (m/4)) ∧
            ∀ (x v : ℝ → Label → ℝ) (μ C β : ℝ), 0 < μ → 0 ≤ C → 0 < β →
              (∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) →
                x 0 i ^ 2 + v 0 i ^ 2 ≤
                  (C * Real.exp (-μ * long γ φ (tail γ φ) N a A k (i.1-1)))^2) →
              String.AllWeights φ
                (String.unweight (Kirchhoff.Rescale.X β (fun t => Frequencies.fill e (x t))) 0)
                (String.slots (Kirchhoff.Rescale.V β (fun t => Frequencies.fill e (v t))) 0) := by
  have hf : Converges γ φ := (finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hfin
  obtain ⟨A,hA,θ,hθ,hθ',_,k,hk,hshift,had,hround,_⟩ :=
    schedule_for_chosen H hγ hφ hf
  refine ⟨A,hA,θ,hθ,hθ',k,hk,hshift,had,?_⟩
  filter_upwards [hround] with N hN
  obtain ⟨hN,e,he,_,hcap,hact⟩ := hN
  exact ⟨hN,e,he,hcap,hact,fun x v _ _ _ hμ hC hβ =>
    allWeights_of_fill e x v hγ hφ hf hN H.grows hA hμ hC hβ hk hshift hcap⟩

end Damping.Sparse
