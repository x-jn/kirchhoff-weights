module

public import Damping.SparseTerminal
public import Damping.SparseLines
public import Damping.TerminalResult

@[expose] public section

/-!
# Closing the initial estimates for a family of finite prefixes

The hypotheses concern finite prefixes. They require neither moments
of an infinite trajectory nor convergence of terminal directions.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Damping.Waits Damping.Terminal Set Filter

variable {γ φ : ℝ → ℝ} {β E R a A μ C : ℝ} {k : ℕ}
    {P : Approximation β E γ} {e : Label ↪ ℕ}

/-- The proportionality on the prepared line can be established
separately on every eligible label and finite prefix. -/
theorem stageBound_of_lines {H : ℕ → ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x v : V →ₗ[ℝ] ℝ)
    (hoff : ∀ n ∉ Set.range e, ∀ᶠ M in atTop, P.X M 0 n = 0 ∧ P.V M 0 n = 0)
    (hline : ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ M in atTop,
      ∃ (b : ℕ) (T : ℕ → V →ₗ[ℝ] V) (d : ℕ → ℝ) (Z ζ : ℕ → V) (π : V →ₗ[ℝ] ℝ),
        P.X M 0 (e i) = x (Z 0) ∧ P.V M 0 (e i) = v (Z 0) ∧
        (∀ s < b, Function.Injective (T s)) ∧
        (∀ s < b, Z (s+1) = Real.exp (-d s) • T s (Z s)) ∧
        (∀ s < b, ζ (s+1) = Real.exp (-d s) • T s (ζ s)) ∧
        Z b ∈ Submodule.span ℝ ({ζ b} : Set V) ∧
        π (ζ b) = 1 ∧ |π (Z b)| ≤ C ∧
        x (ζ 0)^2 + v (ζ 0)^2 ≤ Real.exp (-μ * H (i.1-1))^2) :
    StageBound P e μ C H := by
  refine ⟨hoff,?_⟩
  intro i hi hne
  filter_upwards [hline i hi hne] with M hM
  obtain ⟨b,T,d,Z,ζ,π,hx,hv,hT,hZ,hζ,hline,hπ,hC,hfar⟩ := hM
  rw [hx,hv]
  exact initial_of_line x v hT hZ hζ hline hπ hC hfar

theorem counterexample_of_stages (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A)
    (hμ : 0 < μ) (hC : 0 ≤ C) (hk : 1 ≤ k) (hshift : A ≤ a ^ (k-1))
    (hcap : ∀ i, Kirchhoff.freq (e i) ≤ A * freq R a i.1)
    (h : StageBound P e μ C (long γ φ (tail γ φ) R a A k)) :
    String.Counterexample γ φ ∧ String.PhysicalBreakdown γ φ := by
  obtain ⟨Q,_,_,_,_,hQ⟩ := envelope_of_stages P e hR ha hA hμ hC hk hshift hcap h
  exact Q.counterexample hγ hφ hfin hQ

theorem breakdown_of_stages {Q : Approximation β E (fun _ => 0)} (hφ : Weight φ)
    (hfin : Converges (fun _ => 0) φ) (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A)
    (hμ : 0 < μ) (hC : 0 ≤ C) (hk : 1 ≤ k) (hshift : A ≤ a ^ (k-1))
    (hcap : ∀ i, Kirchhoff.freq (e i) ≤ A * freq R a i.1)
    (h : StageBound Q e μ C
      (long (fun _ => 0) φ (tail (fun _ => 0) φ) R a A k)) :
    Kirchhoff.Weights.Breakdown φ := by
  obtain ⟨P,_,_,_,_,hP⟩ := envelope_of_stages Q e hR ha hA hμ hC hk hshift hcap h
  exact P.breakdown hφ hfin hP

end Damping.Sparse
