module

public import Damping.SparseCriterion
public import Damping.SineLiftGraph
public import Kirchhoff.PDE.Rescale

@[expose] public section

/-!
# Positive modes and the zero slot for the rescaled string

The input mode at index n has frequency n+1. Rescaling followed by
unweighting and inserting the zero slot gives the actual data passed to
the full sine realization.
-/

noncomputable section
namespace Damping.Sparse
open Damping.Waits Set Filter
open scoped Topology

variable {D : Type*} {e : ℕ × D → ℕ} {X V : ℝ → ℕ → ℝ}
    {γ φ : ℝ → ℝ} {R a A μ C β : ℝ} {k : ℕ}

theorem allWeights_of_rescaled (F : D)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C) (hβ : 0 < β)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k-1))
    (hcap : ∀ i, Kirchhoff.freq (e i) ≤ A * freq R a i.1)
    (hoff : ∀ n ∉ Set.range e, X 0 n = 0 ∧ V 0 n = 0)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) →
      X 0 (e i)^2 + V 0 (e i)^2 ≤
        (C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1-1)))^2) :
    String.AllWeights φ (String.unweight (Kirchhoff.Rescale.X β X) 0)
      (String.slots (Kirchhoff.Rescale.V β V) 0) := by
  refine (allWeights_of_coeff (ω := fun i => e i + 1)
    (C := ((Real.sqrt β)⁻¹ + β⁻¹) * C) F hγ hφ hfin hR ha hA hμ hk hshift
    (fun i => Nat.succ_pos _) ?_ ?_ ?_).2.2
  · intro i
    simpa only [Nat.cast_add, Nat.cast_one, Kirchhoff.freq] using hcap i
  · intro n hn
    cases n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n =>
      have h : n ∉ Set.range e := by
        rintro ⟨i,hi⟩
        exact hn ⟨i,congrArg Nat.succ hi⟩
      obtain ⟨hx,hv⟩ := hoff n h
      simp only [String.unweight, String.slots_succ, Kirchhoff.Rescale.X, Kirchhoff.Rescale.V,
        zero_div, hx, hv, and_self]
  · intro i hi hne
    have hf : 1 ≤ Kirchhoff.freq (e i) := le_add_of_nonneg_left (Nat.cast_nonneg _)
    simp only [String.unweight, String.slots_succ, Kirchhoff.Rescale.X, Kirchhoff.Rescale.V,
      zero_div, div_div, mul_assoc]
    exact original_coeff_le hβ hf (by positivity) (hcoeff i hi hne)

end Damping.Sparse
