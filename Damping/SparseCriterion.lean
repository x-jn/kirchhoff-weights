module

public import Damping.SparseString
public import Damping.Statement

@[expose] public section

/-!
# Real coefficients under the finite damped criterion

The same cap appears in the actual frequency bound and in the choice
of offset, made before the initial scale. Slot zero is included.
-/

noncomputable section
namespace Damping.Sparse

open Damping.Waits Set Filter
open scoped Topology

variable {γ φ : ℝ → ℝ} {R a A μ C : ℝ} {k : ℕ}
variable {D : Type*} {ω : ℕ × D → ℕ} {u₀ v₀ : ℕ → ℝ}

/-- The coefficient estimate implies all weighted moments for the
same pair. Generation zero and the first F label are unrestricted. -/
theorem allWeights_of_coeff (F : D)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k - 1))
    (hp : ∀ i, 1 ≤ ω i) (hcap : ∀ i, (ω i : ℝ) ≤ A * freq R a i.1)
    (hoff : ∀ n, (¬ ∃ i, ω i = n) → u₀ n = 0 ∧ v₀ n = 0)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) →
      |u₀ (ω i)| + |v₀ (ω i)| ≤
        C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1 - 1))) :
    u₀ 0 = 0 ∧ v₀ 0 = 0 ∧ String.AllWeights φ u₀ v₀ := by
  have hz := hoff 0 (by
    rintro ⟨i,hi⟩
    have h := hp i
    omega)
  refine ⟨hz.1,hz.2,?_⟩
  refine summable_of_finite (ω := fun l d => ω (l,d)) (C := C) F hγ.1 hγ.2.1
    hφ.1 hφ.2 hfin hR ha hA hμ hk hshift (fun l d => hcap (l,d)) ?_
    (fun l d => hcoeff (l,d))
  intro n _ hn
  apply hoff
  rintro ⟨⟨l,d⟩,hi⟩
  exact hn ⟨l,d,hi.symm⟩

/-- Closed bounds survive a common subsequence of the finite stages.
The starting stage may depend on the individual label. -/
theorem initial_limit {α : Type*} {L : Filter α} [L.NeBot] {x v : ℕ × D → ℝ}
    {X V : α → ℕ × D → ℝ} {H : ℕ → ℝ} (F : D)
    (hx : ∀ i, Tendsto (fun m => X m i) L (𝓝 (x i)))
    (hv : ∀ i, Tendsto (fun m => V m i) L (𝓝 (v i)))
    (hstage : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) → ∀ᶠ m in L,
      X m i ^ 2 + V m i ^ 2 ≤ (C * Real.exp (-μ * H (i.1-1))) ^ 2) :
    ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) →
      x i ^ 2 + v i ^ 2 ≤ (C * Real.exp (-μ * H (i.1-1))) ^ 2 := by
  intro i hi hne
  exact le_of_tendsto (((hx i).pow 2).add ((hv i).pow 2)) (hstage i hi hne)

end Damping.Sparse
