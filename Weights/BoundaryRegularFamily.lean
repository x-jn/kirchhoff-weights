module

public import Weights.BoundaryRegularPower
public import Weights.BoundaryRegularLower

/-!
# From cofinal real powers to integral graph towers
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}

theorem spectralPower_graph_tower {x : E}
    (h : ∀ k : ℕ, ∃ q : ℝ, (k : ℝ) ≤ q ∧ ∃ y, HasSpectralPower hA hn q x y) :
    ∃ u : ℕ → E, u 0 = x ∧ ∀ k, (u k,u (k+1)) ∈ A.graph := by
  have he (k : ℕ) : ∃ y, HasSpectralPower hA hn k x y := by
    obtain ⟨q,hq,y,hy⟩ := h k
    exact hy.lower (Nat.cast_nonneg k) hq
  choose u hu using he
  refine ⟨u,?_,spectralPower_tower_graph hu⟩
  simpa only [Nat.cast_zero, hasSpectralPower_zero] using hu 0

theorem smooth_spectralPower_graph_tower {J : Set ℝ} {x : ℝ → E}
    (hx : ContDiffOn ℝ ∞ x J)
    (h : ∀ k : ℕ, ∃ q : ℝ, (k : ℝ) ≤ q ∧ ∃ y : ℝ → E, ContDiffOn ℝ ∞ y J ∧
      ∀ t ∈ J, HasSpectralPower hA hn q (x t) (y t)) :
    ∃ u : ℕ → ℝ → E, EqOn (u 0) x J ∧
      (∀ k, ∀ t ∈ J, (u k t,u (k+1) t) ∈ A.graph) ∧ ∀ k, ContDiffOn ℝ ∞ (u k) J := by
  have he (k : ℕ) : ∃ y : ℝ → E, ContDiffOn ℝ ∞ y J ∧
      ∀ t ∈ J, HasSpectralPower hA hn k (x t) (y t) := by
    obtain ⟨q,hq,y,hy,h'⟩ := h k
    exact smooth_lower_spectralPower hx hy h' (Nat.cast_nonneg k) hq
  choose u hu hg using he
  refine ⟨u,?_,?_,hu⟩
  · intro t ht
    simpa only [Nat.cast_zero, hasSpectralPower_zero] using hg 0 t ht
  · intro k t ht
    exact spectralPower_tower_graph (u := fun l => u l t) (fun l => hg l t ht) k

end Kirchhoff.Weights
