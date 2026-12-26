module

public import Weights.DomainResolvent
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Time differentiation and arithmetic in graph towers

Differentiate after applying the bounded shifted inverse. This works
within a half-open time interval, including the initial instant.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Filter Set Function Topology
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {J : Set ℝ} {t : ℝ} {X : ℕ → ℝ → E}

def Tower (A : E →ₗ.[ℝ] E) (J : Set ℝ) (X : ℕ → ℝ → E) : Prop :=
  (∀ j, ∀ t ∈ J, (X j t,X (j+1) t) ∈ A.graph) ∧ ∀ j, ContDiffOn ℝ ∞ (X j) J

def timeDerivative (J : Set ℝ) (X : ℕ → ℝ → E) : ℕ → ℝ → E :=
  fun j => derivWithin (X j) J

omit [CompleteSpace E] in
theorem Tower.hasDerivWithinAt (h : Tower A J X) (ht : t ∈ J) (j : ℕ) :
    HasDerivWithinAt (X j) (timeDerivative J X j t) J t :=
  ((h.2 j).differentiableOn (by simp) _ ht).hasDerivWithinAt

theorem Tower.timeDerivative (h : Tower A J X) (hA : IsSelfAdjoint A)
    (hn : OperatorNonnegative A) (hJ : UniqueDiffOn ℝ J) :
    Tower A J (timeDerivative J X) := by
  constructor
  · intro j t ht
    have he (s : ℝ) (hs : s ∈ J) := (shiftedInverse_graph hA hn _ _).mp (h.1 j s hs)
    have hd := (shiftedInverse hA hn).hasFDerivAt.comp_hasDerivWithinAt t
      (HasDerivWithinAt.add (h.hasDerivWithinAt ht (j+1)) (h.hasDerivWithinAt ht j))
    apply (shiftedInverse_graph hA hn _ _).mpr
    exact ((hd.congr (f₁ := X j) (fun s hs => (he s hs).symm)
      (he t ht).symm).derivWithin (hJ t ht)).symm
  · intro j
    exact (h.2 j).derivWithin hJ (by simp)

omit [CompleteSpace E] in
theorem Tower.shift (h : Tower A J X) : Tower A J (fun j => X (j+1)) :=
  ⟨fun j => h.1 (j+1),fun j => h.2 (j+1)⟩

omit [CompleteSpace E] in
theorem Tower.add {Y : ℕ → ℝ → E} (h : Tower A J X) (k : Tower A J Y) :
    Tower A J (fun j t => X j t + Y j t) :=
  ⟨fun j t ht => A.graph.add_mem (h.1 j t ht) (k.1 j t ht),
    fun j => (h.2 j).add (k.2 j)⟩

omit [CompleteSpace E] in
theorem Tower.smul {c : ℝ → ℝ} (h : Tower A J X) (hc : ContDiffOn ℝ ∞ c J) :
    Tower A J (fun j t => c t • X j t) :=
  ⟨fun j t ht => A.graph.smul_mem (c t) (h.1 j t ht),fun j => hc.smul (h.2 j)⟩

def stiffness (X : ℕ → ℝ → E) (t : ℝ) : ℝ := 1 + ⟪X 1 t,X 0 t⟫

omit [CompleteSpace E] in
theorem Tower.smooth_stiffness (h : Tower A J X) : ContDiffOn ℝ ∞ (stiffness X) J :=
  contDiffOn_const.add ((h.2 1).inner ℝ (h.2 0))

def dampingTower (X Z : ℕ → ℝ → E) (j : ℕ) (t : ℝ) : E :=
  (-(1/2) : ℝ) • (Z j t + stiffness X t • X (j+1) t)

omit [CompleteSpace E] in
theorem Tower.damping {Z : ℕ → ℝ → E} (h : Tower A J X) (k : Tower A J Z) :
    Tower A J (dampingTower X Z) :=
  (k.add (h.shift.smul h.smooth_stiffness)).smul contDiffOn_const

omit [CompleteSpace E] in
theorem dampingTower_zero {Z : ℕ → ℝ → E} {w : E}
    (heq : Z 0 t + (2:ℝ) • w + stiffness X t • X 1 t = 0) :
    dampingTower X Z 0 t = w := by
  rw [add_right_comm] at heq
  change (-(1/2) : ℝ) • (Z 0 t + stiffness X t • X 1 t) = w
  rw [eq_neg_of_add_eq_zero_left heq,smul_neg,smul_smul]
  norm_num

omit [CompleteSpace E] in
theorem first_second (hJ : UniqueDiffOn ℝ J)
    {Q Z : ℝ → E} (hQ : ∀ t ∈ J, HasDerivWithinAt (X 0) (Q t) J t)
    (hZ : ∀ t ∈ J, HasDerivWithinAt Q (Z t) J t) (ht : t ∈ J) :
    timeDerivative J X 0 t = Q t ∧
      timeDerivative J (timeDerivative J X) 0 t = Z t := by
  have hq (s : ℝ) (hs : s ∈ J) : timeDerivative J X 0 s = Q s :=
    (hQ s hs).derivWithin (hJ s hs)
  exact ⟨hq _ ht, ((hZ t ht).congr hq (hq t ht)).derivWithin (hJ t ht)⟩

end Kirchhoff.Weights.Domains.Chart
