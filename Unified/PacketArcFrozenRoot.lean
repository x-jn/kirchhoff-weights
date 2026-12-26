module

public import Unified.PacketArcRoot
public import Weights.ClusterExternal

@[expose] public section

/-!
# Exact initial agreement for the newly introduced edge

The frozen parameters are the measured parameters, including the
contribution of the active spectral deviations. The kinetic part of
their energy is exactly that of the marked active velocities. The
velocity sign, after removing the small spectral mean, selects the
correct square root.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (start start_low start_other)
open scoped Classical

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {A : Finset ι} {low : ι} {i : J} {e : J → ι}
    {z : ι → Pair} {x : Modal.Mark.Chart J} {β E θ δ : ℝ}

theorem centre_sign {v μ : ℝ} (hθ : |θ| = 1) (hs : δ ≤ θ*(v+μ)) (hm : |μ| ≤ δ) :
    0 ≤ θ*v := by
  have h : θ*μ ≤ δ := (le_abs_self _).trans (by rw [abs_mul,hθ,one_mul]; exact hm)
  rw [mul_add] at hs
  linarith only [h,hs]

omit [Fintype ι] in
theorem SectionIndex.frozen_margin (b : SectionIndex A low i e)
    (u : ChartAt low i e (replaceV low z 0) x)
    (hE : E = activeV A z + potential β (activeX A z)) :
    Modal.Mark.margin β E 0 0 i x = (z low).2^2 := by
  have hl : low ∈ A := b.marked ▸ b.active i
  have hx := b.squares u Prod.fst rfl
  have hv := b.squares u Prod.snd rfl
  have he : activeV A z - (∑ j ∈ A, (replaceV low z 0 j).2^2) = (z low).2^2 := by
    rw [activeV,← sum_sub_distrib,sum_eq_single_of_mem low hl]
    · simp [replaceV]
    intro j _ hj
    simp [replaceV,hj]
  rw [Modal.Mark.margin]
  dsimp only
  rw [hx,hv,hE,← he]
  change _ + potential β (activeX A z) + 0 - _ - β * (activeX A z - 0) -
      (activeX A z - 0)^2 / 2 = _
  unfold potential
  ring


omit [Fintype ι] in
theorem SectionIndex.frozen (b : SectionIndex A low i e)
    (u : ChartAt low i e (replaceV low z 0) x)
    (hE : E = activeV A z + potential β (activeX A z))
    (hθ : |θ| = 1) (hs : 0 ≤ θ*(z low).2) :
    projected e z = start i θ β E x := by
  have hs' : θ^2 = 1 := by rw [← sq_abs,hθ,one_pow]
  have hv : θ * Real.sqrt (Modal.Mark.margin β E 0 0 i x) = (z low).2 := by
    rw [b.frozen_margin u hE,Real.sqrt_sq_eq_abs]
    have h : |(z low).2| = θ*(z low).2 := by
      simpa only [abs_mul,hθ,one_mul] using abs_of_nonneg hs
    rw [h,← mul_assoc,← sq,hs',one_mul]
  have hh (j : J) (hj : j ≠ i) : z (e j) = x j := by
    have hn : e j ≠ low := by rw [← b.marked]; exact fun he => hj (b.injective he)
    simpa only [replaceV,ite_eq_right hn,Prod.mk.eta] using u.read j hj
  have hz : (z low).1 = 0 := congrArg Prod.fst u.zero
  apply Prod.ext
  · funext j
    by_cases hj : j = i
    · subst j
      simp only [projected,b.marked,hz,(start_low i θ β E x).1]
    exact congrArg Prod.fst ((hh j hj).trans (start_other θ β E x hj).symm)
  funext j
  by_cases hj : j = i
  · subst j
    simp only [projected,b.marked,(start_low i θ β E x).2,hv]
  exact congrArg Prod.snd ((hh j hj).trans (start_other θ β E x hj).symm)

variable {σ : ι → Param} {r : ι → ℝ} {Z : Packets σ r}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]

theorem SectionIndex.reading (b : SectionIndex A low i e)
    (u : ChartAt low i e (replaceV low (central Z) 0) x)
    (hθ : |θ| = 1) (hs : 0 ≤ θ*(central Z low).2) :
    projected e (central Z) =
      start i θ (reading ν A β Z).1 (reading ν A β Z).2 x :=
  b.frozen u (reading_snd _ _ _ _) hθ hs

end Kirchhoff.Weights.Cluster
