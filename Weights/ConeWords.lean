module

public import Weights.ConeGeometry
public import Weights.BoundaryRegularPlot
public import Weights.BoundaryRegularTime

/-!
# Stability of local L² jets under spacetime differentiation

The time derivative is always relative to the prescribed time set.
At an endpoint it is determined by a one-sided limit. No values at
times outside the original interval enter the construction.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.Cone

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

variable {d : ℕ} {Ω T : Set (Space d)} {J : Set ℝ} {F : ℝ × Space d → ℝ}

/-- Inner differentiation appends a letter to the ordered word. -/
theorem append_dir (w : List (Fin d)) (i : Fin d) (f : Space d → ℝ) :
    partialWord w (partialD i f) = partialWord (w ++ [i]) f := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [List.cons_append,partialWord,ih]

def time (J : Set ℝ) (F : ℝ × Space d → ℝ) (p : ℝ × Space d) : ℝ :=
  derivWithin (fun t => F (t,p.2)) J p.1

def coord (i : Fin d) (F : ℝ × Space d → ℝ) (p : ℝ × Space d) : ℝ :=
  partialD i (fun x => F (p.1,x)) p.2

/-- The target T lies between Ω and its closure. It may add just one
boundary point or all of them. Each new point has its own local patch. -/
structure Family (Ω T : Set (Space d)) (J : Set ℝ) (F : ℝ × Space d → ℝ) : Prop where
  isOpen : IsOpen Ω
  convex : Convex ℝ J
  unique : UniqueDiffOn ℝ J
  smooth : ContDiffOn ℝ ∞ F (J ×ˢ Ω)
  inner : Ω ⊆ T
  outer : T ⊆ closure Ω
  patch : ∀ x₀ ∈ T \ Ω, ∃ U, IsOpen U ∧ U ⊆ Ω ∧ LocalCone x₀ Ω U ∧
    ∀ w, L2Plot U J (fun t => partialWord w (fun x => F (t,x)))

theorem Family.full (hΩ : IsOpen Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω))
    (hc : ∀ x₀ ∈ frontier Ω, ∃ U, IsOpen U ∧ U ⊆ Ω ∧ LocalCone x₀ Ω U ∧
      ∀ w, L2Plot U J (fun t => partialWord w (fun x => F (t,x)))) :
    Family Ω (closure Ω) J F :=
  ⟨hΩ,hJ,hJ',hf,subset_closure,Subset.refl _,by rwa [hΩ.frontier_eq] at hc⟩

theorem Family.point (hΩ : IsOpen Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω)) {x₀ : Space d} (hx : x₀ ∈ closure Ω)
    {U : Set (Space d)} (ho : IsOpen U) (hu : U ⊆ Ω) (hc : LocalCone x₀ Ω U)
    (hl : ∀ w, L2Plot U J (fun t => partialWord w (fun x => F (t,x)))) :
    Family Ω (insert x₀ Ω) J F := by
  refine ⟨hΩ,hJ,hJ',hf,subset_insert _ _,insert_subset hx subset_closure,?_⟩
  rintro x ⟨h,hx'⟩
  rcases h with rfl|h
  · exact ⟨U,ho,hu,hc,hl⟩
  · exact (hx' h).elim

theorem Family.dt (h : Family Ω T J F) : Family Ω T J (time J F) := by
  refine ⟨h.isOpen,h.convex,h.unique,
    contDiffOn_derivWithin_time h.isOpen h.unique h.smooth,h.inner,h.outer,?_⟩
  intro x hx
  obtain ⟨U,ho,hu,hc,hl⟩ := h.patch x hx
  refine ⟨U,ho,hu,hc,?_⟩
  intro w
  apply (hl w).derivWithin h.unique
  intro t ht
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  exact hasDerivWithinAt_partialWord h.isOpen h.convex h.unique h.smooth w ht (hu hy)

theorem Family.dx (h : Family Ω T J F) (i : Fin d) : Family Ω T J (coord i F) := by
  refine ⟨h.isOpen,h.convex,h.unique,
    contDiffOn_partialWord_space h.isOpen h.unique h.smooth [i],h.inner,h.outer,?_⟩
  intro x hx
  obtain ⟨U,ho,hu,hc,hl⟩ := h.patch x hx
  refine ⟨U,ho,hu,hc,?_⟩
  intro w
  change L2Plot U J (fun t => partialWord w (partialD i (fun y => F (t,y))))
  simp only [append_dir]
  exact hl _

end Kirchhoff.Weights.Domains.Cone
