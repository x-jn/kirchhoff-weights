module

public import Weights.BoundaryRegularGradient
public import Weights.BoundaryRegularTime
public import Weights.BoundaryRegularPlot
public import Weights.BoundaryChart
public import Weights.ConeTrace
public import Weights.DomainInterior
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise spatial and time derivatives on the closed domain

We differentiate relative to the closure. The value of the exterior
extension is immaterial. Continuous representatives are unique there.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory
open scoped ContDiff

variable {d : ℕ} {Ω T : Set (Space d)} {b : Boundary}
  {J : Set ℝ} {f g : Space d → ℝ} {u v : H Ω}

theorem eqOn_closure_of_ae (ho : IsOpen Ω)
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (he : f =ᵐ[μ Ω] g) : EqOn f g (closure Ω) :=
  (Measure.eqOn_open_of_ae_eq he ho (hf.mono subset_closure) (hg.mono subset_closure)).of_subset_closure
     hf hg subset_closure Subset.rfl

namespace BoundaryJet

theorem unique_closure (ho : IsOpen Ω) (hs : SmoothBoundary Ω) :
    UniqueDiffOn ℝ (closure Ω) := by
  apply uniqueDiffOn_closure_of_cones ho
  intro x hx
  obtain ⟨C⟩ := hs.chartAt ho x hx
  exact ⟨C.U,C.subset,C.cone⟩

end BoundaryJet

/-- The negative coordinate Laplacian using the relative differential. -/
def negLapWithin (T : Set (Space d)) (f : Space d → ℝ) (x : Space d) : ℝ :=
  -∑ i, partialDWithin T i (partialDWithin T i f) x

theorem negLapWithin_smooth (ht : UniqueDiffOn ℝ T)
    (hf : ContDiffOn ℝ ∞ f T) : ContDiffOn ℝ ∞ (negLapWithin T f) T :=
  (ContDiffOn.sum (s := Finset.univ)
    (f := fun i => partialDWithin T i (partialDWithin T i f))
    fun i _ => partialDWithin_smooth ht (partialDWithin_smooth ht hf i) i).neg

theorem negLapWithin_eq (ho : IsOpen Ω) (h : Ω ⊆ T) :
    EqOn (negLapWithin T f) (negLap f) Ω := by
  intro x hx
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  rw [partialDWithin_eq ho h hx]
  exact BoundaryJet.partialD_congr ho (fun _ hy => partialDWithin_eq ho h hy i) i hx

/-- The graph equality is the ordinary Poisson equation all the way to
the boundary whenever the two classes have smooth representatives. -/
theorem negLapWithin_of_graph (ho : IsOpen Ω) (hs : SmoothBoundary Ω)
    (h : (u,v) ∈ (laplacian Ω b).graph)
    (he : f =ᵐ[μ Ω] u) (he' : g =ᵐ[μ Ω] v)
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    EqOn (negLapWithin (closure Ω) f) g (closure Ω) := by
  have ht : EqOn (negLap f) g Ω := fun _ hx =>
    pointwise_laplacian ho h he he' (hf.mono subset_closure) (hg.mono subset_closure) hx
  have h' := (negLapWithin_eq ho subset_closure).trans ht
  exact h'.of_subset_closure (negLapWithin_smooth (BoundaryJet.unique_closure ho hs)
    hf).continuousOn hg subset_closure Subset.rfl

variable {F : ℝ × Space d → ℝ} {t : ℝ}

theorem contDiffOn_time_closure (ho : IsOpen Ω) (hs : SmoothBoundary Ω)
    (hu : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ F (J ×ˢ closure Ω)) :
    ContDiffOn ℝ ∞ (fun z => derivWithin (fun s => F (s,z.2)) J z.1)
      (J ×ˢ closure Ω) := by
  have h := hf.fderivWithin (m := ∞) (hu.prod (BoundaryJet.unique_closure ho hs)) (by simp)
  refine (h.clm_apply (contDiffOn_const (c := ((1 : ℝ),(0 : Space d))))).congr ?_
  rintro ⟨s,x⟩ ⟨ht,hx⟩
  exact (BoundaryJet.time_slice hf ht hx).derivWithin (hu s ht)

/-- A strong time derivative with a continuous representative agrees
pointwise with the derivative of the closed-domain solution. -/
theorem time_derivative_on_closure (ho : IsOpen Ω) (hs : SmoothBoundary Ω)
    (hu : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ F (J ×ˢ closure Ω))
    {U : ℝ → H Ω} (hU : ∀ s ∈ J, (fun x => F (s,x)) =ᵐ[μ Ω] U s)
    (ht : t ∈ J) (hd : HasDerivWithinAt U v J t)
    (hg : ContinuousOn g (closure Ω)) (he : g =ᵐ[μ Ω] v)
    {x : Space d} (hx : x ∈ closure Ω) :
    HasDerivWithinAt (fun s => F (s,x)) (g x) J t := by
  let G (s : ℝ) (x : Space d) := derivWithin (fun r => F (r,x)) J s
  have hG (y : Space d) (hy : y ∈ closure Ω) :
      HasDerivWithinAt (fun r => F (r,y)) (G t y) J t :=
    (BoundaryJet.time_slice hf ht hy).differentiableWithinAt.hasDerivWithinAt
  have hrep : G t =ᵐ[μ Ω] v := by
    refine ae_eq_of_hasDerivWithinAt_L2 ht (hu t ht) hU hd ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy using hG y (subset_closure hy)
  have hc : ContinuousOn (G t) (closure Ω) :=
    (smooth_slice (contDiffOn_time_closure ho hs hu hf) ht).continuousOn
  rw [← eqOn_closure_of_ae ho hc hg (hrep.trans he.symm) hx]
  exact hG x hx

end Kirchhoff.Weights.Domains
