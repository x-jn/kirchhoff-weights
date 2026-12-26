module

public import Weights.BoundaryRegularBootstrap
public import Weights.BoundaryRegularGradient
public import Weights.BoundaryRegularNormal
public import Weights.DomainInterior
public import Weights.BoundaryChart
public import Weights.ConeExtension

/-!
# Local L² regularity of every spatial derivative up to the boundary

The only analytic input from the domain is membership of the successive
pairs in the actual operator graph. We transfer the variational estimate
to all orders and apply the local inward-cone argument.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set Filter MeasureTheory
open scoped ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {x₀ : Space d}
  {b : Boundary} {J : Set ℝ} {u : ℕ → ℝ → H Ω} {F : ℕ → ℝ × Space d → ℝ}

namespace BoundaryJet

/-- All ordinary derivatives on one patch, smooth as L² functions of time. -/
theorem tower_patch (C : GraphChart Ω x₀) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (hgraph : ∀ k, ∀ t ∈ J, (u k t,u (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (u k) J)
    (hf : ∀ k, ContDiffOn ℝ ∞ (F k) (J ×ˢ Ω))
    (he : ∀ k t, t ∈ J → (fun x => F k (t,x)) =ᵐ[μ Ω] u k t)
    (ht : ∀ k t, t ∈ J → ∀ x ∈ Ω,
      negLap (fun y => F k (t,y)) x = F (k+1) (t,x)) (w : List (Fin d)) (k : ℕ) :
    L2Plot C.U J (fun t => partialWord w (fun x => F k (t,x))) := by
  obtain ⟨Q,hQ,h0,hoQ,hcQ,hi⟩ := solver_ball C ho hb b
  have hval (l : ℕ) : ContDiffOn ℝ ∞ (fun z => tr C z.2 (u l z.1)) (J ×ˢ Q) :=
    contDiffOn_infty.mpr fun n =>
      tr_tower_finite C ho hb hJ hJ' hQ hoQ hcQ hi n u hgraph hsmooth l
  let f (l : ℕ) (t : ℝ) (x : Space d) := F l (t,x)
  have hfs (l : ℕ) (t : ℝ) (ht' : t ∈ J) : ContDiffOn ℝ ∞ (f l t) Ω :=
    Domains.smooth_slice (hf l) ht'
  have hv (l : ℕ) : L2Plot C.U (J ×ˢ Q) (fun z x => f l z.1 (C.Φ z.2 x)) := by
    refine L2Plot.restrict ?_ C.subset
    refine ⟨_, hval l, fun z hz => ?_⟩
    exact ((chartChange C (hQ hz.2)).R_rep ho hb (he l z.1 hz.1).symm).symm
  have hg (l : ℕ) (i : Fin d) :
      L2Plot C.U (J ×ˢ Q) (fun z x => partialD i (f l z.1) (C.Φ z.2 x)) := by
    have h' := tr_gradient_smooth C ho hb hQ hi (u := u l) (f := u (l+1))
      (le_refl ∞) (hval l) (hval (l+1)) i
    refine L2Plot.restrict ?_ C.subset
    refine ⟨_,h',fun z hz => ?_⟩
    have hw := gradient_weak (lift b (u l z.1) (u (l+1) z.1))
    rw [embedding_lift ho (hgraph l z.1 hz.1)] at hw
    have hrep := gradient_ae_partialD ho hb hw (he l z.1 hz.1) (hfs l z.1 hz.1) i
    exact ((chartChange C (hQ hz.2)).R_rep ho hb hrep.symm).symm
  refine all_partialWord_plots (Φ := C.Φ) (b := C.b) (F := f) ho C.openU
    (hb.subset C.subset) hoQ h0 hJ' C.n ?_ ?_ ?_ ?_ ?_ hfs ?_ hv hg w k
  · exact fun _ _ => congrFun C.origin _
  · exact fun p hp _ hx => C.maps p (hQ hp) (C.subset hx)
  · exact fun i => (C.smoothCoeff i).mono (prod_mono hQ Subset.rfl)
  · exact fun p hp => C.normal p (hQ hp)
  · exact fun i p hp => C.tangent i p (hQ hp)
  · exact fun l t h _ hx => ht l t h _ hx

end BoundaryJet

/-- A prescribed interior representative can be extended with all time
and spatial derivatives to the closed domain. -/
theorem extend_smooth_tower (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (hgraph : ∀ k, ∀ t ∈ J, (u k t,u (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (u k) J)
    (hf : ∀ k, ContDiffOn ℝ ∞ (F k) (J ×ˢ Ω))
    (he : ∀ k t, t ∈ J → (fun x => F k (t,x)) =ᵐ[μ Ω] u k t)
    (ht : ∀ k t, t ∈ J → ∀ x ∈ Ω,
      negLap (fun y => F k (t,y)) x = F (k+1) (t,x)) :
    ∃ G : ℕ → ℝ × Space d → ℝ, (∀ k, ContDiffOn ℝ ∞ (G k) (J ×ˢ closure Ω)) ∧
      ∀ k, EqOn (G k) (F k) (J ×ˢ Ω) := by
  have h (k : ℕ) : ∃ G : ℝ × Space d → ℝ,
      ContDiffOn ℝ ∞ G (J ×ˢ closure Ω) ∧ EqOn G (F k) (J ×ˢ Ω) := by
    refine extend_of_cones ho hJ hJ' (hf k) ?_
    intro y hy
    obtain ⟨C⟩ := hs.chart ho hb y hy
    exact ⟨C.U,C.openU,C.subset,C.cone,
      fun w => BoundaryJet.tower_patch C ho hb hJ hJ' hgraph hsmooth hf he ht w k⟩
  choose G hG h' using h
  exact ⟨G,hG,h'⟩

end Kirchhoff.Weights.Domains
