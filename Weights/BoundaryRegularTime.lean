module

public import Weights.BoundaryRegular
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Topology

/-!
# Time differentiation for spatial jets

At either endpoint we use the relative differential on the product. Mixed
derivatives there commute by continuity from interior times. The spatial
factor is open throughout.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set Filter
open scoped ContDiff Topology

variable {d : ℕ} {J : Set ℝ} {Ω : Set (Space d)} {F : ℝ × Space d → ℝ}
  {t : ℝ} {x : Space d}

namespace BoundaryJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {f g : E → ℝ} {z : E}

private def step (S : Set E) (v : E) (f : E → ℝ) (z : E) :=
  fderivWithin ℝ f S z v

private theorem step_smooth (hu : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) (v : E) :
    ContDiffOn ℝ ∞ (step S v f) S :=
  (hf.fderivWithin hu (by simp)).clm_apply contDiffOn_const

private theorem step_congr (h : EqOn f g S) (v : E) :
    EqOn (step S v f) (step S v g) S := by
  intro z hz
  unfold step
  rw [fderivWithin_congr' h hz]

private theorem step_comm (hu : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) (hz : z ∈ S)
    (hi : z ∈ closure (interior S)) (v w : E) :
    step S v (step S w f) z = step S w (step S v f) z := by
  have h := (hf.fderivWithin (m := ∞) hu (by simp)).differentiableOn (by simp) z hz
  have hc (u : E) : DifferentiableWithinAt ℝ (fun _ : E => u) S z :=
    differentiableWithinAt_const _
  unfold step
  rw [fderivWithin_clm_apply (hu z hz) h (hc w),
      fderivWithin_clm_apply (hu z hz) h (hc v)]
  simpa using (hf z hz).isSymmSndFDerivWithinAt (by simp) hu hi hz v w

/-- A relative derivative in the time direction agrees with differentiating
the scalar time slice. -/
theorem time_slice (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω)) (ht : t ∈ J) (hx : x ∈ Ω) :
    HasDerivWithinAt (fun s => F (s,x))
      (fderivWithin ℝ F (J ×ˢ Ω) (t,x) (1,0)) J t := by
  have h := (hf.differentiableOn (by simp) (t,x) ⟨ht,hx⟩).hasFDerivWithinAt
  have hm : MapsTo (fun s => (s,x)) J (J ×ˢ Ω) := fun _ hs => ⟨hs,hx⟩
  exact (h.comp t (hasFDerivAt_prodMk_left t x).hasFDerivWithinAt hm).hasDerivWithinAt

private theorem time_eq (hu : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω)) :
    EqOn (fun p => derivWithin (fun s => F (s,p.2)) J p.1)
      (step (J ×ˢ Ω) (1,0) F) (J ×ˢ Ω) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  exact (time_slice hf ht hx).derivWithin (hu t ht)

private theorem space_eq (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω)) (i : Fin d) :
    EqOn (fun p => partialD i (fun y => F (p.1,y)) p.2)
      (step (J ×ˢ Ω) (0,dir i) F) (J ×ˢ Ω) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have h := (hf.differentiableOn (by simp) (t,x) ⟨ht,hx⟩).hasFDerivWithinAt
  have h' := h.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
    (show ∀ᶠ y in 𝓝 x, (t,y) ∈ J ×ˢ Ω from
      mem_of_superset (ho.mem_nhds hx) fun _ hy => ⟨ht,hy⟩)
  change fderiv ℝ (F ∘ fun y => (t,y)) x (dir i) = _
  rw [h'.fderiv]
  rfl

theorem mem_closure_interior_time (hJ : Convex ℝ J) (hu : UniqueDiffOn ℝ J)
    (ht : t ∈ J) : t ∈ closure (interior J) := by
  have : (𝓝[J \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp (hu t ht).accPt
  have hne : (J \ {t}).Nonempty :=
    Filter.nonempty_of_mem (self_mem_nhdsWithin : J \ {t} ∈ 𝓝[J \ {t}] t)
  obtain ⟨s, hs, hn⟩ := hne
  have h : J.Nontrivial := ⟨s, hs, t, ht, hn⟩
  rw [hJ.closure_interior_eq_closure_of_nonempty_interior
    (hJ.nontrivial_iff_nonempty_interior.mp h)]
  exact subset_closure ht

end BoundaryJet

open BoundaryJet

theorem contDiffOn_derivWithin_time (ho : IsOpen Ω) (hu : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω)) :
    ContDiffOn ℝ ∞ (fun p => derivWithin (fun s => F (s,p.2)) J p.1) (J ×ˢ Ω) :=
  (step_smooth (hu.prod ho.uniqueDiffOn) hf _).congr (time_eq hu hf)

theorem contDiffOn_partialWord_space (ho : IsOpen Ω) (hu : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω)) (w : List (Fin d)) :
    ContDiffOn ℝ ∞ (fun p => partialWord w (fun y => F (p.1,y)) p.2) (J ×ˢ Ω) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact (step_smooth (hu.prod ho.uniqueDiffOn) ih _).congr (space_eq ho ih i)

theorem derivWithin_time_partialD (ho : IsOpen Ω) (hJ : Convex ℝ J)
    (hu : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω))
    (i : Fin d) (ht : t ∈ J) (hx : x ∈ Ω) :
    derivWithin (fun s => partialD i (fun y => F (s,y)) x) J t =
      partialD i (fun y => derivWithin (fun s => F (s,y)) J t) x := by
  have hm : (t,x) ∈ J ×ˢ Ω := ⟨ht,hx⟩
  have hi : (t,x) ∈ closure (interior (J ×ˢ Ω)) := by
    rw [interior_prod_eq, closure_prod_eq, ho.interior_eq]
    exact ⟨mem_closure_interior_time hJ hu ht, subset_closure hx⟩
  have hg : ContDiffOn ℝ ∞ (fun p => partialD i (fun y => F (p.1,y)) p.2) (J ×ˢ Ω) :=
    contDiffOn_partialWord_space ho hu hf [i]
  have hh := contDiffOn_derivWithin_time ho hu hf
  exact (time_eq hu hg hm).trans <| (step_congr (space_eq ho hf i) _ hm).trans <|
    (step_comm (hu.prod ho.uniqueDiffOn) hf hm hi _ _).trans <|
    (step_congr (time_eq hu hf) _ hm).symm.trans (space_eq ho hh i hm).symm

theorem hasDerivWithinAt_partialWord (ho : IsOpen Ω) (hJ : Convex ℝ J)
    (hu : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω))
    (w : List (Fin d)) (ht : t ∈ J) (hx : x ∈ Ω) :
    HasDerivWithinAt (fun s => partialWord w (fun y => F (s,y)) x)
      (partialWord w (fun y => derivWithin (fun s => F (s,y)) J t) x) J t := by
  induction w generalizing x with
  | nil =>
    exact (time_slice hf ht hx).differentiableWithinAt.hasDerivWithinAt
  | cons i w ih =>
    have h := (time_slice (contDiffOn_partialWord_space ho hu hf (i :: w)) ht hx)
    have he : (fun y => derivWithin (fun s => partialWord w (fun z => F (s,z)) y) J t)
        =ᶠ[𝓝 x] partialWord w (fun y => derivWithin (fun s => F (s,y)) J t) :=
      mem_of_superset (ho.mem_nhds hx) (fun _ hy => (ih hy).derivWithin (hu t ht))
    have hd := derivWithin_time_partialD ho hJ hu
      (contDiffOn_partialWord_space ho hu hf w) i ht hx
    change derivWithin (fun s => partialWord (i :: w) (fun y => F (s,y)) x) J t =
      fderiv ℝ (fun y => derivWithin (fun s => partialWord w (fun z => F (s,z)) y) J t)
        x (dir i) at hd
    rw [he.fderiv_eq] at hd
    rw [← show derivWithin (fun s => partialWord (i :: w) (fun y => F (s,y)) x) J t =
        partialWord (i :: w) (fun y => derivWithin (fun s => F (s,y)) J t) x from hd]
    exact h.differentiableWithinAt.hasDerivWithinAt

end Kirchhoff.Weights.Domains
