module

public import Weights.BoundaryRegular

/-!
# Ordinary derivatives of the interior equation

We keep the equalities local. No differentiability of a zero extension is
used, even for Dirichlet data.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set Filter
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {x : Space d} {f g : Space d → ℝ}

theorem partialD_smooth (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin d) :
    ContDiffOn ℝ ∞ (partialD i f) Ω :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

theorem partialWord_smooth (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (w : List (Fin d)) : ContDiffOn ℝ ∞ (partialWord w f) Ω := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact partialD_smooth ho ih i

theorem partialD_congr (ho : IsOpen Ω) (h : EqOn f g Ω)
    (i : Fin d) : EqOn (partialD i f) (partialD i g) Ω := by
  intro x hx
  have hh : f =ᶠ[𝓝 x] g := mem_of_superset (ho.mem_nhds hx) (fun _ hy => h hy)
  unfold partialD
  rw [hh.fderiv_eq]

theorem partialD_comm (hf : ContDiffAt ℝ ∞ f x) (i j : Fin d) :
    partialD i (partialD j f) x = partialD j (partialD i f) x := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h' (k : Fin d) : DifferentiableAt ℝ (fun _ : Space d => dir k) x :=
    differentiableAt_const _
  unfold partialD
  rw [fderiv_clm_apply h (h' j), fderiv_clm_apply h (h' i)]
  simpa using (hf.isSymmSndFDerivAt (by simp)).eq (dir i) (dir j)

theorem partialD_negLap (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (i : Fin d) : EqOn (partialD i (negLap f)) (negLap (partialD i f)) Ω := by
  intro x hx
  have h (j : Fin d) := partialD_smooth ho hf j
  have h' (j : Fin d) (_ : j ∈ Finset.univ) :
      DifferentiableAt ℝ (partialD j (partialD j f)) x :=
    ((partialD_smooth ho (h j) j).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ (fun y => -∑ j, partialD j (partialD j f) y) x (dir i) =
    -∑ j, partialD j (partialD j (partialD i f)) x
  rw [fderiv_fun_neg, fderiv_fun_sum h']
  change -((∑ j, fderiv ℝ (partialD j (partialD j f)) x) (dir i)) = _
  rw [sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change partialD i (partialD j (partialD j f)) x = _
  rw [partialD_comm ((h j).contDiffAt (ho.mem_nhds hx)) i j]
  exact partialD_congr ho
    (fun _ hy => partialD_comm (hf.contDiffAt (ho.mem_nhds hy)) i j) j hx

/-- Every coordinate word satisfies the differentiated Poisson equation. -/
theorem negLap_partialWord (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (h : EqOn (negLap f) g Ω) (w : List (Fin d)) :
    EqOn (negLap (partialWord w f)) (partialWord w g) Ω := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    exact (partialD_negLap ho (partialWord_smooth ho hf w) i).symm.trans
      (partialD_congr ho ih i)

end Kirchhoff.Weights.Domains.BoundaryJet
