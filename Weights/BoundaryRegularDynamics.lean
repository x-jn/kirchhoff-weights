module

public import Weights.BoundaryRegularStrain
public import Weights.BoundaryRegularPlot
public import Weights.BoundaryRegularTime
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Time derivatives and the damping term as smooth representatives

This applies on the open domain as well as on its closure. The damping
image has a smooth representative by the equation itself, so no additional
regularity of the symbol is required.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω S : Set (Space d)} {J : Set ℝ}
  {F G : ℝ × Space d → ℝ} {u g v a w : ℝ → H Ω}

namespace BoundaryJet

def timeD (J : Set ℝ) (F : ℝ × Space d → ℝ) (z : ℝ × Space d) : ℝ :=
  derivWithin (fun s => F (s,z.2)) J z.1

theorem timeD_smooth (hJ : UniqueDiffOn ℝ J) (hS : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ S)) :
    ContDiffOn ℝ ∞ (timeD J F) (J ×ˢ S) := by
  have h := hf.fderivWithin (m := ∞) (hJ.prod hS) (by simp)
  refine (h.clm_apply (contDiffOn_const (c := ((1 : ℝ),(0 : Space d))))).congr ?_
  rintro ⟨s,x⟩ ⟨ht,hx⟩
  exact (time_slice hf ht hx).derivWithin (hJ s ht)

theorem timeD_deriv (hf : ContDiffOn ℝ ∞ F (J ×ˢ S))
    {t : ℝ} (ht : t ∈ J) {x : Space d} (hx : x ∈ S) :
    HasDerivWithinAt (fun s => F (s,x)) (timeD J F (t,x)) J t :=
  (time_slice hf ht hx).differentiableWithinAt.hasDerivWithinAt

theorem timeD_rep (ho : IsOpen Ω) (hsub : Ω ⊆ S) (hJ : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ S)) (he : ∀ t ∈ J, (fun x => F (t,x)) =ᵐ[μ Ω] u t)
    (hd : ∀ t ∈ J, HasDerivWithinAt u (v t) J t) (t : ℝ) (ht : t ∈ J) :
    (fun x => timeD J F (t,x)) =ᵐ[μ Ω] v t := by
  refine ae_eq_of_hasDerivWithinAt_L2 ht (hJ t ht) he (hd t ht) ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy using timeD_deriv hf ht (hsub hy)

end BoundaryJet

open BoundaryJet

theorem spacetime_representatives (ho : IsOpen Ω) (hsub : Ω ⊆ S)
    (hJ : UniqueDiffOn ℝ J) (hS : UniqueDiffOn ℝ S)
    (hu : ContDiffOn ℝ ∞ u J) (hg : ContDiffOn ℝ ∞ g J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ S)) (hG : ContDiffOn ℝ ∞ G (J ×ˢ S))
    (he : ∀ t ∈ J, (fun x => F (t,x)) =ᵐ[μ Ω] u t)
    (he' : ∀ t ∈ J, (fun x => G (t,x)) =ᵐ[μ Ω] g t)
    (hv : ∀ t ∈ J, HasDerivWithinAt u (v t) J t)
    (ha : ∀ t ∈ J, HasDerivWithinAt v (a t) J t)
    (heq : ∀ t ∈ J, a t + (2 : ℝ) • w t + (1 + ⟪g t,u t⟫) • g t = 0) :
    ∃ V A W : ℝ × Space d → ℝ, ContDiffOn ℝ ∞ V (J ×ˢ S) ∧
      ContDiffOn ℝ ∞ A (J ×ˢ S) ∧ ContDiffOn ℝ ∞ W (J ×ˢ S) ∧
      ∀ t ∈ J, (fun x => V (t,x)) =ᵐ[μ Ω] v t ∧ (fun x => A (t,x)) =ᵐ[μ Ω] a t ∧
        (fun x => W (t,x)) =ᵐ[μ Ω] w t ∧ ∀ x ∈ S,
          HasDerivWithinAt (fun s => F (s,x)) (V (t,x)) J t ∧
          HasDerivWithinAt (fun s => V (s,x)) (A (t,x)) J t ∧
          A (t,x) + 2 * W (t,x) + (1 + ⟪g t,u t⟫) * G (t,x) = 0 := by
  let V := timeD J F
  let A := timeD J V
  let c (t : ℝ) : ℝ := 1 + ⟪g t,u t⟫
  let W (z : ℝ × Space d) : ℝ := -(A z + c z.1 * G z) / 2
  have hV := timeD_smooth hJ hS hf
  have hA := timeD_smooth hJ hS hV
  have hc : ContDiffOn ℝ ∞ c J := contDiffOn_const.add (hg.inner ℝ hu)
  have hc' : ContDiffOn ℝ ∞ (fun z => c z.1) (J ×ˢ S) :=
    hc.comp contDiffOn_fst (fun _ hz => hz.1)
  have hW : ContDiffOn ℝ ∞ W (J ×ˢ S) := (hA.add (hc'.mul hG)).neg.div_const 2
  have heV := timeD_rep ho hsub hJ hf he hv
  have heA := timeD_rep ho hsub hJ hV heV ha
  refine ⟨V,A,W,hV,hA,hW,fun t ht => ⟨heV t ht,heA t ht,?_,?_⟩⟩
  · have h := strong_equation_ae (w := w t) (heA t ht) EventuallyEq.rfl (he' t ht)
      (heq t ht)
    filter_upwards [h] with x hx
    change A (t,x) + 2 * w t x + c t * G (t,x) = 0 at hx
    change -(A (t,x) + c t * G (t,x)) / 2 = w t x
    linarith
  · intro x hx
    refine ⟨timeD_deriv hf ht hx,timeD_deriv hV ht hx,?_⟩
    change A (t,x) + 2 * (-(A (t,x) + c t * G (t,x)) / 2) + c t * G (t,x) = 0
    ring

end Kirchhoff.Weights.Domains
