module

public import Weights.ClusterExternal
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Drift identities for the active parameter

The derivative of the second component depends only on the
external flux and the damping of the active central modes. The
damping of every other mode cancels.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β t : ℝ} {p : Packets σ r} {Z : ℝ → Packets σ r} {J : Set ℝ}

theorem OnArc.central_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (j : ι) :
    HasDerivWithinAt (fun u => (central (Z u) j).1)
      ((central p j).1 * (central (Z t) j).2) J t ∧
    HasDerivWithinAt (fun u => (central (Z u) j).2)
      (-(central p j).1 * coefficient ν β (Z t) * (central (Z t) j).1 -
       (central p j).2 * (central (Z t) j).2) J t := by
  have hd := h.pointwise ht j (centre σ r j)
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd⟩

theorem OnArc.activeX_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (A : Finset ι) :
    HasDerivWithinAt (fun u => activeX A (central (Z u))) (activeFlux A (central p)
      (central (Z t))) J t := by
  unfold activeX activeFlux
  refine HasDerivWithinAt.fun_sum (A := fun j u => (central (Z u) j).1 ^ 2) ?_
  intro j _
  simpa using (h.central_deriv ht j).1.fun_pow 2

theorem OnArc.activeV_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (A : Finset ι) :
    HasDerivWithinAt (fun u => activeV A (central (Z u)))
      (-coefficient ν β (Z t) * activeFlux A (central p) (central (Z t)) -
        activeRate A (central p) (central (Z t))) J t := by
  unfold activeV activeRate activeFlux
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
  refine HasDerivWithinAt.fun_sum (A := fun j u => (central (Z u) j).2 ^ 2) ?_
  intro j _
  refine ((h.central_deriv ht j).2.fun_pow 2).congr_deriv ?_
  norm_num
  ring

theorem OnArc.reading_fst_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (A : Finset ι) :
    HasDerivWithinAt (fun u => (reading ν A β (Z u)).1)
      (externalFlux ν A p (Z t)) J t := by
  simp_rw [reading_fst]
  exact (h.coefficient_deriv ht).sub (h.activeX_deriv ht A)

theorem OnArc.reading_snd_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (A : Finset ι) :
    HasDerivWithinAt (fun u => (reading ν A β (Z u)).2)
      (externalFlux ν A p (Z t) * activeX A (central (Z t)) -
        activeRate A (central p) (central (Z t))) J t := by
  have hx := h.activeX_deriv ht A
  have hv := h.activeV_deriv ht A
  have hf := h.reading_fst_deriv ht A
  have he := hv.add ((hf.mul hx).add ((hx.fun_pow 2).const_mul (1/2)))
  simp_rw [reading_snd]
  refine he.congr_deriv ?_
  rw [reading_fst]
  norm_num
  ring

theorem OnArc.reading_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (A : Finset ι) :
    HasDerivWithinAt (fun u => reading ν A β (Z u))
      (externalFlux ν A p (Z t), externalFlux ν A p (Z t) * activeX A (central (Z t)) -
        activeRate A (central p) (central (Z t))) J t :=
  (h.reading_fst_deriv ht A).prodMk (h.reading_snd_deriv ht A)

end Kirchhoff.Weights.Cluster
