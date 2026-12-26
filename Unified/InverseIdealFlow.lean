module

public import Damping.ArcsFlow
public import Damping.ArcsMotion
public import Damping.ArcsSample
public import Kirchhoff.Dynamics.Columns

@[expose] public section

/-!
# Identifying the ideal dynamics on relabelled coordinates

A finite active system on labels is pulled back to the ambient
space of a cut. Uniqueness on a closed interval gives the full
motion, even if the data are only defined through that interval.
The undamped transmission matrix is identified on the same arc.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Ideal

open Damping.Arcs Set

variable {ι : Type} [Fintype ι] {L : Type} {A : Finset L} {β H T s : ℝ}
    {y w : L → ℝ → ℝ} {η : L → ℝ} {z : Modal.State ι} {h : ι → ℝ}

def pull (e : ι ≃ ↥A) (y w : L → ℝ → ℝ) (t : ℝ) : Modal.State ι :=
  (fun j => y (e j).val t,fun j => w (e j).val t)

theorem pull_coeff (e : ι ≃ ↥A) (β : ℝ) (y w : L → ℝ → ℝ) (t : ℝ) :
    Modal.coeff β (pull e y w t) = stiffness A β y t := by
  refine congrArg (β + ·) ?_
  exact (e.sum_comp (fun i => y i.val t ^ 2)).trans
    (Finset.sum_coe_sort A (fun l => y l t ^ 2))

variable {e : ι ≃ ↥A}


theorem pull_flow (b : Bounded A β H T 0 0 η 0 y w)
    (he : ∀ j, η (e j).val = h j) (hi : pull e y w 0 = z) :
    EqOn (pull e y w) (Modal.flow β h z) (Icc 0 T) := by
  have hu : Solves (Modal.field β h) (pull e y w) (Icc 0 T) := by
    intro t ht
    have hx : HasDerivWithinAt (fun u => (pull e y w u).1)
        (Modal.field β h (pull e y w t)).1 (Icc 0 T) t := by
      apply hasDerivWithinAt_pi.mpr
      intro j
      have hj := (b.sol t ht (e j).val (e j).property).1
      rw [he] at hj
      exact hj
    have hv : HasDerivWithinAt (fun u => (pull e y w u).2)
        (Modal.field β h (pull e y w t)).2 (Icc 0 T) t := by
      apply hasDerivWithinAt_pi.mpr
      intro j
      have hj := (b.sol t ht (e j).val (e j).property).2
      simp only [he,Pi.zero_apply,mul_zero,zero_mul,sub_zero,← pull_coeff e β y w] at hj
      exact hj
    exact hx.prodMk hv
  exact hu.unique (fun t _ => (Modal.hasDerivAt_flow β h z t).hasDerivWithinAt)
    (Modal.contDiff_field β h 1) (hi.trans (Modal.flow_zero ..).symm)


theorem passive_operator {c : ℝ → ℝ} (hc : Continuous c) (hs : 0 ≤ s)
    (ha : ∀ t ∈ Icc 0 s, c t = Modal.coeff β (Modal.flow β h z t)) (ρ : ℝ) :
    Modal.passiveTransfer β h z ρ s = Oop 0 c ρ s := by
  apply ContinuousLinearMap.ext
  intro p
  let u := Modal.passiveColumn β h z ρ p
  have hu : ∀ t ∈ Icc 0 s, Damping.Transfer.ReducedAt (Icc 0 s) ρ 0 c
      (fun a => (u a).1) (fun a => (u a).2) t := by
    intro t ht
    obtain ⟨hx,hv⟩ := Modal.passiveColumn_solves β h z ρ p 0 s t
      (by rwa [uIcc_of_le hs])
    simp only [Damping.Transfer.ReducedAt,ha t ht,zero_mul,add_zero,sub_zero]
    exact ⟨hx.hasDerivWithinAt,hv.hasDerivWithinAt⟩
  have ha' := Damping.Transfer.reduced_identify hc hs hu (show (0:ℝ) = ρ*0 by ring)
  rw [Modal.passiveTransfer_apply]
  simpa only [u,Modal.passiveColumn_zero,Oop,Rop,mul_zero,neg_zero,zero_mul,Real.exp_zero,
    one_smul,Prod.mk.eta] using ha'


theorem pull_operator (b : Bounded A β H T 0 0 η 0 y w)
    (he : ∀ j, η (e j).val = h j) (hi : pull e y w 0 = z)
    (hs : s ∈ Icc 0 T) (ρ : ℝ) :
    Modal.passiveTransfer β h z ρ s = Oop 0 (curve A β T y) ρ s := by
  refine passive_operator b.continuous hs.1 (fun t ht => ?_) ρ
  have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hs.2⟩
  rw [curve,extend_eq _ ht',← pull_flow b he hi ht',pull_coeff]

end Kirchhoff.Unified.Stage.Ideal
