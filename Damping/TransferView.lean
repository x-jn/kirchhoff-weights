module

public import Damping.TransferGuide
public import Damping.ArcsExistence
public import Weights.OldCutPeriod

@[expose] public section

/-!
# The ideal comparison on a signed active set

At the start of a return one only identifies the frequencies and
the signed modal pairs. Uniqueness on the closed window identifies
the entire normalized coefficient, without prescribing the behavior
of any continuation after the stopping time.
-/

noncomputable section
namespace Damping.Transfer.View

open Damping.Arcs (stiffness mass IsArc finite_arc_exists_unique)
open Kirchhoff.Modal Kirchhoff.Cascade
open Kirchhoff.Weights.Old
open Set (EqOn Icc)
open Finset

variable {ι κ : Type*} [Fintype κ] {A : Finset ι} {j : κ ↪ ι}
variable {x v : ι → ℝ → ℝ} {ρ : ι → ℝ} {η e : κ → ℝ}
    {β D T : ℝ} {z : State κ}

def project (j : κ ↪ ι) (x v : ι → ℝ → ℝ) (t : ℝ) : State κ :=
  (fun i => x (j i) t, fun i => v (j i) t)

theorem project_stiffness (ha : A = univ.map j) (x v : ι → ℝ → ℝ) (β t : ℝ) :
    stiffness A β x t = coeff β (project j x v t) := by
  rw [ha,stiffness,mass,sum_map]
  rfl

theorem project_solution (ha : A = univ.map j) (hρ : ∀ i, ρ (j i) = η i)
    (h : IsArc A β ρ 0 x v (Icc 0 T)) :
    IsArc univ β η 0 (fun i => x (j i)) (fun i => v (j i)) (Icc 0 T) := by
  intro t ht i _
  have hi := h t ht (j i) (ha.symm ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  rw [hρ,project_stiffness ha x v] at hi
  exact hi

theorem modal_solution (β : ℝ) (η : κ → ℝ) (z : State κ) (T : ℝ) :
    IsArc univ β η 0 (fun i t => (Kirchhoff.Modal.flow β η z t).1 i) (fun i t => (Kirchhoff.Modal.flow β η z t).2 i)
      (Icc 0 T) := by
  intro t _ i _
  have h := hasDerivAt_field_iff.mp (hasDerivAt_flow β η z t)
  refine ⟨(h.1 i).hasDerivWithinAt,?_⟩
  simp only [Pi.zero_apply,mul_zero,zero_mul,sub_zero]
  exact (h.2 i).hasDerivWithinAt


theorem project_flow (hβ : 0 < β) (ha : A = univ.map j) (hρ : ∀ i, ρ (j i) = η i)
    (h : IsArc A β ρ 0 x v (Icc 0 T)) (hz : project j x v 0 = z) :
    EqOn (project j x v) (Kirchhoff.Modal.flow β η z) (Icc 0 T) := by
  subst z
  let q := project j x v 0
  obtain ⟨_,_,_,_,hu⟩ := finite_arc_exists_unique hβ η 0 (fun _ => le_rfl) q.1 q.2 T
  have h₁ := hu _ _ (fun i => ⟨rfl,rfl⟩) (project_solution ha hρ h)
  have h₂ := hu (fun i t => (Kirchhoff.Modal.flow β η q t).1 i)
    (fun i t => (Kirchhoff.Modal.flow β η q t).2 i) (fun _ => by simp)
      (modal_solution β η q T)
  intro t ht
  exact Prod.ext (funext fun i => (h₁ t ht i).1.symm.trans (h₂ t ht i).1)
    (funext fun i => (h₁ t ht i).2.symm.trans (h₂ t ht i).2)

theorem signed_period (hβ : 0 < β) (ha : A = univ.map j) (hρ : ∀ i, ρ (j i) = η i)
    (h : IsArc A β ρ 0 x v (Icc 0 T)) (he : ∀ i, e i^2 = 1)
    (hz : project j x v 0 = reflectPairs e z) (hd : D ∈ Icc 0 T) :
    Period.Close (Period.ofPhysical (stiffness A β x) D) (modalPeriod β η z D) 0 := by
  have hf := project_flow hβ ha hρ h hz
  refine ⟨by change |D-D| ≤ 0; simp,?_⟩
  intro t ht
  have ht' : D*t ∈ Icc 0 T := ⟨mul_nonneg hd.1 ht.1,
    (mul_le_of_le_one_right hd.1 ht.2).trans hd.2⟩
  change |stiffness A β x (D*t) - coeff β (Kirchhoff.Modal.flow β η z (D*t))| ≤ 0
  rw [project_stiffness ha x v,hf ht',flow_reflect he,coeff_reflect he,sub_self,abs_zero]

end Damping.Transfer.View
