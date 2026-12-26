module

public import Damping.TransferRow

@[expose] public section

/-!
# The comparison on one frozen step

Both the initial state and the prescribed reference hit are obtained
from the continued cut in the active chart. The full derivative of
the coefficient does not enter the entry estimate.
-/

noncomputable section
namespace Damping.Transfer.Modal.Row

open Damping.Arcs
open Kirchhoff.Weights.Old
open Set (Icc Ioo)
open Finset

variable {ι : Type*} {Q : Set (ℝ × ℝ)} {A : Finset ι} {w : Row ι}
    {C T J m D δ : ℝ}

theorem active (ha : A = univ.map w.place) (i : Fin w.size) : w.place i ∈ A :=
  ha.symm ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩

namespace Regular

variable (h : w.Regular Q C T J m D δ)
include h

theorem event (q : Q) : Transverse (w.arc q) w.entry w.exit D δ (w.time q) :=
  transverse_cut (h.windows _ q.property) h.positive w.index

theorem floor (q : Q) : δ ≤ w.time q - δ := (h.event q).left

theorem hit (q : Q) :
    Hit T (w.time q) δ 1 m (w.rate (w.place w.exit)) (w.y q (w.place w.exit))
      (w.v q (w.place w.exit)) (w.time q) := by
  have he := h.event q
  have hp := h.positive
  have hm := h.margin
  have hr : 0 < w.h w.exit := pos_of_mul_pos_left ((by positivity : 0 < 2*m).trans_le h.speed) hp.le
  rw [w.rate_at,y,v,View.pos_apply,View.vel_apply]
  refine ⟨⟨abs_one,hm,hp,hp.trans_le he.left,he.right.trans_lt h.last⟩,
    ⟨sub_lt_self _ hp,lt_add_of_pos_right _ hp⟩,he.zero,?_,he.unique⟩
  intro t ht
  rw [one_mul]
  exact (show m ≤ 2*m by linarith).trans
    (h.speed.trans (mul_le_mul_of_nonneg_left (he.speed _ ht) hr.le))

theorem entry (q : Q) :
    w.y q (w.place w.entry) 0 = 0 ∧ 2*δ ≤ w.v q (w.place w.entry) 0 := by
  rw [w.y_zero,v,View.vel_apply]
  exact ⟨(cut_section (h.orbit _ q.property) w.index).1,(h.event q).entry⟩

theorem energy_eq (ha : A = univ.map w.place) (q : Q) :
    Damping.Arcs.energy A q.val.1 (w.y q) (w.v q) 0 = q.val.2 := by
  rw [y,v,View.energy_lift ha,w.arc_start]
  exact (cut_section (h.orbit _ q.property) w.index).2.2

theorem ideal (ha : A = univ.map w.place) (q : Q) :
    Bounded A q.val.1 C T 0 0 w.rate 0 (w.y q) (w.v q) :=
  (h.bounds _ q.property).bounded ha w.rate_at
    ((cut_section (h.orbit _ q.property) w.index).2.2.trans_le (h.energy _ q.property))


theorem target_change (q q' : Q) (i : Fin w.size) (hi : i ≠ w.exit) :
    ‖pairOf (w.node q (w.index+1)) i - pairOf (w.node q' (w.index+1)) i‖ ≤
      J * dist q q' := by
  refine (cut_pair_bound h.frame hi _ _ (w.x q) (w.x q')).trans ?_
  exact ((w.x q-w.x q').norm_coe_le_norm _).trans (h.shifts _ q.property _ q'.property)

variable [DecidableEq ι] {I P : Finset ι} {x v : ι → ℝ → ℝ}
    {W ρ d : ι → ℝ} {β ε r : ℝ}

theorem initial (ha : A = univ.map w.place) (q : Q)
    (hb : Bounded I β C T r W ρ d x v)
    (hu : I = P ∪ A) (hd : Disjoint P A) (hn : A.card ≤ 3)
    (hq : q.val = parameter I P β x v 0)
    (hx : x (w.place w.entry) 0 = 0) (hv : 0 ≤ v (w.place w.entry) 0)
    (he : 0 ≤ ε)
    (hc : ∀ i, i ≠ w.entry →
      ‖(x (w.place i) 0,v (w.place i) 0) - pairOf (w.state q) i‖ ≤ ε) :
    ∀ i ∈ A, deviation x v (w.y q) (w.v q) i ≤ J * ε := by
  have hq' : (q.val.1,Damping.Arcs.energy A q.val.1 (w.y q) (w.v q) 0) = parameter I P β x v 0 := by
    rw [h.energy_eq ha q]
    exact hq
  have hu' := h.entry q
  have hc' := zero_le_one.trans hb.one
  refine read_initial hb (h.ideal ha q) hu hd hq' hn (active ha w.entry) hx hu'.1 ?_ he h.root ?_
  · exact h.lower.trans (mul_le_mul_of_nonneg_left
      ((hu'.2.trans (le_add_of_nonneg_left hv)).trans (le_abs_self _)) hc')
  · intro i hi
    obtain ⟨hi',hi⟩ := mem_erase.mp hi
    rw [ha,mem_map] at hi
    obtain ⟨i,_,rfl⟩ := hi
    rw [deviation,w.y_zero,w.v_zero]
    exact hc i (fun h => hi' (congrArg w.place h))

end Regular
end Damping.Transfer.Modal.Row
