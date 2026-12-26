module

public import Damping.TransferRecord
public import Damping.ArcsFrozen

@[expose] public section

/-!
# Existence of the requested actual stop

Choose the stop only after launching the finite initial value problem.
The comparison is relative to the current active parameters. No
conclusion about a stop is used in the comparison.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits
open Kirchhoff.Unified.Stage (radius)
open Set

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
    {F : Trace ι} {w : Row ι} {q : Q} {n u : ℕ}
    {a R B L C T m J D δ ε ε₀ : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ}

namespace Entry

variable (h : Entry w F u q a R J ε U S H p)
    (hr : w.Regular Q C T J m D δ)
    (hf : F.Valid a R B L C T ε₀ U S H p n) (hu : u < n)
    (hJ : 1+C^2*T ≤ J)
include h hr hf hu hJ

theorem align :
    Aligned (F.active u) T (J * (ε + radius a R U S H p u))
      (relative a R (nodeGen S H p u) F.frequency)
      (decay a R F.base (nodeGen S H p u) F.frequency F.friction) w.rate 0
      (F.coefficient u) (stiffness (F.active u) q.val.1 (w.y q))
      (F.x u) (F.v u) (w.y q) (w.v q) := by
  have ha := hf.full hu
  have h₁ := (le_add_of_nonneg_right (mul_nonneg (sq_nonneg C) ha.time)).trans hJ
  have hj := zero_le_one.trans h₁
  have hd := h.nonneg
  have ht := ha.scale
  have hm : J * radius a R U S H p u ≤ J * (ε + radius a R U S H p u) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) hj
  refine ⟨by positivity,fun i hi => (h.rounded i hi).trans hm,?_,?_,?_⟩
  · intro i hi
    rw [Pi.zero_apply,sub_zero,abs_of_nonneg (ha.damp i (hf.active u hu hi))]
    exact (hf.active_damping hu i hi).trans ((le_mul_of_one_le_left ht h₁).trans hm)
  · exact fun i hi => (h.initial hr hf hu i hi).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hj)
  · intro t htime
    have hq : q.val.1 = stiffness (F.passive u) F.base (F.x u) 0 := congrArg Prod.fst h.source
    unfold Trace.coefficient
    rw [hf.split hu] at ha ⊢
    have hb := ha.offset Finset.sdiff_disjoint (hf.slow hu) q.val.1 (w.y q) htime
    rw [hq,sub_self,abs_zero,zero_add] at hb
    rw [hq]
    exact hb.trans ((mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one).trans hJ) ht).trans hm)

theorem hit (hsmall : activePair (Arcs.ceiling C) T * (J * (ε + radius a R U S H p u)) < m*δ)
    (hspeed : speedError (Arcs.ceiling C) T * (J * (ε + radius a R U S H p u)) ≤ m) :
    let i := w.place w.exit
    ∃ τ, Hit T (w.time q) δ 1 m (relative a R (nodeGen S H p u) F.frequency i)
      (F.x u i) (F.v u i) τ ∧
      |τ-w.time q| ≤ activePair (Arcs.ceiling C) T * (J * (ε + radius a R U S H p u))/m := by
  intro i
  have hal := h.align hr hf hu hJ
  have hi : i ∈ F.active u := Row.active h.active w.exit
  have ht := hr.hit q
  have hg := ht.toGate
  have ha := (hf.full hu).active (hf.active u hu) (hf.card u hu)
    (fun _ h' => ((hf.box u hu).active (hf.active u hu h') h').trans (hf.box u hu).bound)
  have hb := (hr.ideal h.active q).ideal_active (hf.card u hu)
  have hx := hal.pair ha hb hi (Ioo_subset_Icc_self (hg.inside hg.center))
  refine hg.perturb (ha.solves i hi) ht.zero ((le_amp_fst _ _).trans hx) hsmall ?_
    (fun t ht' => (hal.speed ha hb hi (Ioo_subset_Icc_self (hg.inside ht'))).trans hspeed)
  intro t ht'
  have hp := hr.positive
  have hm := hr.margin
  have hη : 0 < w.h w.exit :=
    pos_of_mul_pos_left ((by positivity : 0 < 2*m).trans_le hr.speed) hp.le
  rw [one_mul,w.rate_at,Row.v,View.vel_apply]
  exact hr.speed.trans (mul_le_mul_of_nonneg_left ((hr.event q).speed _ ht') hη.le)

end Entry
end Damping.Transfer.Modal
