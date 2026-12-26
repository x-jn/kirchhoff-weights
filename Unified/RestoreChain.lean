module

public import Unified.RestoreRun
public import Unified.JoinChain
public import Unified.StageEnergyBox
public import Damping.ArcsRates
public import Damping.ArcsTransmission

@[expose] public section

/-!
# Recovery of all physical arcs from the coupled fixed point

This is the reconstruction in Step 6. The signed chart is applied to
each chronological node, including the last one. Loss and transfer are
computed on precisely the same interval as the stopped active output.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes
open Cascade.Directions (Pair Op asPair ofPairOp)
open Cascade.Trial.Active (Periods)
open Damping.Arcs Set

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

/-- Extend the full coefficient on the common window, before stopping. -/
def coefficient (M : ℕ) (β : ℝ) (r : Run) (s : ℕ) : ℝ → ℝ :=
  Damping.Arcs.extend (r.T s) (stiffness (support M) β (r.x s))

def reduced (a R β : ℝ) (ω δ : Label → ℝ) (r : Run) (l : Label) (s : ℕ) : Op :=
  if s < c.N then ofPairOp
    (Rop (δ l / ω l) (coefficient M β r s) (ω l / c.unit a R s) (r.D s))
  else 1

def transfer (a R β : ℝ) (ω δ : Label → ℝ) (r : Run) (b : c.Slot) : ℕ → Op :=
  c.reduced a R β ω δ r (c.slotLabel b)

/-- Precisely the equations used from the coupled fixed point. -/
structure Equations (a R β : ℝ) (ω δ : Label → ℝ) (z : c.Path) (r : Run) : Prop where
  agrees : c.Matches z
  active : Weights.Inverse.Orbit c.m (c.activeOut r) z.1
  passive : ∀ b : c.Slot, ∀ u v : b.Local c.N, b.index v = b.index u + 1 →
    z.2.1 b v = asPair (Passive.physical (c.transfer a R β ω δ r b)
      (c.exponentAt a R δ r b) (b.index u) (asPair.symm (z.2.1 b u)))
  account : ∀ n : Fin c.N, z.2.2 n.succ = z.2.2 n.castSucc - c.cost a R δ r n.val

variable {c} {a R β : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Run}

theorem equations_of_solves {B : c.Box} {P Q : Periods (S (p := p) (σ := σ))}
    {X : B.box → c.State} {T : B.box → Weights.Inverse.Bands c.m S}
    {A : B.box → Run} {t : B.box}
    (h : B.Solves P Q (fun y => c.activeOut (A y)) X T
      (fun y => c.transfer a R β ω δ (A y)) (fun y => c.exponentAt a R δ (A y))
      (fun y => c.cost a R δ (A y)) t) : c.Equations a R β ω δ t.val (A t) := by
  obtain ⟨ho,hj,_,ha,_,hp,_,he⟩ := h
  exact ⟨⟨hj,ha⟩,ho,hp,he⟩

theorem Launched.coefficient_continuous (h : c.Launched a R β ω δ ε z r)
    (ht : c.Stopped a R ω ε r) {s : ℕ} (hs : s < c.N) :
    Continuous (coefficient M β r s) := by
  have hc : ContinuousOn (stiffness (support M) β (r.x s)) (Icc 0 (r.T s)) :=
    fun _ hu => ((h s hs).1.stiffness_hasDerivWithinAt (Finset.Subset.refl _) hu).continuousWithinAt
  have ht' := (ht.duration hs).1.trans (ht.duration hs).2
  refine hc.comp_continuous (f := fun u => max 0 (min u (r.T s))) (by fun_prop) ?_
  exact fun _ => ⟨le_max_left _ _, max_le ht'.le (min_le_right _ _)⟩

theorem Launched.transfer_det (h : c.Launched a R β ω δ ε z r)
    (ht : c.Stopped a R ω ε r) (b : c.Slot) (s : ℕ) :
    (c.transfer a R β ω δ r b s).det = 1 := by
  rw [transfer,reduced]
  split
  next hs =>
    exact Rop.det_plane (h.coefficient_continuous ht hs) (ht.duration hs).1.le _ _
  · change LinearMap.det ((1 : Op).toLinearMap) = 1
    rw [ContinuousLinearMap.toLinearMap_one, map_one]

theorem Launched.passive_end (h : c.Launched a R β ω δ ε z r) (ht : c.Stopped a R ω ε r)
    (hω : ∀ l ∈ support M, 0 < ω l) {s : ℕ} (hs : s < c.N) (b : c.Slot) :
    r.endPair s (c.slotLabel b) = asPair (Passive.physical (c.transfer a R β ω δ r b)
      (c.exponentAt a R δ r b) s (asPair.symm (c.state β ε z s (c.slotLabel b)))) := by
  let l := c.slotLabel b
  have hl : l ∈ support M := c.slotLabel_mem b
  have hd : c.drag a R δ s l = ω l / c.unit a R s * (δ l / ω l) := by
    unfold drag
    rw [div_mul_div_comm, mul_comm (ω l) (δ l)]
    exact (mul_div_mul_right _ _ (hω l hl).ne').symm
  have hh : Damped (r.T s) (ω l / c.unit a R s) (c.drag a R δ s l)
      (coefficient M β r s) (r.x s l) (r.v s l) := by
    intro u hu
    rw [Damping.Transfer.DampedAt,coefficient,extend_eq _ hu]
    exact (h s hs).1 u hu l hl
  have he := hh.identify (h.coefficient_continuous ht hs) hd
    (show r.D s ∈ Icc 0 (r.T s) from ⟨(ht.duration hs).1.le,(ht.duration hs).2.le⟩)
  rw [(h s hs).2 l hl, Oop, ← hd, neg_mul] at he
  rw [Passive.physical_apply, transfer, reduced, ite_eq_left hs,
    Cascade.Directions.ofPairOp_apply, ContinuousLinearEquiv.apply_symm_apply,
    map_smul, ContinuousLinearEquiv.apply_symm_apply]
  exact he

namespace Equations

variable (q : c.Equations a R β ω δ z r)
include q

theorem account_step {s : ℕ} (hs : s < c.N) :
    c.energyAt z (s+1) = c.energyAt z s - c.cost a R δ r s := by
  rw [c.energyAt_eq z hs, c.energyAt_eq z hs.le]
  exact q.account ⟨s,hs⟩

theorem active_end (β' : ℝ) (ε' : ℕ → ℝ)
    (e : Fin M) {i j : c.Time e} (hij : j.val = i.val+1) (k : c.Axis e) :
    r.endPair (c.stamp e i) (c.label e j k) =
      c.state β' ε' z (c.stamp e j) (c.label e j k) := by
  rw [c.state_active _ _ q.agrees, q.active e i j hij, c.active_out_eq r e hij]

theorem passive_end (h : c.Launched a R β ω δ ε z r) (ht : c.Stopped a R ω ε r)
    (hω : ∀ l ∈ support M, 0 < ω l) (b : c.Slot) (u v : b.Local c.N)
    (huv : b.index v = b.index u + 1) :
    r.endPair (b.index u) (c.slotLabel b) =
      c.state β ε z (b.index v) (c.slotLabel b) := by
  have hs : b.index u < c.N := by have := b.index_le (c.inner_le b) v; omega
  rw [h.passive_end ht hω hs b, c.state_passive _ _ q.agrees, c.state_passive _ _ q.agrees,
    q.passive b u v huv]

/-- Includes both changes of role at a switch and all passive labels. -/
theorem other_end (h : c.Launched a R β ω δ ε z r) (ht : c.Stopped a R ω ε r)
    (hω : ∀ l ∈ support M, 0 < ω l) {s : ℕ} (hs : s < c.N)
    (l : Label) (hl : l ∈ support M) (hn : l ≠ c.omitted (s+1)) :
    r.endPair s l = c.chart z (s+1) l := by
  suffices he : r.endPair s l = c.state β ε z (s+1) l from
    he.trans (sectionPair_other hn)
  obtain ⟨e,i,j,rfl,hij⟩ := c.locate hs
  rw [← c.stamp_succ e hij] at hn ⊢
  by_cases ha : l ∈ activeAt e.val
  · obtain ⟨k,rfl⟩ := c.label_covers e j ha hn
    exact q.active_end β ε e hij k
  · obtain ⟨b,u,v,rfl,hu,hv⟩ := c.passive_step hl e i j hij ha
    rw [← hu, ← hv]
    exact q.passive_end h ht hω b u v (by rw [hu,hv,c.stamp_succ e hij])

end Equations
end Kirchhoff.Unified.Stage.Restore.Clock

/-!
# A physical chain, including its initial and terminal states

Only the sign and the availability of the first energy root are needed
from the initial chart. All subsequent roots and all endpoint energies
follow inductively from the coupled equations and the transverse hits.
-/

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Damping.Arcs
open Cascade.Trial.Active (Periods)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Run}

namespace Equations

variable (q : c.Equations a R β ω δ z r)
    (h : c.Launched a R β ω δ ε z r) (ht : c.Stopped a R ω ε r)
    (ha : 0 < a) (hR : 0 < R) (hω : ∀ l ∈ support M, 0 < ω l)
    (hε : |ε 0| = 1) (hm : 0 ≤ c.margin β z 0)

include q h ht

theorem final_energy {s : ℕ} (hs : s < c.N)
    (he : energy (support M) β (r.x s) (r.v s) 0 = c.energyAt z s) :
    energy (support M) β (r.x s) (r.v s) (r.D s) = c.energyAt z (s+1) := by
  rw [q.account_step hs, ← he, eq_sub_iff_add_eq]
  exact (h.restrict ht hs).energy_balance (ht.duration hs).1.le

include ha hR hω

theorem finish {s : ℕ} (hs : s < c.N)
    (he : energy (support M) β (r.x s) (r.v s) 0 = c.energyAt z s) :
    c.margin β z (s+1) = r.v s (c.omitted (s+1)) (r.D s) ^ 2 ∧
    ∀ l ∈ support M, r.endPair s l = c.state β ε z (s+1) l := by
  obtain ⟨hsg,hz,hv⟩ := ht.arrival ha hR hω hs
  exact sectionPair_unique (c.low_mem_of_step hs).2 hsg (q.final_energy h ht hs he)
    hz hv.le (q.other_end h ht hω hs)

include hε hm

theorem energy_start {s : ℕ} (hs : s < c.N) :
    energy (support M) β (r.x s) (r.v s) 0 = c.energyAt z s := by
  induction s with
  | zero => exact h.initial_energy hs hε hm
  | succ s ih =>
    have hs' : s < c.N := by omega
    have hr := (q.finish h ht ha hR hω hs' (ih hs')).1
    exact h.initial_energy hs (ht.arrival ha hR hω hs').1 ((sq_nonneg _).trans_eq hr.symm)

theorem arrival {s : ℕ} (hs : s < c.N) :
    energy (support M) β (r.x s) (r.v s) (r.D s) = c.energyAt z (s+1) ∧
    0 < c.margin β z (s+1) ∧
    ∀ l ∈ support M, r.endPair s l = c.state β ε z (s+1) l := by
  have he := q.energy_start h ht ha hR hω hε hm hs
  obtain ⟨hroot,hother⟩ := q.finish h ht ha hR hω hs he
  refine ⟨q.final_energy h ht hs he, ?_, hother⟩
  rw [hroot]
  apply sq_pos_of_ne_zero
  intro hz
  have hv := (ht.arrival ha hR hω hs).2.2
  rw [hz,mul_zero] at hv
  exact lt_irrefl 0 hv

theorem joins {s : ℕ} (hs : s+1 < c.N) (l : Label) (hl : l ∈ support M) :
    r.endPair s l = (r.x (s+1) l 0, r.v (s+1) l 0) :=
  ((q.arrival h ht ha hR hω hε hm (by omega : s < c.N)).2.2 l hl).trans
    ((h (s+1) hs).2 l hl).symm

/-- The exact normalized chain used by the physical-time gluing. -/
def chain : Join.Chain β ω δ c.N where
  I := support M
  x := r.x
  v := r.v
  D := r.D
  L := c.unit a R
  unit_pos := fun s _ => c.unit_pos ha hR s
  time_pos := fun _ hs => (ht.duration hs).1
  solves := fun _ hs => h.restrict ht hs
  next_x := fun _ hs l hl => congrArg Prod.fst (q.joins h ht ha hR hω hε hm hs l hl)
  next_v := fun _ hs l hl => congrArg Prod.snd (q.joins h ht ha hR hω hε hm hs l hl)

end Equations

/-- Direct output of the coupled solve. Includes the full endpoint
readout even at the last node and the cumulative energy identity. -/
theorem recover {B : c.Box} {P Q : Periods (S (p := p) (σ := σ))}
    {X : B.box → c.State} {T : B.box → Weights.Inverse.Bands c.m S}
    {A : B.box → Run} {t : B.box}
    (hf : B.Solves P Q (fun y => c.activeOut (A y)) X T
      (fun y => c.transfer a R β ω δ (A y)) (fun y => c.exponentAt a R δ (A y))
      (fun y => c.cost a R δ (A y)) t)
    (h : c.Launched a R β ω δ ε t.val (A t)) (ht : c.Stopped a R ω ε (A t))
    (ha : 0 < a) (hR : 0 < R) (hω : ∀ l ∈ support M, 0 < ω l)
    (hε : |ε 0| = 1) (hm : 0 ≤ c.margin β t.val 0) :
    ∃ C : Join.Chain β ω δ c.N, C.I = support M ∧ C.x = (A t).x ∧
      C.v = (A t).v ∧ C.D = (A t).D ∧ C.L = c.unit a R ∧
      t.val.2.2 = energyUpdate B.E C.paid c.N ∧
      (∀ s < c.N, C.level s 0 = c.energyAt t.val s ∧
        C.level s (C.D s) = c.energyAt t.val (s+1) ∧
        ∀ l ∈ support M, (C.x s l 0, C.v s l 0) = c.state β ε t.val s l ∧
          (C.x s l (C.D s), C.v s l (C.D s)) = c.state β ε t.val (s+1) l) := by
  have q := equations_of_solves (c := c) (A := A) hf
  refine ⟨q.chain h ht ha hR hω hε hm, rfl,rfl,rfl,rfl,rfl,
    energyUpdate_unique t.property.2.2.2.2 q.account, ?_⟩
  intro s hs
  obtain ⟨he,_,hr⟩ := q.arrival h ht ha hR hω hε hm hs
  exact ⟨q.energy_start h ht ha hR hω hε hm hs, he, fun l hl => ⟨(h s hs).2 l hl,hr l hl⟩⟩

end Kirchhoff.Unified.Stage.Restore.Clock
