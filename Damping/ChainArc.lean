module

public import Damping.ChainFrame
public import Damping.ChainWord
public import Damping.ChainWronskian

@[expose] public section

/-!
# Passive motion relative to a mode of a finite trajectory
Arc formulas are for the actual ideal system. The active pair need not
return to itself, and only the entry radius is assumed nonzero.
-/

noncomputable section
namespace Damping.Chain

open Kirchhoff Kirchhoff.Modal Set Filter Matrix
open scoped Topology

variable {ι : Type*} [Fintype ι]

def entry (z : State ι) (i : ι) : Pair := (z.1 i,z.2 i)
def coefficient (β : ℝ) (h : ι → ℝ) (z : State ι) (t : ℝ) : ℝ :=
  coeff β (flow β h z t)

def active (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (t : ℝ) : Pair :=
  entry (flow β h z t) i

theorem active_solves (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :
    Passive.Solves (h i) (coefficient β h z)
      (fun t => (active β h z i t).1) (fun t => (active β h z i t).2) 0 T := by
  intro t _
  have hp := hasDerivAt_field_iff.mp (hasDerivAt_flow β h z t)
  exact ⟨hp.1 i,hp.2 i⟩

theorem continuous_coefficient (β : ℝ) (h : ι → ℝ) (z : State ι) :
    Continuous (coefficient β h z) :=
  (contDiff_coeff β 1).continuous.comp (contDiff_flow β h z).continuous

@[simp] theorem active_zero (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) :
    active β h z i 0 = entry z i := by rw [active,flow_zero]

theorem active_nonzero (β : ℝ) (h : ι → ℝ) {z : State ι} {i : ι}
    (hz : rad (entry z i) ≠ 0) (T : ℝ) : rad (active β h z i T) ≠ 0 := by
  have hzero : rad (active β h z i 0) ≠ 0 := by rwa [active_zero]
  exact (Passive.radius_pos (continuous_coefficient β h z).continuousOn
    (active_solves β h z i T) hzero T right_mem_uIcc).ne'

def arc (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (d T : ℝ) : Packet :=
  let q := entry z i
  let r := (1+d)*h i
  (changed q (active β h z i T) (passiveTransfer β h z r T),
    columnSlope β h z i r q T, columnSlope β h z i r (perp q) T)

theorem arc_valid (β : ℝ) (h : ι → ℝ) {z : State ι} {i : ι}
    (hz : rad (entry z i) ≠ 0) (d T : ℝ) : Packet.valid d (arc β h z i d T) := by
  let q := entry z i
  let p := active β h z i T
  let U := passiveTransfer β h z ((1+d)*h i) T
  have hm : (mat U).det = 1 := by
    rw [mat,Matrix.det_fin_two_of, mul_comm (U (0,1)).1]
    exact passiveTransfer_det β h z _ T
  refine ⟨changed_det hz (active_nonzero β h hz T) hm, ?_, ?_⟩
  · change changed q p U 1 0 = _
    rw [show changed q p U 1 0 = (coord p (U q)).2 from
      congrArg Prod.snd (changed_first q p U)]
    have hq : (coord q q).2 = 0 := congrArg Prod.snd (coord_self hz)
    have he := columnSlope_eq β h z i d q T
    change (coord p (U q)).2 = (coord q q).2 + _ at he
    rw [hq, zero_add] at he
    exact he
  · change changed q p U 1 1 = _
    rw [show changed q p U 1 1 = (coord p (U (perp q))).2 from
      congrArg Prod.snd (changed_second q p U)]
    have hq : (coord q (perp q)).2 = 1 := congrArg Prod.snd (coord_perp hz)
    have he := columnSlope_eq β h z i d (perp q) T
    change (coord p (U (perp q))).2 = (coord q (perp q)).2 + _ at he
    rw [hq] at he
    exact he

def shear (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :=
  Passive.C (h i) (coefficient β h z)
    (fun t => (active β h z i t).1) (fun t => (active β h z i t).2) 0 T

def action (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (T : ℝ) :=
  Passive.D (h i) (coefficient β h z)
    (fun t => (active β h z i t).1) (fun t => (active β h z i t).2) 0 T

theorem resonant_second (β : ℝ) (h : ι → ℝ) {z : State ι} {i : ι}
    (hz : rad (entry z i) ≠ 0) (T : ℝ) :
    (coord (active β h z i T)
      (passiveTransfer β h z (h i) T (perp (entry z i)))).1 =
      -shear β h z i T := by
  let q := entry z i
  let p := perp q
  let f := active β h z i
  let g := passiveColumn β h z (h i) p
  have he := Passive.projection_difference (continuous_coefficient β h z).continuousOn
    (active_solves β h z i T) (passiveColumn_solves β h z (h i) p 0 T)
    (fun u _ => active_nonzero β h hz u)
  have hd : (coord q p).2 = 1 := congrArg Prod.snd (coord_perp hz)
  have h₀ : (coord q p).1 = 0 := congrArg Prod.fst (coord_perp hz)
  have hcoe : f 0 = q := active_zero β h z i
  have hpg : g 0 = p := passiveColumn_zero β h z (h i) p
  change ( (f 0).1 * (g 0).2 - (f 0).2 * (g 0).1 ) * shear β h z i T =
    (coord (f T) (g T)).1 - (coord (f 0) (g 0)).1 at he
  rw [hcoe,hpg,h₀,sub_zero,show q.1*p.2-q.2*p.1 = -(coord q p).2 by
    simp only [coord]; ring,hd,neg_one_mul] at he
  rw [passiveTransfer_apply]
  exact he.symm

theorem arc_nominal (β : ℝ) (h : ι → ℝ) {z : State ι} {i : ι}
    (hz : rad (entry z i) ≠ 0) (T : ℝ) :
    Packet.nominal (shear β h z i T) (action β h z i T) (arc β h z i 0 T) := by
  have hv := arc_valid β h hz 0 T
  have hq := active_nonzero β h hz T
  refine ⟨?_,?_,by simpa using hv.2.1,by simpa using hv.2.2,?_⟩
  · simp only [arc,add_zero,one_mul]
    have he := changed_first (entry z i) (active β h z i T)
      (passiveTransfer β h z (h i) T)
    rw [show passiveTransfer β h z (h i) T (entry z i) = active β h z i T from
      passiveTransfer_flow β h z i T, coord_self hq] at he
    exact congrArg Prod.fst he
  · simp only [arc,add_zero,one_mul]
    exact (congrArg Prod.fst (changed_second (entry z i) (active β h z i T)
      (passiveTransfer β h z (h i) T))).trans (resonant_second β h hz T)
  · simp only [arc,add_zero,one_mul]
    exact columnSlope_self β h z i T

end Damping.Chain
