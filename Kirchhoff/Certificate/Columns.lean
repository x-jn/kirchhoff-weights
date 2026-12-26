module

public import Kirchhoff.Dynamics.Columns
public import Kirchhoff.Certificate.Advance
public import Kirchhoff.Certificate.PhysicalReturn

@[expose] public section

/-!
# From the physical section to the eight Taylor rows

The columns are defined by the actual global modal flow, its derivative
at the two frame vectors and the two passive normal variations. The rows
are functions of the same physical time. The velocity used in a Taylor
state is the physical derivative of the corresponding row.
-/

noncomputable section

open scoped ContDiff

namespace Kirchhoff.Certificate.Section

open Taylor

/-- Fixed-time derivative in frame direction `j`. -/
def tangent (i : Fin 91) (y v : ℝ) (j : Fin 2) : ℝ → Modal.State (Fin 2) :=
  Modal.flowTangent (1 / 2000) Physical.frequencies (phase y v) (variation i y v j)

/-- The companion of the active phase pair, with the initial direction
chosen to give a nonzero determinant on the entire box. -/
def companion (i : Fin 91) (y v : ℝ) (j : Fin 2) : ℝ → ℝ × ℝ :=
  Modal.passiveColumn (1 / 2000) Physical.frequencies (phase y v)
    (Physical.frequencies j) (passive i j)

/-- Base positions, both frame variations, and both passive positions. -/
def orbit (i : Fin 91) (y v : ℝ) : Fin 8 → ℝ → ℝ :=
  rows (fun t => (Physical.path (y,v) t).1 0) (fun t => (Physical.path (y,v) t).1 1)
    (fun t => (tangent i y v 0 t).1 0) (fun t => (tangent i y v 0 t).1 1)
    (fun t => (tangent i y v 1 t).1 0) (fun t => (tangent i y v 1 t).1 1)
    (fun t => (companion i y v 0 t).1) (fun t => (companion i y v 1 t).1)

variable (i : Fin 91) (y v : ℝ)

@[simp] theorem tangent_zero (j : Fin 2) : tangent i y v j 0 = variation i y v j :=
  Modal.flowTangent_zero _ _ _ _

@[simp] theorem companion_zero (j : Fin 2) : companion i y v j 0 = passive i j :=
  Modal.passiveColumn_zero _ _ _ _ _

theorem contDiff_tangent (j : Fin 2) : ContDiff ℝ ∞ (tangent i y v j) :=
  Modal.contDiff_flowTangent _ _ _ _

theorem contDiff_companion (j : Fin 2) : ContDiff ℝ ∞ (companion i y v j) :=
  Modal.contDiff_passiveColumn _ _ _ _ _

theorem orbit_x (t : ℝ) : orbit i y v 0 t = Physical.x ((y,v),t) := rfl

theorem orbit_y (t : ℝ) : orbit i y v 1 t = Physical.y ((y,v),t) := rfl

theorem orbit_p (t : ℝ) : deriv (orbit i y v 0) t = Physical.p ((y,v),t) :=
  (Physical.dx (y,v) t).deriv

theorem orbit_q (t : ℝ) : deriv (orbit i y v 1) t = Physical.q ((y,v),t) :=
  (Physical.dy (y,v) t).deriv

theorem orbit_c (t : ℝ) : Taylor.c (orbit i y v) t = Physical.c ((y,v),t) := by
  rw [Physical.c_eq, Taylor.c, orbit_x, orbit_y]
  ring

theorem orbit_tangent_x (j : Fin 2) (t : ℝ) :
    orbit i y v (left j) t = (tangent i y v j t).1 0 := by
  fin_cases j <;> rfl

theorem orbit_tangent_y (j : Fin 2) (t : ℝ) :
    orbit i y v (right j) t = (tangent i y v j t).1 1 := by
  fin_cases j <;> rfl

theorem tangent_deriv (j : Fin 2) (t : ℝ) :
    HasDerivAt (tangent i y v j)
      (Modal.variation (1 / 2000) Physical.frequencies (Physical.path (y,v) t)
        (tangent i y v j t)) t :=
  Modal.hasDerivAt_flowTangent _ _ _ _ _

theorem tangent_dx (j k : Fin 2) (t : ℝ) :
    HasDerivAt (fun s => (tangent i y v j s).1 k)
      (Physical.frequencies k * (tangent i y v j t).2 k) t :=
  hasDerivAt_pi.mp (hasFDerivAt_fst.comp_hasDerivAt t (tangent_deriv i y v j t)) k

theorem orbit_tangent_p (j : Fin 2) (t : ℝ) :
    deriv (orbit i y v (left j)) t = (tangent i y v j t).2 0 := by
  rw [funext (orbit_tangent_x i y v j), (tangent_dx i y v j 0 t).deriv,
    show Physical.frequencies 0 = 1 from rfl, one_mul]

theorem orbit_tangent_q (j : Fin 2) (t : ℝ) :
    deriv (orbit i y v (right j)) t = 18 / 5 * (tangent i y v j t).2 1 := by
  rw [funext (orbit_tangent_y i y v j), (tangent_dx i y v j 1 t).deriv]
  rfl

theorem companion_deriv (j : Fin 2) (t : ℝ) :
    HasDerivAt (companion i y v j)
      (Physical.frequencies j * (companion i y v j t).2,
       -Physical.frequencies j * Physical.c ((y,v),t) * (companion i y v j t).1) t :=
  Modal.hasDerivAt_passiveColumn _ _ _ _ _ _

theorem companion_dx (j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s => (companion i y v j s).1)
      (Physical.frequencies j * (companion i y v j t).2) t := by
  have h := hasFDerivAt_fst.comp_hasDerivAt t (companion_deriv i y v j t)
  exact h

theorem orbit_companion_x (j : Fin 2) (t : ℝ) :
    orbit i y v ⟨6 + j.val, by omega⟩ t = (companion i y v j t).1 := by
  fin_cases j <;> rfl

theorem orbit_companion_d (j : Fin 2) (t : ℝ) :
    deriv (orbit i y v ⟨6 + j.val, by omega⟩) t =
      h j * (companion i y v j t).2 := by
  rw [funext (orbit_companion_x i y v j), (companion_dx i y v j t).deriv]
  fin_cases j <;> rfl

private theorem base_eqn (k : Fin 2) (t : ℝ) :
    HasDerivAt (deriv (fun s => (Physical.path (y,v) s).1 k))
      (-(Physical.frequencies k * Physical.frequencies k) *
        (Physical.c ((y,v),t) * (Physical.path (y,v) t).1 k)) t := by
  have dx := fun s => (Modal.hasDerivAt_field_iff.mp (Physical.path_deriv (y,v) s)).1 k
  have dv := (Modal.hasDerivAt_field_iff.mp (Physical.path_deriv (y,v) t)).2 k
  rw [funext (fun s => (dx s).deriv)]
  apply (dv.const_mul (Physical.frequencies k)).congr_deriv
  simp only [Physical.c, Physical.G]
  ring

private theorem companion_eqn (k : Fin 2) (t : ℝ) :
    HasDerivAt (deriv (fun s => (companion i y v k s).1))
      (-(Physical.frequencies k * Physical.frequencies k) *
        (Physical.c ((y,v),t) * (companion i y v k t).1)) t := by
  have dv : HasDerivAt (fun s => (companion i y v k s).2)
      (-Physical.frequencies k * Physical.c ((y,v),t) * (companion i y v k t).1) t := by
    have he := hasFDerivAt_snd.comp_hasDerivAt t (companion_deriv i y v k t)
    exact he
  rw [funext (fun s => (companion_dx i y v k s).deriv)]
  apply (dv.const_mul (Physical.frequencies k)).congr_deriv
  ring

private theorem tangent_eqn (j k : Fin 2) (t : ℝ) :
    HasDerivAt (deriv (fun s => (tangent i y v j s).1 k))
      (-(Physical.frequencies k * Physical.frequencies k) *
        (Physical.c ((y,v),t) * (tangent i y v j t).1 k +
          2 * ((Physical.path (y,v) t).1 0 * (tangent i y v j t).1 0 +
            (Physical.path (y,v) t).1 1 * (tangent i y v j t).1 1) *
            (Physical.path (y,v) t).1 k)) t := by
  have dv : HasDerivAt (fun s => (tangent i y v j s).2 k)
      (-Physical.frequencies k * (Physical.c ((y,v),t) * (tangent i y v j t).1 k +
        (2 * ∑ a, (Physical.path (y,v) t).1 a * (tangent i y v j t).1 a) *
          (Physical.path (y,v) t).1 k)) t :=
    hasDerivAt_pi.mp (hasFDerivAt_snd.comp_hasDerivAt t (tangent_deriv i y v j t)) k
  rw [funext (fun s => (tangent_dx i y v j k s).deriv)]
  rw [Fin.sum_univ_two] at dv
  apply (dv.const_mul (Physical.frequencies k)).congr_deriv
  ring

/-- The same eight smooth rows serve both the center and box checks. -/
theorem orbit_equations (full : Bool) : Equations (orbit i y v) full := by
  have hu : ContDiff ℝ ∞ (Physical.path (y,v)) := Modal.contDiff_flow _ _ _
  constructor
  · intro k _
    fin_cases k
    · exact contDiff_pi.mp hu.fst 0
    · exact contDiff_pi.mp hu.fst 1
    · exact contDiff_pi.mp (contDiff_tangent i y v 0).fst 0
    · exact contDiff_pi.mp (contDiff_tangent i y v 0).fst 1
    · exact contDiff_pi.mp (contDiff_tangent i y v 1).fst 0
    · exact contDiff_pi.mp (contDiff_tangent i y v 1).fst 1
    · exact (contDiff_companion i y v 0).fst
    · exact (contDiff_companion i y v 1).fst
  · intro k _ t
    simp only [rhs, orbit_c]
    fin_cases k
    · exact base_eqn y v 0 t
    · exact base_eqn y v 1 t
    · exact tangent_eqn i y v 0 0 t
    · exact tangent_eqn i y v 0 1 t
    · exact tangent_eqn i y v 1 0 t
    · exact tangent_eqn i y v 1 1 t
    · exact companion_eqn i y v 0 t
    · exact companion_eqn i y v 1 t

theorem orbit_base_x (k : Fin 2) (t : ℝ) :
    orbit i y v (base k) t = (Physical.path (y,v) t).1 k := by
  fin_cases k <;> rfl

theorem orbit_base_d (k : Fin 2) (t : ℝ) :
    deriv (orbit i y v (base k)) t = h k * (Physical.path (y,v) t).2 k := by
  rw [funext (orbit_base_x i y v k),
    ((Modal.hasDerivAt_field_iff.mp (Physical.path_deriv (y,v) t)).1 k).deriv]
  fin_cases k <;> rfl

/-- The initial physical speeds have the extra frequency factor. Both
quadratures vanish at the original section. -/
theorem state_orbit_zero : state (orbit i y v) 0 = start i y v := by
  let M (k : Fin 8) := orbit i y v k 0 = (start i y v).q k ∧
    deriv (orbit i y v k) 0 = (start i y v).d k
  have hb (k : Fin 2) : M (base k) := by
    dsimp only [M]
    rw [orbit_base_x, orbit_base_d, Physical.path_zero,
      (start_base i y v k).1, (start_base i y v k).2]
    exact ⟨rfl, rfl⟩
  have hl (j : Fin 2) : M (left j) := by
    dsimp only [M]
    rw [orbit_tangent_x, orbit_tangent_p, tangent_zero,
      (start_variation i y v j).1, (start_variation i y v j).2.1,
      show h 0 = 1 from rfl, one_mul]
    exact ⟨rfl, rfl⟩
  have hr (j : Fin 2) : M (right j) := by
    dsimp only [M]
    rw [orbit_tangent_y, orbit_tangent_q, tangent_zero,
      (start_variation i y v j).2.2.1, (start_variation i y v j).2.2.2]
    exact ⟨rfl, rfl⟩
  have hp (k : Fin 2) : M ⟨6+k.val, by omega⟩ := by
    dsimp only [M]
    rw [orbit_companion_x, orbit_companion_d, companion_zero,
      (start_passive i y v k).1, (start_passive i y v k).2]
    exact ⟨rfl, rfl⟩
  have hall (k : Fin 8) : M k := by
    fin_cases k
    · exact hb 0
    · exact hb 1
    · exact hl 0
    · exact hr 0
    · exact hl 1
    · exact hr 1
    · exact hp 0
    · exact hp 1
  rw [state, start, State.mk.injEq]
  exact ⟨funext fun k => (hall k).1, funext fun k => (hall k).2, by simp⟩

variable {i : Fin 91} {y v : ℝ} {full : Bool}

theorem InBox.orbit_mem (hb : InBox i full y v) :
    (initial i full).Mem (state (orbit i y v) 0) full := by
  rw [state_orbit_zero]
  exact hb.initial_mem

theorem InBox.orbit_energy (hb : InBox i full y v) :
    EventBox.energy (state (orbit i y v) 0) = 1001 / 2000 := by
  rw [state_orbit_zero]
  exact hb.start_energy

/-- This orbit satisfies the initial conditions and energy required by
the first-crossing theorem. -/
theorem InBox.baseOrbit (hb : InBox i full y v) : EventBox.BaseOrbit (state (orbit i y v)) := by
  refine (orbit_equations i y v full).baseOrbit hb.orbit_energy ?_ ?_
  · rw [orbit_x, Physical.x_zero]
    exact hb.x_pos
  · rw [orbit_p, Physical.p_zero]

end Kirchhoff.Certificate.Section
