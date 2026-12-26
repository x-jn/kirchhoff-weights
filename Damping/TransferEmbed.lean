module

public import Damping.TransferView

@[expose] public section

/-!
# Embedding the ideal active solution into the ambient label set

Only the source set is finite. The target may contain all generations.
All identities use the physical pairs and the actual low-velocity
normalization in the marked section.
-/

noncomputable section
namespace Damping.Transfer.View

open Damping.Arcs (IsArc Window Bounded stiffness mass)
open Kirchhoff.Modal (State coeff liftState liftState_fst liftState_snd)
open Set (Icc)
open Finset

variable {ι κ : Type*} [Fintype κ] {A : Finset ι} {j : κ ↪ ι}
    {ρ : ι → ℝ} {η : κ → ℝ} {β D T C : ℝ} {z : State κ}

def pos (j : κ ↪ ι) (z : ℝ → State κ) (i : ι) (t : ℝ) := (liftState j (z t)).1 i

def vel (j : κ ↪ ι) (z : ℝ → State κ) (i : ι) (t : ℝ) := (liftState j (z t)).2 i

omit [Fintype κ] in
theorem pos_apply (j : κ ↪ ι) (z : ℝ → State κ) (i : κ) :
    pos j z (j i) = fun t => (z t).1 i := funext fun _ => liftState_fst ..

omit [Fintype κ] in
theorem vel_apply (j : κ ↪ ι) (z : ℝ → State κ) (i : κ) :
    vel j z (j i) = fun t => (z t).2 i := funext fun _ => liftState_snd ..

omit [Fintype κ] in
theorem project_lift (j : κ ↪ ι) (z : ℝ → State κ) (t : ℝ) :
    project j (pos j z) (vel j z) t = z t :=
  Prod.ext (funext fun _ => liftState_fst ..) (funext fun _ => liftState_snd ..)

theorem energy_lift (ha : A = univ.map j) (β : ℝ) (z : ℝ → State κ) (t : ℝ) :
    Arcs.energy A β (pos j z) (vel j z) t = Kirchhoff.Modal.energy β (z t) := by
  rw [ha,Arcs.energy,Arcs.potential,mass,mass,sum_map,sum_map,Kirchhoff.Modal.energy]
  simp only [pos_apply,vel_apply,add_assoc]

theorem solve_lift (ha : A = univ.map j) (hρ : ∀ i, ρ (j i) = η i)
    (z : ℝ → State κ)
    (h : IsArc univ β η 0 (fun i t => (z t).1 i) (fun i t => (z t).2 i) (Icc 0 T)) :
    IsArc A β ρ 0 (pos j z) (vel j z) (Icc 0 T) := by
  intro t ht i hi
  rw [ha,mem_map] at hi
  obtain ⟨i,hi,rfl⟩ := hi
  rw [pos_apply,vel_apply,hρ,project_stiffness ha _ (vel j z),project_lift]
  exact h t ht i hi

/-- Numerical bounds for the active undamped guide in its own
generation clock. -/
structure Conditions (β C T : ℝ) (η : κ → ℝ) : Prop where
  one : 1 ≤ C
  time : 0 ≤ T
  beta : 0 < β
  upper : β ≤ C
  lower : 1 ≤ C * β
  frequency : ∀ i, |η i| ≤ C
  square : ∀ i, η i ^ 2 ≤ C

theorem Conditions.window (h : Conditions β C T η)
    (ha : A = univ.map j) (hρ : ∀ i, ρ (j i) = η i) : Window A β C T 0 0 ρ 0 := by
  refine ⟨h.one,h.time,le_rfl,h.beta,h.upper,h.lower,fun _ _ => le_rfl,?_,?_,
    fun _ _ => le_rfl,fun _ _ => abs_nonneg _,fun _ _ => by simp⟩
  · intro i hi
    rw [ha,mem_map] at hi
    obtain ⟨i,_,rfl⟩ := hi
    rw [hρ,Pi.zero_apply,add_zero]
    exact h.frequency i
  · intro i hi
    rw [ha,mem_map] at hi
    obtain ⟨i,_,rfl⟩ := hi
    rw [hρ,Pi.zero_apply,add_zero]
    exact h.square i

theorem Conditions.bounded (h : Conditions β C T η) (ha : A = univ.map j)
    (hρ : ∀ i, ρ (j i) = η i) (he : Kirchhoff.Modal.energy β z ≤ C) :
    Bounded A β C T 0 0 ρ 0 (pos j (Kirchhoff.Modal.flow β η z))
      (vel j (Kirchhoff.Modal.flow β η z)) := by
  refine ⟨h.window ha hρ,solve_lift ha hρ _ (modal_solution β η z T),?_,?_⟩
  · rw [energy_lift ha,Kirchhoff.Modal.flow_zero]
    exact he
  · simp [Arcs.weighted]

end Damping.Transfer.View
