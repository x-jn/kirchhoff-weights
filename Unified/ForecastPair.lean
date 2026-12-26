module

public import Unified.ForecastMarks
public import Weights.FactorsNative

@[expose] public section

/-!
# The two oscillators of the moving periodic orbit

The F coordinate is read even at instants at which the section
discards it. In particular the velocity in the loss is the velocity
of the actual low oscillator over the full return.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade (Label supportAt)
open Stage.Restore (low high)
open Damping.Arcs Modal.Mark
open Gevrey.Averaging (Admissible)

abbrev Data := Settings (Fin 2)
abbrev Pair := Modal.State (Fin 2)

def index (j : Label) : Fin 2 := if j.2 = .F then 0 else 1

def orbit (m : ℕ) (p : Data) (y : Pair) (T : ℝ) : Orbit Label where
  duration := T
  coeff := Cascade.Hill.profile p.1.1 p.2 y
  active := supportAt m
  low := low m
  low_active := Stage.Restore.low_support m
  v i t := (Modal.flow p.1.1 p.2 y t).2 (index i)

def x (p : Data) (y : Pair) (i : Label) (t : ℝ) :=
  (Modal.flow p.1.1 p.2 y t).1 (index i)

theorem pair_sum (m : ℕ) (f : Fin 2 → ℝ) :
    ∑ i ∈ supportAt m, f (index i) = ∑ j, f j := by
  simp [supportAt,index,Fin.sum_univ_two]

theorem stiffness_eq (m : ℕ) (p : Data) (y : Pair) :
    stiffness (supportAt m) p.1.1 (x p y) = Cascade.Hill.profile p.1.1 p.2 y := by
  funext t
  exact congrArg (p.1.1 + ·) (pair_sum m (fun j => (Modal.flow p.1.1 p.2 y t).1 j ^ 2))

theorem energy_eq (m : ℕ) (p : Data) (y : Pair) (T : ℝ) :
    energy (supportAt m) p.1.1 (x p y) (orbit m p y T).v 0 = Modal.energy p.1.1 y := by
  simp only [energy, mass, orbit, x, Modal.flow_zero, Modal.energy, potential]
  rw [pair_sum m (fun j => y.2 j ^ 2),pair_sum m (fun j => y.1 j ^ 2),add_assoc]

theorem solves (m : ℕ) (p : Data) (y : Pair) (T : ℝ) :
    IsArc (supportAt m) p.1.1 (fun i => p.2 (index i)) (fun _ => 0)
      (x p y) (orbit m p y T).v (Set.Icc 0 T) := by
  intro t _ i _
  have hd := Modal.hasDerivAt_field_iff.mp (Modal.hasDerivAt_flow p.1.1 p.2 y t)
  refine ⟨(hd.1 (index i)).hasDerivWithinAt,?_⟩
  rw [stiffness_eq,mul_zero,zero_mul,sub_zero]
  exact (hd.2 (index i)).hasDerivWithinAt

theorem period_eq (m : ℕ) (p : Data) (y : Pair) (T : ℝ) :
    (orbit m p y T).period = Weights.Old.modalPeriod p.1.1 p.2 y T := rfl

theorem regular {H J T : ℝ} {p : Data} {y : Pair}
    (h : y ∈ sectionSet p.1.1 p.1.2 0)
    (h1 : 1 ≤ H) (hβ : 0 < p.1.1) (hb : Admissible H p.1.1) (he : p.1.2 ≤ H)
    (hf : ∀ i, p.2 i ^ 2 ≤ H)
    (ht : 0 < T) (ha : Admissible J T) (hj : ceiling H ≤ J) (m : ℕ) :
    (orbit m p y T).Regular J := by
  have hH := zero_lt_one.trans_le h1
  have hρ (i : Fin 2) : |p.2 i| ≤ H := by nlinarith [hf i, sq_abs (p.2 i)]
  refine Orbit.regular_of_ideal ?_ (solves m p y T) ?_ (stiffness_eq m p y).symm
    (Cascade.Hill.profile_continuous ..) ha hj
  · refine ⟨h1,ht.le,le_rfl,hβ,hb.2,by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hH).mp hb.1,
      fun _ _ => le_rfl,?_,?_,fun _ _ => le_rfl,fun _ _ => abs_nonneg _,?_⟩
    · exact fun i _ => (hρ (index i)).trans_eq (add_zero _).symm
    · exact fun i _ => (hf (index i)).trans_eq (add_zero _).symm
    · exact fun _ _ => (zero_mul _).symm.le
  · exact (energy_eq m p y T).trans_le (h.2.2.trans_le he)

end Kirchhoff.Unified.Forecast.Native
