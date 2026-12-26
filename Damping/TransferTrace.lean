module

public import Damping.TransferInitial
public import Damping.TransferReading
public import Unified.StageCalendar

@[expose] public section

/-!
# A trace of finite modal arcs

The mode set is the union of the finite supports needed on the path.
The time, coefficient, derivative and weight are computed from the
frequencies and the states. No continuity at a join is required.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits
open Kirchhoff.Unified.Stage (radius)
open Finset Real

structure Trace (ι : Type*) where
  modes : Finset ι
  active : ℕ → Finset ι
  generation : ι → ℕ
  frequency : ι → ℝ
  friction : ℝ → ℝ
  base : ℝ
  duration : ℕ → ℝ
  x : ℕ → ι → ℝ → ℝ
  v : ℕ → ι → ℝ → ℝ

def unit (a R : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (u : ℕ) :=
  freq R a (nodeGen S H p u)

namespace Trace

variable {ι : Type*} [DecidableEq ι]

def passive (F : Trace ι) (u : ℕ) := F.modes \ F.active u

def path (F : Trace ι) (a R : ℝ) (U S H : ℕ → ℝ) (p : ℕ → ℕ) : ModalPath ι where
  modes := F.modes
  active := F.active
  passive := F.passive
  base := F.base
  frequency := F.frequency
  damping i := Real.sqrt F.base * F.friction (F.frequency i)
  weight u := weight a R F.generation (F.active u)
  perturbation := radius a R U S H p
  duration := F.duration
  x := F.x
  v := F.v

def sigma (F : Trace ι) (a R : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (u : ℕ) :=
  moment (F.passive u) (relative a R (nodeGen S H p u) F.frequency) (F.x u) (F.v u) 0

def coefficient (F : Trace ι) (u : ℕ) := stiffness F.modes F.base (F.x u)

def param (F : Trace ι) (u w : ℕ) :=
  parameter F.modes (F.passive u) F.base (F.x w) (F.v w) 0

def N4 (F : Trace ι) (a R : ℝ) (u w : ℕ) :=
  fourth a R F.generation F.modes (F.active u) (F.x w) (F.v w)

structure Valid (F : Trace ι) (a R B L C T ε : ℝ)
    (U S H : ℕ → ℝ) (p : ℕ → ℕ) (n : ℕ) : Prop where
  box : ∀ u < n, Box a R F.base B L C U S H F.generation F.frequency F.friction
    F.modes (F.active u) (nodeGen S H p u)
  active : ∀ u < n, F.active u ⊆ F.modes
  card : ∀ u < n, (F.active u).card ≤ 3
  times : ∀ u < n, F.duration u ∈ Set.Icc 0 T
  sol : ∀ u < n, IsArc F.modes F.base (relative a R (nodeGen S H p u) F.frequency)
    (decay a R F.base (nodeGen S H p u) F.frequency F.friction) (F.x u) (F.v u) (Set.Icc 0 T)
  energy : ∀ u < n, Arcs.energy F.modes F.base (F.x u) (F.v u) 0 ≤ C
  initial : ∀ u < n, F.N4 a R u u ≤ ε
  target : ∀ u, u+1 < n → F.N4 a R u (u+1) ≤ ε
  size : ε ≤ 1
  small : C*ε ≤ 1
  margin : boost C T * (Arcs.ceiling C * ε) ≤ 1
  nonneg : 0 ≤ ε

variable {F : Trace ι} {a R B L C T ε : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {u n : ℕ}

theorem Valid.split (h : F.Valid a R B L C T ε U S H p n) (hu : u < n) :
    F.modes = F.passive u ∪ F.active u := by
  ext i
  simp only [passive, mem_union, mem_sdiff]
  exact ⟨fun hi => or_iff_not_imp_right.mpr fun hn => ⟨hi,hn⟩,
    fun hi => hi.elim And.left fun hi => h.active u hu hi⟩

theorem Valid.bounded (h : F.Valid a R B L C T ε U S H p n) (hu : u < n)
    {D : ℝ} (hD : D ∈ Set.Icc 0 T) :
    Bounded F.modes F.base C D (radius a R U S H p u) (weight a R F.generation (F.active u))
      (relative a R (nodeGen S H p u) F.frequency)
      (decay a R F.base (nodeGen S H p u) F.frequency F.friction) (F.x u) (F.v u) := by
  have hc := zero_le_one.trans (h.box u hu).one
  have hb : boost C D ≤ boost C T := by
    unfold boost
    gcongr
    exact hD.2
  exact (h.box u hu).bounded hD.1 ((h.sol u hu).mono (Set.Icc_subset_Icc_right hD.2))
    (h.energy u hu) (h.initial u hu) ((mul_le_mul_of_nonneg_right hb
      (mul_nonneg (hc.trans (ceiling_ge hc)) h.nonneg)).trans h.margin)

theorem Valid.full (h : F.Valid a R B L C T ε U S H p n) (hu : u < n) :
    Bounded F.modes F.base C T (radius a R U S H p u) (weight a R F.generation (F.active u))
      (relative a R (nodeGen S H p u) F.frequency)
      (decay a R F.base (nodeGen S H p u) F.frequency F.friction) (F.x u) (F.v u) :=
  h.bounded hu (Set.right_mem_Icc.mpr ((h.times u hu).1.trans (h.times u hu).2))

theorem Valid.local_path (h : F.Valid a R B L C T ε U S H p n) :
    (F.path a R U S H p).Local (unit a R S H p) C n := by
  refine ⟨fun u hu => h.bounded hu (h.times u hu), ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hw := (h.box u hu).schedule
    exact freq_pos hw.rpos hw.apos _
  · intro u hu
    exact (h.split hu).trans (union_comm ..)
  · exact fun _ _ => disjoint_sdiff
  · exact fun u hu _ hi =>
      ((h.box u hu).active (h.active u hu hi) hi).trans (h.box u hu).bound

theorem Valid.sigma_small (h : F.Valid a R B L C T ε U S H p n) (hu : u < n) :
    F.sigma a R S H p u ≤ radius a R U S H p u :=
  (h.box u hu).sigma_small sdiff_subset disjoint_sdiff.symm (h.initial u hu) h.small

theorem Valid.target_phase (h : F.Valid a R B L C T ε U S H p n) (hu : u+1 < n) :
    (F.path a R U S H p).targetPhase u ≤ C := by
  have hw := h.box u (Nat.lt_of_succ_lt hu)
  exact (hw.phase_subset sdiff_subset (F.x (u+1)) (F.v (u+1))).trans
    ((h.target u hu).trans (h.size.trans hw.one))

theorem Valid.slow (h : F.Valid a R B L C T ε U S H p n) (hu : u < n) :
    ∀ i ∈ F.passive u, |relative a R (nodeGen S H p u) F.frequency i| ≤
      C * radius a R U S H p u * weight a R F.generation (F.active u) i :=
  fun _ hi => (h.box u hu).passive (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2

theorem Valid.active_damping (h : F.Valid a R B L C T ε U S H p n) (hu : u < n) :
    ∀ i ∈ F.active u, decay a R F.base (nodeGen S H p u) F.frequency F.friction i ≤
      radius a R U S H p u := by
  intro i hi
  have hc := (h.box u hu).drag_cost (h.active u hu hi)
  simpa only [radius, cost, ite_eq_left hi, mul_one] using hc

end Trace
end Damping.Transfer.Modal
