module

public import Damping.TransferArc
public import Damping.TransferComparison
public import Damping.TransferFastProduct

@[expose] public section

/-!
# Reading jumps on the actual finite modal path

The entire path is viewed in one finite ambient set, with zero pairs
allowed. At a middle we always use the active set of the earlier edge.
This convention allows the active sets to change without permuting
states or comparing different spectral labels.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs
open Finset Real

structure ModalPath (ι : Type*) where
  modes : Finset ι
  active : ℕ → Finset ι
  passive : ℕ → Finset ι
  base : ℝ
  frequency : ι → ℝ
  damping : ι → ℝ
  weight : ℕ → ι → ℝ
  perturbation : ℕ → ℝ
  duration : ℕ → ℝ
  x : ℕ → ι → ℝ → ℝ
  v : ℕ → ι → ℝ → ℝ

namespace ModalPath

variable {ι : Type*} [DecidableEq ι] {P : ModalPath ι}
variable {U : ℕ → ℝ} {M C ω κ : ℝ} {s t u n : ℕ}

def osc (P : ModalPath ι) (U : ℕ → ℝ) (u : ℕ) (i : ι) := P.frequency i / U u

def scaledDamping (P : ModalPath ι) (U : ℕ → ℝ) (u : ℕ) (i : ι) := P.damping i / U u

def arc (P : ModalPath ι) (U : ℕ → ℝ) (u : ℕ) : Arc :=
  modalArc P.modes P.base (P.duration u) (P.osc U u) (P.scaledDamping U u) (P.x u) (P.v u)

def atJoin (P : ModalPath ι) (u : ℕ) :=
  activeGap (P.active u) (P.x (u+1)) (P.v (u+1)) (P.x u) (P.v u) 0 (P.duration u)

def massJump (P : ModalPath ι) (u : ℕ) :=
  |mass (P.passive u) (P.x (u+1)) 0 - mass (P.passive u) (P.x u) (P.duration u)|

def momentJump (P : ModalPath ι) (U : ℕ → ℝ) (u : ℕ) :=
  moment (P.passive u) (P.osc U u) (P.x (u+1)) (P.v (u+1)) 0 +
    moment (P.passive u) (P.osc U u) (P.x u) (P.v u) (P.duration u)

def jumpBound (P : ModalPath ι) (U : ℕ → ℝ) (C : ℝ) (u : ℕ) :=
  (2*C+2*C^2) * P.atJoin u + P.massJump u + P.momentJump U u

/-- The slope and curvature bounds follow from these initial bounds. -/
structure Local (P : ModalPath ι) (U : ℕ → ℝ) (C : ℝ) (n : ℕ) : Prop where
  arc : ∀ u < n, Bounded P.modes P.base C (P.duration u) (P.perturbation u)
    (P.weight u) (P.osc U u) (P.scaledDamping U u) (P.x u) (P.v u)
  scale : ∀ u < n, 0 < U u
  split : ∀ u < n, P.modes = P.active u ∪ P.passive u
  disjoint : ∀ u < n, Disjoint (P.active u) (P.passive u)
  bound : ∀ u < n, ∀ i ∈ P.active u, |P.osc U u i| ≤ C

theorem Local.coordinates (h : P.Local U C n) (hu : u < n)
    {i : ι} (hi : i ∈ P.modes) {b : ℝ} (hb : b ∈ Set.Icc 0 (P.duration u)) :
    |P.x u i b| ≤ C ∧ |P.v u i b| ≤ C := by
  have h₀ := h.arc u hu
  have h₁ := h₀.phase_le hb
  have hx : P.x u i b ^ 2 ≤ mass P.modes (P.x u) b :=
    single_le_sum (f := fun j => P.x u j b ^ 2) (fun _ _ => sq_nonneg _) hi
  have hv : P.v u i b ^ 2 ≤ mass P.modes (P.v u) b :=
    single_le_sum (f := fun j => P.v u j b ^ 2) (fun _ _ => sq_nonneg _) hi
  have ht := (add_le_add hx hv).trans h₁
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) h₀.toWindow.pos.le).mp
    rw [sq_abs, pow_two C]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans ht
  · apply (sq_le_sq₀ (abs_nonneg _) h₀.toWindow.pos.le).mp
    rw [sq_abs, pow_two C]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans ht

theorem Local.join (h : P.Local U C n) (hu : u+1 < n) (hρ : 1 ≤ ω / U u) :
    (P.arc U u).jump (P.arc U (u+1)) (ω/U u) (ω/U (u+1)) ≤ P.jumpBound U C u := by
  have hu₀ : u < n := Nat.lt_of_succ_lt hu
  have h₀ := h.arc u hu₀
  have h₁ := h.arc (u+1) hu
  have ha : ∀ i ∈ P.active u, i ∈ P.modes :=
    fun _ hi => by rw [h.split _ hu₀]; exact mem_union_left _ hi
  have hx := fun i hi => h.coordinates hu (ha i hi) (Set.left_mem_Icc.mpr h₁.time)
  have hy := fun i hi => h.coordinates hu₀ (ha i hi) (Set.right_mem_Icc.mpr h₀.time)
  have hh := join_estimate (Ω := P.frequency) h₀.toWindow.pos.le (h.disjoint _ hu₀)
    (h.scale _ hu₀) (h.scale _ hu) hρ (h.bound u hu₀) (fun i hi => (hx i hi).1)
    (fun i hi => (hy i hi).1) (fun i hi => (hy i hi).2) P.base (P.v (u+1))
  rw [← h.split _ hu₀] at hh
  dsimp only [Arc.jump, ModalPath.arc, modalArc]
  rw [extend_eq _ (Set.left_mem_Icc.mpr h₁.time), extend_eq _ (Set.right_mem_Icc.mpr h₀.time)]
  exact hh

def internal (P : ModalPath ι) (U : ℕ → ℝ) (C : ℝ) (t u : ℕ) :=
  if u+1 < t then P.jumpBound U C u else 0

omit [DecidableEq ι] in
theorem jump_nonneg (P : ModalPath ι) (U : ℕ → ℝ) (hC : 0 ≤ C) (u : ℕ) :
    0 ≤ P.jumpBound U C u := by
  have hx : 0 ≤ P.atJoin u := sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) hx) (abs_nonneg _))
    (add_nonneg (moment_nonneg ..) (moment_nonneg ..))

theorem Local.sum_join (h : P.Local U C n) (hC : 0 ≤ C) (ht : t ≤ n)
    (hρ : ∀ u ∈ Ico s t, 1 ≤ ω / U u) :
    ∑ u ∈ Ico s t, Arc.nodeLoss (P.arc U) (fun u => ω / U u) t u ≤
      ∑ u ∈ range n, P.internal U C n u := by
  refine le_trans (sum_le_sum (g := P.internal U C n) ?_) ?_
  · intro u hu
    unfold Arc.nodeLoss internal
    by_cases hj : u+1 < t
    · rw [ite_eq_left hj, ite_eq_left (hj.trans_le ht)]
      exact h.join (hj.trans_le ht) (hρ u hu)
    · rw [ite_eq_right hj]
      split
      · exact P.jump_nonneg U hC u
      · exact le_rfl
  · refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · exact fun u hu => mem_range.mpr ((mem_Ico.mp hu).2.trans_le ht)
    · intro u _ _
      unfold internal
      split
      · exact P.jump_nonneg U hC u
      · exact le_rfl

end ModalPath
end Damping.Transfer
