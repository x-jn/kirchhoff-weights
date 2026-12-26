module

public import Unified.StageLossOld

@[expose] public section

/-!
# The old orbit in the enlarged label set

The additional zero modes affect neither the physical coefficient,
the weighted phase sum nor the loss. They satisfy the oscillator
equations at any new frequency and damping value.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Arcs Finset

variable {ι : Type*} [DecidableEq ι] {I J : Finset ι} {x v : ι → ℝ → ℝ}
    {β H T r : ℝ} {W ρ d : ι → ℝ}

def pad (I : Finset ι) (x : ι → ℝ → ℝ) (i : ι) :=
  if i ∈ I then x i else 0

theorem pad_mass (h : I ⊆ J) (x : ι → ℝ → ℝ) (t : ℝ) :
    mass J (pad I x) t = mass I x t := by
  rw [mass_pad h (by intro i _ hi; simp [pad,hi])]
  exact sum_congr rfl fun i hi => by simp [pad,hi]

theorem pad_stiffness (h : I ⊆ J) (β : ℝ) (x : ι → ℝ → ℝ) :
    stiffness J β (pad I x) = stiffness I β x := by
  funext t
  rw [stiffness,stiffness,pad_mass h]

theorem pad_energy (h : I ⊆ J) (β : ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) :
    energy J β (pad I x) (pad I v) t = energy I β x v t := by
  rw [energy,energy,pad_mass h,pad_mass h]

theorem pad_weighted (h : I ⊆ J) (β : ℝ) (W : ι → ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) :
    weighted J β W (pad I x) (pad I v) t = weighted I β W x v t := by
  rw [weighted,weighted,pad_stiffness h]
  refine Eq.trans (sum_subset h ?_).symm ?_
  · intro i _ hi
    simp [pad,hi]
  · exact sum_congr rfl fun i hi => by simp [pad,hi]

theorem pad_rate (h : I ⊆ J) (d : ι → ℝ) (v : ι → ℝ → ℝ) :
    rate J d (pad I v) = rate I d v := by
  funext t
  rw [rate,rate]
  congr 1
  refine Eq.trans (sum_subset h ?_).symm ?_
  · intro i _ hi
    simp [pad,hi]
  · exact sum_congr rfl fun i hi => by simp [pad,hi]

theorem pad_loss (h : I ⊆ J) (d : ι → ℝ) (v : ι → ℝ → ℝ) (D : ℝ) :
    loss J d (pad I v) 0 D = loss I d v 0 D := by
  rw [loss,loss,pad_rate h]

theorem pad_arc (h : I ⊆ J) (u : IsArc I β ρ d x v (Set.Icc 0 T)) :
    IsArc J β ρ d (pad I x) (pad I v) (Set.Icc 0 T) := by
  intro t ht i hi
  rw [pad_stiffness h]
  by_cases hk : i ∈ I
  · rw [pad,pad,ite_eq_left hk,ite_eq_left hk]
    exact u t ht i hk
  · simp only [pad,ite_eq_right hk,Pi.zero_apply,mul_zero,sub_zero,and_self]
    exact hasDerivWithinAt_const t (Set.Icc 0 T) (0:ℝ)

theorem pad_bounded (h : I ⊆ J) (u : Bounded I β H T r W ρ d x v)
    (hw : Window J β H T r W ρ d) :
    Bounded J β H T r W ρ d (pad I x) (pad I v) :=
  ⟨hw,pad_arc h u.sol,(pad_energy h _ _ _ _).trans_le u.initial,by
    rw [pad_weighted h]
    exact u.passive⟩

end Kirchhoff.Unified.Stage.Loss
