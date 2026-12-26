module

public import Damping.ArcsProfile
public import Damping.ArcsExistence

@[expose] public section

/-!
# Finite supports in an arbitrary ambient label type

The forward solution can be taken to vanish off the prescribed support
and can subsequently be read on any larger support. No cardinality or
frequency bound is used by the existence theorem.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*} {I J : Finset ι} {β H T : ℝ} {ρ d : ι → ℝ} {x v : ι → ℝ → ℝ}

theorem mass_restrict (I : Finset ι) (x : ι → ℝ → ℝ) (t : ℝ) :
    mass Finset.univ (fun i : I => x i.val) t = mass I x t :=
  Finset.sum_coe_sort I (fun i => x i t ^ 2)

theorem arc_restrict :
    IsArc I β ρ d x v (Icc 0 T) ↔
      IsArc Finset.univ β (fun i : I => ρ i.val) (fun i => d i.val)
        (fun i => x i.val) (fun i => v i.val) (Icc 0 T) := by
  constructor
  · intro h t ht i _
    simp only [stiffness, mass_restrict]
    exact h t ht i.val i.property
  · intro h t ht i hi
    have hh := h t ht ⟨i, hi⟩ (Finset.mem_univ _)
    simp only [stiffness, mass_restrict] at hh
    exact hh

/-- This version keeps the same ambient labels for the ideal active
system and for all supports occurring in a comparison. -/
theorem support_exists (I : Finset ι) (hβ : 0 < β) (ρ d : ι → ℝ)
    (hd : ∀ i ∈ I, 0 ≤ d i) (X V : ι → ℝ) (T : ℝ) :
    ∃ x v : ι → ℝ → ℝ, (∀ i ∈ I, x i 0 = X i ∧ v i 0 = V i) ∧
      (∀ i ∉ I, x i = 0 ∧ v i = 0) ∧ IsArc I β ρ d x v (Icc 0 T) ∧
      ∀ y w : ι → ℝ → ℝ, (∀ i ∈ I, y i 0 = X i ∧ w i 0 = V i) →
        IsArc I β ρ d y w (Icc 0 T) →
        ∀ t ∈ Icc 0 T, ∀ i ∈ I, x i t = y i t ∧ v i t = w i t := by
  classical
  obtain ⟨f, g, hs, ha, hu⟩ := finite_arc_exists_unique hβ
    (fun i : I => ρ i.val) (fun i => d i.val) (fun i => hd _ i.property)
    (fun i => X i.val) (fun i => V i.val) T
  let pad := fun (p : I → ℝ → ℝ) i => if hi : i ∈ I then p ⟨i, hi⟩ else 0
  have he (p : I → ℝ → ℝ) : (fun i : I => pad p i.val) = p := by
    funext i
    simp [pad, i.property]
  refine ⟨pad f, pad g, ?_, ?_, arc_restrict.mpr ?_, ?_⟩
  · intro i hi
    simpa only [pad, dite_eq_left hi] using hs ⟨i, hi⟩
  · intro i hi
    simp [pad, hi]
  · rw [he, he]
    exact ha
  · intro y w hinit hy t ht i hi
    have hh := hu (fun j : I => y j.val) (fun j => w j.val)
      (fun j => hinit _ j.property) (arc_restrict.mp hy) t ht ⟨i, hi⟩
    simpa only [pad, dite_eq_left hi] using hh

theorem mass_pad (h : I ⊆ J) (hx : ∀ i ∈ J, i ∉ I → x i = 0) (t : ℝ) :
    mass J x t = mass I x t := by
  symm
  exact Finset.sum_subset h fun i hi ho => by simp [hx i hi ho]

theorem IsArc.pad (h : IsArc I β ρ d x v (Icc 0 T)) (hsub : I ⊆ J)
    (hz : ∀ i ∈ J, i ∉ I → x i = 0 ∧ v i = 0) :
    IsArc J β ρ d x v (Icc 0 T) := by
  intro t ht i hi
  by_cases hu : i ∈ I
  · rw [stiffness, mass_pad hsub (fun j hj ho => (hz j hj ho).1)]
    exact h t ht i hu
  · obtain ⟨hx,hv⟩ := hz i hi hu
    rw [hx,hv]
    simp only [Pi.zero_apply, mul_zero, sub_zero, and_self]
    exact hasDerivWithinAt_const t (Icc 0 T) (0:ℝ)


/-- An undamped comparison with no passive labels needs no small
weighted input condition. -/
theorem ideal_bounded (hH : 1 ≤ H) (hT : 0 ≤ T) (hβ : 0 < β)
    (hb : β ≤ H) (hk : 1 ≤ H * β) (hρ : ∀ i ∈ I, |ρ i| ≤ H)
    (hρ₂ : ∀ i ∈ I, ρ i ^ 2 ≤ H) (h : IsArc I β ρ 0 x v (Icc 0 T))
    (he : energy I β x v 0 ≤ H) : Bounded I β H T 0 0 ρ 0 x v := by
  have hw : Window I β H T 0 0 ρ 0 := by
    refine ⟨hH,hT,le_rfl,hβ,hb,hk,fun _ _ => le_rfl,?_,?_,fun _ _ => le_rfl,?_,?_⟩
    · simpa only [Pi.zero_apply, add_zero] using hρ
    · simpa only [Pi.zero_apply, add_zero] using hρ₂
    · exact fun i _ => abs_nonneg _
    · simp
  exact ⟨hw,h,he,by simp [weighted]⟩

theorem ideal_exists (hH : 1 ≤ H) (hT : 0 ≤ T) (hβ : 0 < β)
    (hb : β ≤ H) (hk : 1 ≤ H * β) (hρ : ∀ i ∈ I, |ρ i| ≤ H)
    (hρ₂ : ∀ i ∈ I, ρ i ^ 2 ≤ H) (he : energy I β x v 0 ≤ H) :
    ∃ y w, (∀ i ∈ I, y i 0 = x i 0 ∧ w i 0 = v i 0) ∧
      Bounded I β H T 0 0 ρ 0 y w := by
  obtain ⟨y,w,h₀,_,h,_⟩ := support_exists I hβ ρ 0 (fun _ _ => le_rfl)
    (fun i => x i 0) (fun i => v i 0) T
  refine ⟨y,w,h₀,ideal_bounded hH hT hβ hb hk hρ hρ₂ h ?_⟩
  have hx : mass I y 0 = mass I x 0 :=
    Finset.sum_congr rfl fun i hi => by rw [(h₀ i hi).1]
  have hv : mass I w 0 = mass I v 0 :=
    Finset.sum_congr rfl fun i hi => by rw [(h₀ i hi).2]
  rw [energy, hx, hv]
  exact he

end Damping.Arcs
