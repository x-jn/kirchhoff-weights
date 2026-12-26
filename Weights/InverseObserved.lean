module

public import Weights.InverseTrial

@[expose] public section

/-!
# Comparing the finitely many measured outputs

Only two inputs are used in the mixed difference argument. When
the inputs coincide, the mixed bound forces the outputs to agree,
and the same argument applies to each modal transfer. Thus the
function notation in the local comparison entails no extension or
regularity assumption on the physical stopped outputs.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse

variable {J : Type*} [Fintype J] {x y x' y' z : Space J} {s : J → ℝ}
    {F : Space J → Space J} {M : J → Space J → Transfer} {η w : ℝ}

structure Observed (F : Space J → Space J) (M : J → Space J → Transfer)
    (s : J → ℝ) (x y x' y' : Space J) (η : ℝ) : Prop where
  ordinary : ‖(y'-x')-(F y-F x)‖ ≤ η * ‖y-x‖
  exterior : ∀ j, s j < 1 → ∃ T U : Transfer,
    x' j = T (x j) ∧ y' j = U (y j) ∧ ‖U-M j y‖ ≤ η ∧
    ‖(U-T)-(M j y-M j x)‖ ≤ η * ‖y-x‖

structure ObservedPair (s : J → ℝ) (y y' z : Space J) (w : ℝ) : Prop where
  ordinary : ∀ j, ‖y' j-z j‖ ≤ w
  exterior : ∀ j, s j < 1 → ∃ T U : Transfer,
    y' j = T (y j) ∧ z j = U (y j) ∧ ‖T-U‖ ≤ w

private theorem observations {E G : Type*} [SeminormedAddCommGroup E] [NormedAddCommGroup G]
    {u v : E} {a b : G} {f : E → G}
    (h : ‖(b-a)-(f v-f u)‖ ≤ η * ‖v-u‖) :
    ∃ g : E → G, g u = a ∧ g v = b := by
  classical
  refine ⟨fun z => if z = u then a else b,ite_eq_left rfl,?_⟩
  by_cases he : v = u
  · subst v
    rw [sub_self,sub_zero,sub_self,norm_zero,mul_zero] at h
    have heq : b = a := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    simp [heq]
  exact ite_eq_right he

theorem ObservedPair.comparison (h : ObservedPair s y y' z w) (hw : 0 ≤ w) :
    OutputComparison s y y' z w :=
  ⟨(pi_norm_le_iff_of_nonneg hw).mpr h.ordinary,h.exterior⟩

theorem Observed.mixed (h : Observed F M s x y x' y' η) :
    ∃ f : Space J → Space J, f x = x' ∧ f y = y' ∧ Mixed F M s f x y η := by
  obtain ⟨f,hx,hy⟩ := observations h.ordinary
  refine ⟨f,hx,hy,?_,?_⟩
  · rw [hx,hy]
    exact h.ordinary
  · intro j hj
    obtain ⟨T,U,ht,hu,hv,ha⟩ := h.exterior j hj
    obtain ⟨A,h₁,h₂⟩ := observations ha
    refine ⟨A,?_⟩
    rw [hx,hy,h₁,h₂]
    exact ⟨ht,hu,hv,ha⟩

end Kirchhoff.Weights.Inverse
