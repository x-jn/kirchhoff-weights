module

public import Unified.BootstrapPhysical

@[expose] public section

/-!
# Internal and external estimates at each reading

This is the two-line form of the single weighted norm used in the
inverse. The clock and reference are both evaluated in the reading
indexed by the edge, also at a common middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.UniformInverse Cascade.EdgeTypes Restore Weights.Inverse

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R α β C D : ℝ} {U ε : ℕ → ℝ} {z : c.Path} {P : Reference c.m S (ℝ × ℝ)}

def ActiveBound (c : Clock σ p M) (a R α β : ℝ) (U : ℕ → ℝ) (ε : ℕ → ℝ)
    (z : c.Path) (P : Reference c.m S (ℝ × ℝ)) (C : ℝ) : Prop :=
  ∀ e (i : c.Time e),
    let j₀ := I (c.m.kind e)
    let r := radius a R U c.short c.long c.out (c.stamp e i)
    let Y := target c β ε z P e i
    ‖z.1 e i j₀ - Y j₀‖ ≤ C * r ∧
    ∀ j : c.Axis e, j ≠ j₀ →
      ‖z.1 e i j - Y j‖ ≤ C * Real.exp (-α * Profile.distance i.val) * r

theorem bound_iff_active :
    bound c a R α β U ε z P C ↔ ActiveBound c a R α β U ε z P C := by
  have he (e : Fin M) (i : c.Time e) (j : c.Axis e) (hj : j ≠ I (c.m.kind e)) :
      width c.m I α (pureWeight c.m a R U c.short c.long c.out) e i.val j * C =
        C * Real.exp (-α * Profile.distance i.val) *
          radius a R U c.short c.long c.out (c.stamp e i) := by
    rw [width,Profile.weight,Profile.exponent,Wiring.external_other I hj,ite_eq_left rfl]
    unfold pureWeight Clock.stamp
    ring
  constructor
  · intro h e i
    refine ⟨?_,?_⟩
    · have hi := h e i (I (c.m.kind e))
      rw [width_internal,mul_comm] at hi
      exact hi
    intro j hj
    exact (h e i j).trans_eq (he e i j hj)
  intro h e i j
  by_cases hj : j = I (c.m.kind e)
  · subst j
    rw [width_internal,mul_comm]
    exact (h e i).1
  rw [he e i j hj]
  exact (h e i).2 j hj

theorem bound_enlarge (h : bound c a R α β U ε z P C) (hC : 0 < C) (hD : C ≤ D) :
    bound c a R α β U ε z P D := by
  intro e i j
  have ht := h e i j
  have hn := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ht) hC
  exact ht.trans (mul_le_mul_of_nonneg_left hD hn)

end Kirchhoff.Unified.Stage.Bootstrap
