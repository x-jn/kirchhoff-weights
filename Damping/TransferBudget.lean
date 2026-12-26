module

public import Damping.SparseTame

@[expose] public section

/-!
# Extracting a single term of the physical tame sum

This bound precedes the choice of the stop. There is no term involving
an actual solution arc in the sum.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap
open Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R κ : ℝ} {U : ℕ → ℝ} {Y Y₀ : cl.State}
    {q : Parameters cl.m (ℝ × ℝ)}

theorem term_le (h : Schedule a R U cl.short cl.long)
    (ht : 2 * tameSum (pureWeight cl.m a R U cl.short cl.long cl.out) q Y Y₀ ≤ κ)
    (e : Fin M) (i : cl.Time e) :
    ‖Y e i - Y₀ e i‖ + radius a R U cl.short cl.long cl.out (cl.stamp e i) ≤ κ := by
  let w := pureWeight cl.m a R U cl.short cl.long cl.out
  let F (x : Reading cl.m) := ‖Y x.1 x.2 - Y₀ x.1 x.2‖ + w x.1 x.2.val + Bootstrap.change q x
  have hp (x : Reading cl.m) : 0 ≤ F x :=
    add_nonneg (add_nonneg (norm_nonneg _) (h.radius_pos _ _).le) (Sparse.change_positive cl q x)
  have he : F ⟨e,i⟩ ≤ ∑ x, F x := single_le_sum (fun x _ => hp x) (mem_univ _)
  have hh := sum_nonneg (s := univ) (fun x _ => hp x)
  change 2 * ∑ x, F x ≤ κ at ht
  have hk : ∑ x, F x ≤ κ := by linarith only [hh,ht]
  exact (le_add_of_nonneg_right (Sparse.change_positive cl q ⟨e,i⟩)).trans (he.trans hk)

end Damping.Transfer.Modal

