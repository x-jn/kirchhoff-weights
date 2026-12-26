module

public import Unified.RestoreClock
public import Unified.BootstrapTame

@[expose] public section

/-!
# Summing over the physical steps without counting a switch twice

The source and target readings are indexed separately. Each of these
two maps is injective since its time stamp is prescribed. The target
reading pays for the change of chart at the end of an edge.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade.UniformInverse (first last)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap Finset

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

theorem charge_steps (g : Reading c.m → ℝ) (f : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hf : ∀ (e : Fin M) (i k : c.Time e), k.val = i.val+1 →
      f (c.stamp e i) ≤ g ⟨e,i⟩ + g ⟨e,k⟩) :
    ∑ j ∈ range c.N, f j ≤ 2 * ∑ x, g x := by
  classical
  choose e i k h j using fun s : Fin c.N => c.locate s.isLt
  let b (s : Fin c.N) : Reading c.m := ⟨e s,i s⟩
  let d (s : Fin c.N) : Reading c.m := ⟨e s,k s⟩
  have hb (s : Fin c.N) : index (b s) = s.val := h s
  have hd (s : Fin c.N) : index (d s) = s.val+1 :=
    (c.stamp_succ _ (j s)).trans (congrArg Nat.succ (h s))
  have bi : Function.Injective b :=
    fun s t hst => Fin.ext ((hb s).symm.trans ((congrArg index hst).trans (hb t)))
  have di : Function.Injective d := fun s t hst =>
    Fin.ext (Nat.succ.inj ((hd s).symm.trans ((congrArg index hst).trans (hd t))))
  have hsum (u : Fin c.N → Reading c.m) (hu : Function.Injective u) :
      ∑ s, g (u s) ≤ ∑ x, g x := by
    rw [← sum_image hu.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)
  rw [← Fin.sum_univ_eq_sum_range,two_mul]
  refine le_trans (b := ∑ s : Fin c.N, (g (b s) + g (d s))) ?_ ?_
  · apply sum_le_sum
    intro s _
    exact (congrArg f (h s)).ge.trans (hf _ _ _ (j s))
  rw [sum_add_distrib]
  exact add_le_add (hsum _ bi) (hsum _ di)

variable {E : Type} [PseudoMetricSpace E] (q : Parameters c.m E)

theorem change_positive (x : Reading c.m) : 0 ≤ change q x := by
  unfold change
  split
  · exact dist_nonneg
  split
  · exact dist_nonneg
  exact le_rfl

theorem change_step {e : Fin M} {i k : c.Time e} (hj : k.val = i.val+1) :
    change q ⟨e,i⟩ = dist (q e i) (q e k) := by
  have hu : k.val ≤ (c.m.right e:ℤ)+1 := k.property.2
  have hi : i.val < (c.m.right e:ℤ)+1 := by omega
  have hk : stepTime c.m e i hi = k := Subtype.ext hj.symm
  rw [change,dite_eq_left hi,hk]

end Damping.Sparse
