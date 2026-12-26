module

public import Weights.ClusterTrim
public import Weights.ClusterGate
public import Damping.ArcsReference

@[expose] public section

/-!
# Transversality from an active comparison

The reference window is kept fixed during the entire reconstruction.
All marks, including the changing label, use the true central velocity
of the trial arc.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Cascade Set
open Damping.Arcs (Active Aligned Reference activePair speedError stiffness le_amp_fst)

theorem gate_of_aligned {A : Finset Label} {H T β E θ b τ w ε m δ : ℝ}
    {η ρ d : Label → ℝ} {x v f g : Label → ℝ → ℝ} {c : ℝ → ℝ}
    {i l : A} {z : Modal.Mark.Chart ↥A}
    (h : Active A (Damping.Arcs.ceiling H) T ρ d c x v)
    (q : Reference A β H T E θ b τ w ε m η f g i l z)
    (a : Aligned A T δ ρ d η 0 c (stiffness A β f) x v f g)
    (hs : activePair (Damping.Arcs.ceiling H) T * δ < m*w)
    (hv : speedError (Damping.Arcs.ceiling H) T * δ ≤ m) :
    |x l.val τ| < m*w ∧ ∀ t ∈ Icc (τ-w) (τ+w),
      m ≤ ε * (ρ l.val * v l.val t) := by
  have k := q.ideal.ideal_active h.card
  obtain ⟨_,hh,_⟩ := a.hit h k l.property q.gate q.zero q.speed q.width hs hv
  have hd := (le_amp_fst _ _).trans (a.pair h k l.property
    (Ioo_subset_Icc_self (q.gate.inside q.gate.center)))
  rw [q.zero,sub_zero] at hd
  exact ⟨hd.trans_lt hs,hh.sign_speed⟩

end Kirchhoff.Weights.Cluster
