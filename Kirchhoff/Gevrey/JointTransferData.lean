module

public import Kirchhoff.Gevrey.Joint
public import Kirchhoff.Gevrey.OrbitTaylorAligned
public import Kirchhoff.Gevrey.AlignedPhysical

@[expose] public section

/-!
# Transfer comparison on a common prefix

The two endpoints of the actual step are not in general both embedded
nodes. Every bound below uses the transfers at the two embedded sources.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Cascade Trial Cascade.EdgeTypes Filter

variable {B : Box} {K : ℕ} {p : Pattern B K}

structure Transfer (z : Joint p) (C D : ℝ) : Prop where
  matched : Aligned.Matched K z.P z.Q z.x.transfer z.y.transfer (C * D)
  slow : ∀ s t : Node z.L z.w, Step s t → ∀ i : Mode z.L,
    ‖(z.x.transfer (stamp (z.P.embed s)) (z.P.embedMode i)).toContinuousLinearMap -
      (z.y.transfer (stamp (z.Q.embed s)) (z.Q.embedMode i)).toContinuousLinearMap‖ ≤
        C * (B.a^i.val.1 / B.a^gen s) * D

/-- The wait on the common prefix can be half a prescribed wait at the
terminal chart. This lower bound includes that endpoint. -/
theorem eventually_wait (p : Pattern B K) (n : ℕ) :
    ∀ᶠ z in large p, ∀ j, 3 * n ≤ z.w j := by
  filter_upwards [(tendsto_J p).eventually (eventually_ge_atTop (6 * n))] with z hz j
  have hh : (z.J : ℝ)^2 ≤ (B.base z.J j : ℝ) := by
    rw [Box.base, Scale.cast_base]
    exact Scale.H_sq_le B.ha B.hshift B.hratio _ _
  have h : z.J^2 ≤ B.base z.J j := by exact_mod_cast hh
  have hlow : 6 * n ≤ B.base z.J j :=
    (hz.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans h
  exact le_trans (by omega) (z.hw j)

/-- The Taylor approximation stops at the immediate successor of the
embedded source, before the additional returns of the shortening plan. -/
theorem local_control (z : Joint p) {C δ D : ℝ} {n : ℕ}
    (ha : OrbitTaylor.Control p C δ n z.J) (hw : ∀ j, 3 * n ≤ z.w j)
    (hD : z.Bound D) {s t : Node z.L z.w} (h : Step s t) :
    OrbitTaylor.Result z.x z.y (z.P.embed s) (z.P.walk h 0 (Nat.zero_le _))
      (z.Q.embed s) (z.Q.walk h 0 (Nat.zero_le _))
      (kind p.p p.tag s.1) (Wiring.time s).val
      (kind_card p.p p.tag s.1) ((kind_card p.p p.tag s.1).trans (congrArg slotCount h.1))
      (kind_card p.p p.tag s.1) ((kind_card p.p p.tag s.1).trans (congrArg slotCount h.1))
      C δ D :=
  OrbitTaylor.Control.matched z.P z.Q ha z.hx z.hy z.hR h (hw _)
    hD.nonneg (hD.active s) (hD.passive s)

#print axioms eventually_wait
#print axioms local_control

end Kirchhoff.Gevrey.Joint
