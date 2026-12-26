module

public import Kirchhoff.Gevrey.MeanTransferFixed
public import Kirchhoff.Gevrey.Orbit
public import Kirchhoff.Gevrey.ScaleMoments

@[expose] public section

/-!
# Far estimates for actual capped orbits

At a capped fixed point the active positions agree exactly, including the
omitted coordinate. For each passive label we use the short-time variation
and either the slow box constraint or the direct size bound. These imply
the coefficient-jump estimate without invoking any passive recurrence.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Orbit

open Real Set Finset Filter Cascade Trial
open Gluing (Pair slot)
open Trial.ArcTable (fixedInput fixedArc fixedTransfer)
open Kirchhoff.Gevrey.MeanTransfer (Segment)
open scoped Topology

variable {B : Box} {K : ℕ} {p : Pattern B K} (o : Orbit p)

abbrev observedArcs := MeanTransfer.Fixed.arcs o.he (fun _ => o.time) o.x

def stepMean (k : ℕ) := MeanTransfer.Raw.mean o.observedArcs B.β k

def MeanVariation (V : ℝ) := MeanTransfer.Raw.Cap o.N o.w
  (MeanTransfer.Raw.increment o.observedArcs B.β) V

theorem stepMean_eq {s t : Node o.N o.w} (h : Step s t) :
    o.stepMean (stamp s) = (Segment.mk (fun u => Modal.coeff B.β (o.arc s u)) (o.time s)).mean :=
  MeanTransfer.Fixed.arcs_mean o.he (fun _ => o.time) o.x h

theorem localControl :
    MeanTransfer.Fixed.Local (Far.activeMax B.a B.U) o.he (fun _ => o.time) o.x :=
  ⟨fun s t h => (o.short.flight s t h).duration,fun s _ _ => (o.short.bounds s).control⟩

def JumpVariation (Z : ℝ) := MeanTransfer.Raw.Cap o.N o.w
  (MeanTransfer.Raw.jump o.observedArcs B.β) Z

/-- Any endpoints in either far component, in either order. -/
def FarBounds : Prop :=
  ∀ (i : Mode o.N) (s t : ℕ), s ≤ offset o.w (4*o.N) → t ≤ offset o.w (4*o.N) →
    (max s t ≤ offset o.w (4*(i.val.1-K)) ∨
      offset o.w (4*min o.N (i.val.1+K+1)) ≤ min s t) →
    ∀ z : Pair, ‖move (fun k => o.transfer k i) s t z‖ ≤
      Real.exp (B.ξ * B.H o.J i.val.1) * ‖z‖

theorem FarBounds.opNorm_le {o : Orbit p} (h : o.FarBounds)
    (i : Mode o.N) (s t : ℕ) (hs : s ≤ offset o.w (4*o.N)) (ht : t ≤ offset o.w (4*o.N))
    (hf : max s t ≤ offset o.w (4*(i.val.1-K)) ∨
      offset o.w (4*min o.N (i.val.1+K+1)) ≤ min s t) :
    ‖(move (fun k => o.transfer k i) s t).toContinuousLinearMap‖ ≤
      Real.exp (B.ξ * B.H o.J i.val.1) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (h i s t hs ht hf)

theorem far_of_observed {V Z : ℝ}
    (h : MeanTransfer.Fixed.Uniform B (Far.activeMax B.a B.U) Z V K o.J)
    (hj : o.JumpVariation Z) (hm : o.MeanVariation V) : o.FarBounds := by
  intro i s t hs ht hf z
  exact h.move_le o.hw (h := o.he) (time := fun _ => o.time) (x := o.x)
    ⟨o.localControl,hj,hm⟩ i hs ht hf z

theorem eventually_far_of_observed (B : Box) :
    ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K, ∀ Z ≥ (0:ℝ), ∀ V ≥ (0:ℝ),
      ∀ᶠ o in large p, o.JumpVariation Z → o.MeanVariation V → o.FarBounds := by
  filter_upwards [MeanTransfer.Fixed.eventual_uniform B (Far.activeMax B.a B.U)] with K hK
  intro p Z hZ V hV
  filter_upwards [(tendsto_J p).eventually (hK Z hZ V hV)] with o ho
  exact o.far_of_observed ho

end Kirchhoff.Gevrey.Orbit

#print axioms Kirchhoff.Gevrey.Orbit.FarBounds.opNorm_le
#print axioms Kirchhoff.Gevrey.Orbit.eventually_far_of_observed
