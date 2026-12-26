module

public import Kirchhoff.Gevrey.StationaryOrbitData
public import Kirchhoff.Gevrey.IdealSlot
public import Kirchhoff.Gevrey.ArcStabilityData
public import Kirchhoff.Gevrey.FixedResidual

@[expose] public section

/-!
# Consecutive inputs of a fixed-energy orbit

The nominal section input stays close to its reference on both tails.
The norm of its change is bounded by the active increment, with all
coordinates taken on the same physical edge. The ideal internal output
at each of two consecutive returns uses the same physical label.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Stationary

open Cascade Trial Filter
open EdgeTypes (kind I S kind_card)
open Gluing (Pair)

variable {B : Box} {K : ℕ} {p : Pattern B K}

/-- Coordinates of the section supplied to the nominal return map. -/
abbrev retained (o : Orbit p) (s : Node o.N o.w) :=
  Active.input I (kind_card p.p p.tag) o.x s

/-- Limiting point in the marked section of the same half. -/
abbrev center (o : Orbit p) (s : Node o.N o.w) :=
  if (Wiring.time s).val ≤ 0 then p.z (kind p.p p.tag s.1)
  else p.z' (kind p.p p.tag s.1)

/-- Internal component of the nominal return evaluated on the trial input. -/
def nominalCore (o : Orbit p) (s : Node o.N o.w) : Pair :=
  p.familyMap (kind p.p p.tag s.1) (Wiring.time s).val
    (retained o s) (I (kind p.p p.tag s.1))

theorem retained_error (o : Orbit p) (s : Node o.N o.w) :
    ‖retained o s - p.x (kind p.p p.tag s.1) (Wiring.time s).val‖ ≤ Scale.eps o.J := by
  have h := FixedResidual.input_error I (kind_card p.p p.tag)
    o.mem B.hα.le rfl (Scale.eps_pos o.J).le s
  have he : Active.reference I (kind_card p.p p.tag) o.data s =
      p.x (kind p.p p.tag s.1) (Wiring.time s).val :=
    EdgeSampling.extract_table p.tag p.x s
  rw [← he]
  exact h

theorem retained_near (p : Pattern B K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : Orbit p) (s : Node o.N o.w),
      ‖retained o s - center o s‖ ≤ Scale.eps o.J + C * fade B.μ (Trial.depth s) := by
  obtain ⟨C,hC,hc⟩ := EdgeSampling.converges p.family.continued p.family.rate
  refine ⟨C,hC,?_⟩
  intro o s
  have h := hc (kind p.p p.tag s.1) (Wiring.time s).val
  rw [Wiring.depth_time] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (retained_error o s) h)


theorem eventually_retained (p : Pattern B K) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ o in Orbit.large p, ∀ s : Node o.N o.w, D ≤ Trial.depth s →
      ‖retained o s - center o s‖ ≤ r := by
  obtain ⟨C,hC,hc⟩ := retained_near p
  have ht := (fade_tendsto B.hμ).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (half_pos hr)] with D hd
  filter_upwards [(Orbit.tendsto_J p).eventually
    (Scale.eps_tendsto.eventually_le_const (half_pos hr))] with o ho s hs
  apply (hc o s).trans
  exact (add_le_add ho ((mul_le_mul_of_nonneg_left (fade_mono B.hμ.le hs) hC).trans hd)).trans_eq
    (add_halves r)

theorem retained_change (o : Orbit p) {e : Fin (4*o.N)}
    {i j : Fin (Trial.length o.w e.val + 1)}
    (hc : chart (⟨e,i⟩ : Node o.N o.w) = chart (⟨e,j⟩ : Node o.N o.w)) :
    ‖retained o ⟨e,j⟩ - retained o ⟨e,i⟩‖ ≤ activeCost o ⟨e,i⟩ ⟨e,j⟩ := by
  let s : Node o.N o.w := ⟨e,i⟩
  let t : Node o.N o.w := ⟨e,j⟩
  apply (pi_norm_le_iff_of_nonneg (activeCost_nonneg o s t)).mpr
  intro a
  let v := Active.modeAt I (kind_card p.p p.tag) s a
  let v' := Active.modeAt I (kind_card p.p p.tag) t a
  have he : v = v' := Subtype.ext (IdealSlot.mode_label (k := kind p.p p.tag e)
    s t (kind_card p.p p.tag e) (kind_card p.p p.tag e) rfl hc a)
  change ‖o.x t v' - o.x s v‖ ≤ _
  rw [← he]
  exact activeCost_bound o s t v (Active.modeAt_active I (kind_card p.p p.tag) s a)

#print axioms eventually_retained
#print axioms retained_change
#print axioms retained_error
#print axioms retained_near

end Kirchhoff.Gevrey.Stationary
