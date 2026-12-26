module

public import Kirchhoff.Gevrey.Joint
public import Kirchhoff.Gevrey.OrbitTaylorAligned

@[expose] public section

/-!
# Common distance for two shortened arrays

Take the ordinary maximum on retained coordinates. The passive maximum
is over the union of the two families of retained labels and uses zero
extension. Modes outside that finite union contribute exactly zero.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Cascade Trial EdgeTypes
open Gluing (Pair)

variable {B : Box} {K : ℕ} {p : Pattern B K} (z : Joint p) {D : ℝ}

abbrev passiveIndex := Mode (max z.x.N z.y.N)

def passive (s : Node z.L z.w) (i : z.passiveIndex) : Pair :=
  if i.val ∈ activeAt (edge s) then 0 else
    Scale.rad B.a B.shift (2 * B.ξ) z.x.J i.val.1 •
      (Duhamel.extend (z.x.x (z.P.embed s)) i.val - Duhamel.extend (z.y.x (z.Q.embed s)) i.val)

theorem passive_norm (hD : 0 ≤ D) :
    ‖z.passive‖ ≤ D ↔
      ∀ s, Duhamel.PassiveDiff z.x z.y (z.P.embed s) (z.Q.embed s) D := by
  simp only [pi_norm_le_iff_of_nonneg hD]
  constructor
  · intro h s i hi
    by_cases hs : i.1 ≤ max z.x.N z.y.N
    · have hsi : ‖z.passive s (Trial.mode i hs)‖ ≤ D := h s _
      change i ∉ activeAt (edge s) at hi
      rw [passive, ite_eq_right (show (Trial.mode i hs).val ∉ activeAt (edge s) from hi),
        norm_smul, Real.norm_eq_abs,
        abs_of_pos (Scale.rad_pos ..)] at hsi
      exact hsi
    · have hx : ¬i.1 ≤ z.x.N := by omega
      have hy : ¬i.1 ≤ z.y.N := by omega
      simpa only [Duhamel.extend,dite_eq_right hx,dite_eq_right hy,sub_zero,norm_zero,
        mul_zero] using hD
  · intro h s i
    by_cases hi : i.val ∈ activeAt (edge s)
    · simpa only [passive, ite_eq_left hi, norm_zero] using hD
    rw [passive,ite_eq_right hi,norm_smul,Real.norm_eq_abs,abs_of_pos (Scale.rad_pos ..)]
    exact h s i.val hi


def distance : ℝ :=
  max ‖ActiveInverse.physical I (kind_card p.p p.tag) (z.left - z.right)‖ ‖z.passive‖

theorem distance_nonneg : 0 ≤ z.distance :=
  (norm_nonneg _).trans (le_max_right ..)

theorem bound_iff : z.Bound D ↔ z.distance ≤ D := by
  constructor
  · intro h
    exact max_le ((OrbitTaylor.activeDiff_iff (o := z.x) (o' := z.y) z.P z.Q
      h.nonneg).mp h.active) ((z.passive_norm h.nonneg).mpr h.passive)
  intro h
  have hD := z.distance_nonneg.trans h
  exact ⟨hD, (OrbitTaylor.activeDiff_iff (o := z.x) (o' := z.y) z.P z.Q hD).mpr
    ((le_max_left ..).trans h), (z.passive_norm hD).mp ((le_max_right ..).trans h)⟩

theorem bound_distance : z.Bound z.distance := z.bound_iff.mpr le_rfl

theorem bound_of_estimates (hD : 0 ≤ D)
    (ha : ∀ s, ∀ i : Mode z.L, i.val ∈ activeAt (edge s) →
      ‖z.left s i - z.right s i‖ ≤ D)
    (hp : ∀ s, Duhamel.PassiveDiff z.x z.y (z.P.embed s) (z.Q.embed s) D) :
    z.Bound D := by
  apply z.bound_iff.mpr
  refine max_le ?_ ((z.passive_norm hD).mpr hp)
  exact (ActiveInverse.physical_norm I (kind_card p.p p.tag) hD).mpr
    (fun s i hi _ => ha s i hi)

#print axioms bound_distance
end Kirchhoff.Gevrey.Joint
