module

public import Kirchhoff.Gevrey.PhysicalBandRegular

@[expose] public section

/-!
# Converting local chronological errors into cut coordinates
-/

noncomputable section

namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Cascade.Directions Filter
open Cascade.BandTransport (cell)

variable {B : Box} {K : ℕ} {p : Pattern B K} {δ : ℝ}

theorem Cells.stamp_error (h : Cells p) (hδ : 0 < δ) :
    ∀ᶠ o in Orbit.large p, ∀ i : Mode o.N, ∀ m < 4*o.N, m ∈ bands K i.val →
      ∀ j < length o.w m,
        ‖factors (fun k => o.transfer k i) (offset o.w m) j -
          cell p.route o.w i.val m j‖ ≤ δ := by
  filter_upwards [h δ hδ] with o ho i m hm hi j hj
  exact ho (node hm hj.le) (node hm hj) ⟨rfl,rfl⟩ i hi

theorem Cells.near (h : Cells p) (hδ : 0 < δ) :
    ∀ᶠ o in Orbit.large p, ∀ i : Mode o.N, ∀ r : ℕ, r/2 < 4*o.N → r/2 ∈ bands K i.val →
      ∀ j < (observed o i r).count,
        ‖(observed o i r).A j - p.route.A i.val r j‖ ≤ δ := by
  filter_upwards [h.stamp_error hδ] with o ho i r hr hi j hj
  let m := r/2
  have hm : m < 4*o.N := hr
  have he := ho i m hm hi
  have hcases : r = 2*m ∨ r = 2*m+1 := by dsimp [m]; omega
  change j < o.w (halfMark r) at hj
  unfold observed
  rcases hcases with hu | hu
  · rw [hu, show halfMark (2*m) = m by unfold halfMark; omega] at hj
    have hz := he (o.w m - (j+1)) (by unfold length; omega)
    rw [cell, ite_eq_left (by omega), show o.w m - (o.w m - (j+1) + 1) = j by omega] at hz
    rw [hu, A_even, ← norm_adjugate_sub, adjugate_adjugate]
    exact hz
  · rw [hu, show halfMark (2*m+1) = m+1 by unfold halfMark; omega] at hj
    have hz := he (o.w m + 1 + j) (by unfold length; omega)
    rw [cell, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left] at hz
    rw [hu, A_odd, factors, Nat.add_assoc]
    exact hz

theorem Cells.flight (h : Cells p) (hδ : 0 < δ) :
    ∀ᶠ o in Orbit.large p, ∀ i : Mode o.N, ∀ r : ℕ, r/2 < 4*o.N → r/2 ∈ bands K i.val →
      (p.route.data i.val r).out →
        ‖(observed o i r).flight - (p.route.data i.val r).flight‖ ≤ δ := by
  filter_upwards [h.stamp_error hδ] with o ho i r hr hi _
  have hz := ho i (r/2) hr hi (o.w (r/2)) (by unfold length; omega)
  rw [cell, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl] at hz
  exact hz

end Kirchhoff.Gevrey.PhysicalBand
