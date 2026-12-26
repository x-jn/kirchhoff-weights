module

public import Kirchhoff.Gevrey.OrbitTaylorData
public import Kirchhoff.Gevrey.IdealSlot
public import Kirchhoff.Gevrey.IdealTaylor

@[expose] public section

/-!
# A common variational row for two actual short arcs

The nominal stopping clocks for the two arcs may have different signed
indices. They lie on one branch of the same cut and have close inputs to
the same profile center. The nominal strict Taylor estimate can therefore
be applied at the externally prescribed index. The discrepancy from the
true difference is estimated separately in each physical receiving slot.
-/

noncomputable section
namespace Kirchhoff.Gevrey.OrbitTaylor

open Cascade Cascade.Trial Cascade.EdgeTypes Filter
open ArcStability (ActiveDiff Stable returned)

variable {B : Box} {K J n : ℕ} {p : Pattern B K}
  {o o' : Orbit p} {s t : Node o.N o.w} {s' t' : Node o'.N o'.w}
  {k : EdgeTypes.K p.p Bool} {i : ℤ} {C L r ε δ D : ℝ}

theorem input_diff (he : edge s = edge s') (hc : chart s = chart s')
    (hs : Fintype.card (S k) = slotCount (edge s))
    (hs' : Fintype.card (S k) = slotCount (edge s'))
    (hD : 0 ≤ D) (hx : ActiveDiff o o' s s' D) :
    ‖read o s k hs - read o' s' k hs'‖ ≤ D := by
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro j
  exact hx _ _ (IdealSlot.mode_label s s' hs hs' he hc j) (profileSlot_active _ _ _)

theorem returned_eq (o : Orbit p) {s t : Node o.N o.w} (h : Step s t)
    (hk : k = kind p.p p.tag s.1) (hn : 0 < n) (hi : Near n i (Wiring.time s).val)
    (hs : Fintype.card (S k) = slotCount (edge s))
    (ht : Fintype.card (S k) = slotCount (edge t)) (j : S k) :
    p.familyMap k i (read o s k hs) j = returned o s (IdealSlot.output h ht j) := by
  rw [map_eq p k hn hi]
  exact IdealSlot.map_eq_of_kind o h hk hs ht j

theorem output_diff (h : Step s t) (h' : Step s' t') (he : edge s = edge s')
    (hc' : chart t = chart t') (hk : k = kind p.p p.tag s.1) (hn : 0 < n)
    (hi : Near n i (Wiring.time s).val) (hi' : Near n i (Wiring.time s').val)
    (hs : Fintype.card (S k) = slotCount (edge s))
    (ht : Fintype.card (S k) = slotCount (edge t))
    (hs' : Fintype.card (S k) = slotCount (edge s'))
    (ht' : Fintype.card (S k) = slotCount (edge t'))
    (hε : 0 ≤ ε) (hD : 0 ≤ D) (hr : ArcStability.Result o o' s t s' t' C ε D) :
    ‖read o t k ht - read o' t' k ht' -
      (p.familyMap k i (read o s k hs) - p.familyMap k i (read o' s' k hs'))‖ ≤ ε * D := by
  have hk' : k = kind p.p p.tag s'.1 := hk.trans (kind_compatible p.p p.tag he)
  have het := h.1.symm.trans (he.trans h'.1)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε hD)).mpr
  intro j
  simp only [Pi.sub_apply]
  rw [returned_eq o h hk hn hi hs ht j, returned_eq o' h' hk' hn hi' hs' ht' j]
  exact hr.output (IdealSlot.output h ht j) (IdealSlot.output h' ht' j)
    (IdealSlot.mode_label t t' ht ht' het hc' j) (IdealSlot.output_ne_mark h ht j)

/-- The same ideal profile controls the two nominal clocks as well as the
active difference after subtracting the specified derivative. -/
theorem control_of_stable (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hn : 0 < n)
    (htaylor : p.IdealTaylor L r (δ / 2))
    (hclose : Close p r n J) (hst : Stable p L C (δ / 2) J) :
    Control p C δ n J := by
  intro o o' ho ho' hR s t s' t' h h' he hc hc' k i hk hi hi'
    hs ht hs' ht' D hD hx hp
  have hk' : k = kind p.p p.tag s'.1 := hk.trans (kind_compatible p.p p.tag he)
  have hq := hclose o ho s hk hs i hi
  have hq' := hclose o' ho' s' hk' hs' i hi'
  have hact := input_diff he hc hs hs' hD hx
  have hclock : |p.nominal o.x s - p.nominal o'.x s'| ≤ L * D := by
    rw [nominal_eq o s hk hs hn hi, nominal_eq o' s' hk' hs' hn hi']
    exact ((htaylor.profile k i).time hq hq').trans (mul_le_mul_of_nonneg_left hact hL)
  have hf := hst o o' ho ho' hR s t s' t' h h' he hc hc' D hD hx hp hclock
  have hhalf : 0 ≤ δ / 2 := div_nonneg hδ (by norm_num)
  refine ⟨?_, hf.duration, hf.coefficient,
    hf.time_error.trans (mul_le_mul_of_nonneg_right (half_le_self hδ) hD)⟩
  have hout := output_diff h h' he hc' hk hn hi hi' hs ht hs' ht' hhalf hD hf
  have hstrict := ((htaylor.profile k i).strict hq hq').trans
    (mul_le_mul_of_nonneg_left hact hhalf)
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (p.familyMap k i (read o s k hs) - p.familyMap k i (read o' s' k hs')) _).trans
  exact (add_le_add hout hstrict).trans_eq (by rw [← add_mul, add_halves])

/-- Choose the coefficient and time constant before the tolerance,
the tail threshold, and all finite problems. -/
theorem eventually_control_of_stable (p : Pattern B K)
    (h : ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ J : ℕ in atTop, Stable p L C ε J) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧
      ∀ᶠ J : ℕ in atTop, Control p C δ n J := by
  obtain ⟨L, hL, ht⟩ := p.idealTaylor
  obtain ⟨C, hC, hst⟩ := h L
  refine ⟨C, hC, fun δ hδ => ?_⟩
  obtain ⟨r, hr, htaylor⟩ := ht _ (half_pos hδ)
  obtain ⟨n, hn, hclose⟩ := eventually_close p hr
  refine ⟨n, hn, ?_⟩
  filter_upwards [hclose, hst _ (half_pos hδ)] with J hc hs
  exact control_of_stable hδ.le hL.le hn htaylor hc hs

#print axioms control_of_stable
#print axioms eventually_control_of_stable

end Kirchhoff.Gevrey.OrbitTaylor
