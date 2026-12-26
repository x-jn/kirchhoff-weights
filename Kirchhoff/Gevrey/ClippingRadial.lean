module

public import Kirchhoff.Gevrey.ClippingClamp

@[expose] public section

/-!
# A single radial factor for each passive side

The maximum norm is taken over nodes with one specified physical mode
and one specified anchor. The anchor's stamp is excluded, also when two
nodes represent the switch. All other nodes on this side share a single
factor. No later edge, other side of the band or different label enters
that factor.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Trial

variable {N K : ℕ} {w : ℕ → ℕ} {s t a : Node N w} {i : Mode N}
    {R : ℕ → ℝ} {z : Table N w Pair}

/-- The finite list being scaled, extended by zero off that one side. -/
def side (z : Table N w Pair) (a : Node N w) (i : Mode N) (s : Node N w) : Pair :=
  if anchor s i = a ∧ stamp s ≠ stamp a then z s i else 0

def scale (R : ℕ → ℝ) (z : Table N w Pair) (a : Node N w) (i : Mode N) : ℝ :=
  factor (R i.val.1) ‖side z a i‖

/-- Retain every active value and both copies of each anchor. -/
def radial (R : ℕ → ℝ) (z : Table N w Pair) : Table N w Pair :=
  fun s i => if stamp s = stamp (anchor s i) then z s i
    else scale R z (anchor s i) i • z s i

theorem side_zero_of_active (hi : i.val ∈ activeAt (edge s)) :
    side z a i s = 0 := by
  rw [side, anchor_active hi, ite_eq_right]
  rintro ⟨rfl, h⟩
  exact h rfl

theorem scale_pos (hR : 0 < R i.val.1) (z : Table N w Pair) (a : Node N w) :
    0 < scale R z a i := factor_pos hR _

theorem scale_le (hR : 0 < R i.val.1) (z : Table N w Pair) (a : Node N w) :
    scale R z a i ≤ 1 := factor_le hR _

theorem side_norm_le (hR : 0 ≤ R i.val.1)
    (h : ∀ s, anchor s i = a → stamp s ≠ stamp a → ‖z s i‖ ≤ R i.val.1) :
    ‖side z a i‖ ≤ R i.val.1 := by
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun s => ?_
  rw [side]
  split
  · rename_i hs
    exact h s hs.1 hs.2
  · rwa [norm_zero]

theorem scale_one (hR : 0 < R i.val.1)
    (h : ∀ s, anchor s i = a → stamp s ≠ stamp a → ‖z s i‖ ≤ R i.val.1) :
    scale R z a i = 1 :=
  factor_one hR (side_norm_le hR.le h)

theorem radial_away (ht : stamp s ≠ stamp (anchor s i)) :
    radial R z s i = scale R z (anchor s i) i • z s i := ite_eq_right ht

theorem radial_anchor (ht : stamp s = stamp (anchor s i)) :
    radial R z s i = z s i := ite_eq_left ht

theorem radial_active (hi : i.val ∈ activeAt (edge s)) :
    radial R z s i = z s i :=
  radial_anchor (by rw [anchor_active hi])

theorem radial_le (hR : 0 < R i.val.1) (ht : stamp s ≠ stamp (anchor s i)) :
    ‖radial R z s i‖ ≤ R i.val.1 := by
  have hn := norm_le_pi_norm (side z (anchor s i) i) s
  rw [side, ite_eq_left (And.intro rfl ht)] at hn
  rw [radial_away ht, norm_smul, Real.norm_of_nonneg (scale_pos hR _ _).le]
  exact (mul_le_mul_of_nonneg_left hn (scale_pos hR z (anchor s i)).le).trans (factor_mul_le hR _)

theorem radial_contract (hR : 0 < R i.val.1) (z : Table N w Pair) (s : Node N w) :
    ‖radial R z s i‖ ≤ ‖z s i‖ := by
  by_cases h : stamp s = stamp (anchor s i)
  · rw [radial_anchor h]
  rw [radial_away h, norm_smul, Real.norm_of_nonneg (scale_pos hR _ _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (scale_le hR _ _)

/-- To erase the radial cutoff one only needs estimates off the anchor.
The intervening active region plays no role in the maximum. -/
theorem radial_eq (hR : ∀ j, 0 < R j)
    (h : ∀ s i, stamp s ≠ stamp (anchor s i) → ‖z s i‖ ≤ R i.val.1) :
    radial R z = z := by
  funext s i
  by_cases ht : stamp s = stamp (anchor s i)
  · rw [radial_anchor ht]
  have hs : scale R z (anchor s i) i = 1 := by
    apply scale_one (hR i.val.1)
    intro u ha hu
    exact h u i (by rw [ha]; exact hu)
  rw [radial_away ht, hs, one_smul]

theorem radial_eq_of_passive (hR : ∀ j, 0 < R j)
    (h : ∀ s, ∀ i : Mode N, i.val ∉ activeAt (edge s) → ‖z s i‖ ≤ R i.val.1) :
    radial R z = z := by
  refine radial_eq hR fun s i hs => h s i ?_
  exact fun hi => hs (by rw [anchor_active hi])

theorem radial_join (h : Join s t) (hz : z s = z t) : radial R z s = radial R z t := by
  funext i
  rcases h.anchor_eq_or_shared i with ha | hs
  · simp only [radial, ha, h.stamp_eq, hz]
  have ht := hs
  rw [h.chart_eq] at ht
  rw [radial_active (support_subset s hs), radial_active (support_subset t ht), hz]

theorem radial_transfer (h : Step s t) (hi : i.val ∉ activeAt (edge s))
    (hs : stamp s ≠ stamp (anchor s i)) (ht : stamp t ≠ stamp (anchor s i))
    {A : Transfer} (hz : A (z s i) = z t i) :
    A (radial R z s i) = radial R z t i := by
  have ha := h.anchor_eq hi
  rw [radial_away hs, radial_away (show stamp t ≠ stamp (anchor t i) by rwa [← ha]),
    ← ha, map_smul, hz]

theorem continuous_side (a : Node N w) (i : Mode N) :
    Continuous fun z : Table N w Pair => side z a i := by
  refine continuous_pi fun s => ?_
  by_cases h : anchor s i = a ∧ stamp s ≠ stamp a
  · simp only [side, ite_eq_left h]
    exact (continuous_apply i).comp (continuous_apply s)
  · simp only [side, ite_eq_right h]
    exact continuous_const

theorem continuous_scale (hR : ∀ j, 0 < R j) (a : Node N w) (i : Mode N) :
    Continuous fun z : Table N w Pair => scale R z a i :=
  continuous_factor (hR _) (continuous_side a i).norm

theorem continuous_radial (hR : ∀ j, 0 < R j) :
    Continuous (radial (N := N) (w := w) R) := by
  refine continuous_pi fun s => continuous_pi fun i => ?_
  have hz : Continuous (fun z : Table N w Pair => z s i) :=
    (continuous_apply i).comp (continuous_apply s)
  by_cases h : stamp s = stamp (anchor s i)
  · simp only [radial, ite_eq_left h]
    exact hz
  · simp only [radial, ite_eq_right h]
    exact (continuous_scale hR _ _).smul hz

variable {b : ℝ} {T : ℕ → Mode N → Transfer} {g : Node N w → Mode N → ℕ → ℝ}
    {e : Node N w → Mode N → Plane} {c : Table N w Pair} {D : Data N w Pair}

/-- The only passive estimate required before Brouwer. No product bound
is needed. -/
def Slow (D : Data N w Pair) (T : ℕ → Mode N → Transfer) : Prop :=
  ∀ s t, Step s t → ∀ i : Mode N, i.val.1 < gen s → ∀ v : Pair,
    ‖v‖ ≤ D.R i.val.1 → ‖T (stamp s) i v - v‖ ≤ D.slow s i

theorem radial_assign_slow (R : ℕ → ℝ) (h : Step s t) (hi : i.val.1 < gen s) :
    T (stamp s) i (radial R (assign b K T g e c) s i) =
      radial R (assign b K T g e c) t i := by
  have hs := slow_after_anchor hi
  exact radial_transfer h (slow_inactive hi) hs.ne' (by rw [h.stamp_eq]; omega)
    (assign_slow_step h hi)

theorem radial_assign_mem (hR : ∀ j, 0 < D.R j)
    (hc : ActiveBounds D c) (hp : Slow D T) :
    radial D.R (assign b K T g e c) ∈ D.box := by
  have hbound : ∀ s, ∀ i : Mode N, i.val ∉ activeAt (edge s) →
      ‖radial D.R (assign b K T g e c) s i‖ ≤ D.R i.val.1 := by
    intro s i hi
    by_cases h : stamp s = stamp (anchor s i)
    · obtain ⟨he,hx⟩ := anchor_external hi
      rw [radial_anchor h, assign, ite_eq_left h]
      exact hc.endpoint _ he i (anchor_mem s i) hx
    · exact radial_le (hR _) h
  refine ⟨?_, ?_, ?_, fun _ _ h => radial_join h (assign_join hc h)⟩
  · intro s i
    by_cases h : i.val ∈ activeAt (edge s)
    · rw [radial_active h, assign_active h]
      by_cases ho : i.val = omitted s
      · simp [hc.omitted_zero s i ho, Data.center, Data.radius, ho]
      · simpa [Data.center, Data.radius, ho, h] using hc.error s i h ho
    · have ho : i.val ≠ omitted s := fun hh => h (hh.symm ▸ omitted_active s)
      simpa [Data.center, Data.radius, ho, h] using hbound s i h
  · intro s hs i hi
    by_cases h : i.val ∈ activeAt (edge s)
    · rw [radial_active h, assign_active h]
      exact hc.endpoint s hs i h hi
    · exact hbound s i h
  · intro s t h i hi
    rw [← radial_assign_slow _ h hi]
    exact hp s t h i hi _ (hbound s i (slow_inactive hi))

end Kirchhoff.Cascade.Clipping
