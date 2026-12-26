module

public import Damping.LocalStability
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Pointwise time estimates for the prescribed-coefficient flow

The zeroth-order displacement bound comes from integrating the velocity.
The strain bound costs one power of frequency, as required by the graph domain.
-/

noncomputable section
open Set
open scoped NNReal

namespace Damping.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b ω g μ K t s : ℝ} {k : ℝ≥0} {c : ℝ → ℝ}
  {u₀ v₀ : E} {u v : ℝ → E}

theorem IsModal.displacement_difference (h : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (hc : Controlled a b μ K k c) (hg : 0 ≤ g) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖u s - u t‖ ≤ Real.sqrt (K ^ 3 * (‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2)) * |s - t| := by
  have hb (q : ℝ) (hq : q ∈ Icc a b) :
      ‖v q‖ ≤ Real.sqrt (K ^ 3 * (‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2)) :=
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans (h.mass_bound hc hg hq))
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h.du hb (convex_Icc a b) ht hs

theorem IsModal.displacement_bound (h : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (hc : Controlled a b μ K k c) (hg : 0 ≤ g) (hω : 0 ≤ ω) (ht : t ∈ Icc a b) :
    ‖u t‖ ^ 2 ≤ 2 * ‖u₀‖ ^ 2 + 2 * K ^ 3 * density ω u₀ v₀ := by
  have hk := zero_le_one.trans hc.one
  let P := ‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2
  let R := Real.sqrt (K ^ 3 * P)
  have hP : 0 ≤ P := by unfold P; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = K ^ 3 * P := Real.sq_sqrt (by positivity)
  have hlen : |t - a| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (sub_le_sub ht.2 le_rfl).trans hc.short
  have hu : ‖u t‖ ≤ R + ‖u₀‖ := by
    rw [← h.initialU]
    have hta : ‖u t - u a‖ ≤ R :=
      (h.displacement_difference hc hg ht ⟨le_rfl, ht.1.trans ht.2⟩).trans
        (mul_le_of_le_one_right hR hlen)
    linarith only [norm_le_insert' (u t) (u a), hta]
  have hw : P ≤ density ω u₀ v₀ :=
    le_mul_of_one_le_left hP (le_add_of_nonneg_right hω)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, sq_nonneg (R - ‖u₀‖), hR2,
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ K ^ 3)]

theorem IsModal.weighted_bound (h : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (hc : Controlled a b μ K k c) (hg : 0 ≤ g) (hω : 0 ≤ ω) (ht : t ∈ Icc a b) :
    density ω (u t) (v t) ≤ K ^ 3 * density ω u₀ v₀ := by
  unfold density
  rw [mul_left_comm (K ^ 3)]
  exact mul_le_mul_of_nonneg_left (h.mass_bound hc hg ht) (by positivity)

theorem IsModal.strain_time (h : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (hc : Controlled a b μ K k c) (hg : 0 ≤ g) (hω : 0 ≤ ω)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |‖ω • u s‖ ^ 2 - ‖ω • u t‖ ^ 2| ≤ 2 * K ^ 3 * |s - t| * density ω u₀ v₀ := by
  have hk := zero_le_one.trans hc.one
  let P := ‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2
  let R := Real.sqrt (K ^ 3 * P)
  have hP : 0 ≤ P := by unfold P; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = K ^ 3 * P := Real.sq_sqrt (by positivity)
  have hX (q : ℝ) (hq : q ∈ Icc a b) : ‖ω • u q‖ ≤ R :=
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.mass_bound hc hg hq))
  have hD : |‖ω • u s‖ - ‖ω • u t‖| ≤ ω * (R * |s - t|) := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hω]
    exact mul_le_mul_of_nonneg_left (h.displacement_difference hc hg hs ht) hω
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ (R + R) * (ω * (R * |s - t|)) :=
      mul_le_mul (add_le_add (hX s hs) (hX t ht)) hD (abs_nonneg _) (by positivity)
    _ = 2 * K ^ 3 * |s - t| * (ω * P) := by
      calc
        _ = 2 * |s - t| * ω * R ^ 2 := by ring
        _ = _ := by rw [hR2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hP) (by positivity)

theorem density_sub_le (hω : 0 ≤ ω) (u v w z : E) :
    density ω (u - w) (v - z) ≤ 2 * density ω u v + 2 * density ω w z := by
  have hsq (x y : E) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]
  unfold density
  rw [smul_sub]
  have hp : 0 ≤ 1 + ω := by positivity
  linarith only [mul_le_mul_of_nonneg_left (hsq (ω • u) (ω • w)) hp,
    mul_le_mul_of_nonneg_left (hsq v z) hp]

end Damping.Local
