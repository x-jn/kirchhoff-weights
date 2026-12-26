module

public import Weights.FactorsRound

@[expose] public section

/-!
# Uniform width and displaced active parameters

The width in (K1) is fixed before choosing factors. Arbitrary real
frequencies with bounded displacement eventually stay in the same
compact chart on every edge, including the spectral application.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Filter Set Metric

variable {a L U f g lo hi R D : ℝ} {p K : ℕ} [NeZero p]
    {σ : Type*} {F : Family σ} {z : Param p}

theorem eventually_width (ha : 1 < a) (hL : 0 < L) (U : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ R : ℝ, 0 < R → ∀ w : Label → ℝ,
      (∀ i, L/2 * (R * a ^ i.1) ≤ w i ∧ w i ≤ 2*U * (R * a ^ i.1)) →
      ∀ i j : Label, i.1+K < j.1 → 2 * w i < w j := by
  obtain ⟨k,_,hsep⟩ := exists_width ha (show 0 < L/2 by positivity) (2*U)
  filter_upwards [eventually_ge_atTop k] with K hK R hR w hw i j hij
  have hs := mul_lt_mul_of_pos_left (hsep i.1 j.1 (by omega)) hR
  linarith [(hw i).2, (hw j).1]

/-- Perturbations are represented in the same units as the ideal active
frequency factors, with no periodicity requirement on the perturbation. -/
def displacedFactor (R a f g : ℝ) (w : Label → ℝ) (i : Label) : ℝ :=
  w i / (R * a ^ i.1 * base f g i.2)

theorem displaced_data (ha : 0 < a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (w : Label → ℝ) (m : ℕ) :
    Profile.data (fun j i => w i / (R * a^j)) m =
      edgeData a f g (Profile.finiteView (m+2) (displacedFactor R a f g w)) m := by
  rw [← Profile.data_eq]
  apply congrArg (fun ν => Profile.data ν m)
  funext j i
  have hb := hf.trans_le (base_bounds hfg i.2).1
  unfold displacedFactor
  field_simp

theorem displaced_factor_dist (ha : 1 ≤ a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (b : Values p) (w : Label → ℝ) (i : Label) (hw : |w i - R * Ω a f g b i| ≤ D) :
    dist (displacedFactor R a f g w i) (b (slot p i)) ≤ D / (R * f) := by
  let c := R * a ^ i.1 * base f g i.2
  have hmin : R * f ≤ c := mul_le_mul
    (le_mul_of_one_le_right hR.le (one_le_pow₀ ha)) (base_bounds hfg i.2).1 hf.le
    (mul_nonneg hR.le (pow_nonneg (zero_le_one.trans ha) _))
  have hc := (mul_pos hR hf).trans_le hmin
  have hb : b (slot p i) = R * Ω a f g b i / c := by
    apply (eq_div_iff hc.ne').mpr
    unfold Ω c
    ring
  rw [Real.dist_eq, displacedFactor]
  change |w i / c - _| ≤ _
  rw [hb, ← sub_div, abs_div, abs_of_pos hc]
  exact div_le_div₀ (le_trans (abs_nonneg _) hw) hw (mul_pos hR hf) hmin

theorem Chosen.displaced_domain (H : Chosen F a f g lo hi K z)
    (hD : 0 ≤ D) {S : Set EdgeData} (hS : ∀ (q : ℕ) [NeZero q],
      ∀ b : Values q, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S) :
    ∀ᶠ R : ℝ in atTop, ∀ w : Label → ℝ, (∀ i, |w i - R * Ω a f g (factors z) i| ≤ D) →
      ∀ m, Profile.data (fun j i => w i / (R * a^j)) m ∈ S := by
  obtain ⟨d,hd,hsub⟩ := Profile.factors_margin H.box_mem
  have hf := H.lower
  filter_upwards [eventually_gt_atTop (D / (d*f))] with R hR w hw m
  have hr := lt_of_le_of_lt (div_nonneg hD (mul_pos hd hf).le) hR
  have ht : D / (R * f) < d := by
    apply (div_lt_iff₀ (mul_pos hr hf)).mpr
    linarith [(div_lt_iff₀ (mul_pos hd hf)).mp hR]
  have hm (i : Label) : displacedFactor R a f g w i ∈ Ioo lo hi :=
    hsub _ (Metric.mem_ball.mpr ((displaced_factor_dist H.grows.le hf H.ordered hr
      (factors z) w i (hw i)).trans_lt ht))
  rw [displaced_data (zero_lt_one.trans H.grows) hf H.ordered hr]
  exact hS _ _ (fun i => hm (i.1.val,i.2)) m

end Kirchhoff.Weights.Coupled
