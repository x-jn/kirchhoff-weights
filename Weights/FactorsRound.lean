module

public import Weights.FactorsBand
public import Kirchhoff.Cascade.RoundedProfile

@[expose] public section

/-!
# Rounding the selected frequencies

We give the integer statement for all sufficiently large integer scales
and a separate bounded-displacement statement for spectral applications.
Neither statement attributes a finite type to the displacement errors.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Filter Function

variable {p K : ℕ} [NeZero p] {a f g lo hi D : ℝ}
  {σ : Type*} {F : Family σ} {z : Param p}

/-- The error allowance can be larger than one half, as it is when
the frequency is chosen from a relatively dense spectrum. -/
theorem Chosen.displaced (H : Chosen F a f g lo hi K z) (hD : 0 ≤ D) :
    ∀ᶠ R : ℝ in atTop, ∀ w : Label → ℝ, (∀ i, |w i - R * Ω a f g (factors z) i| ≤ D) →
      Injective w ∧ (∀ i, 0 < w i) ∧
      (∀ i : Label, f * lo / 2 * (R * a ^ i.1) ≤ w i ∧
        w i ≤ 2 * (g * hi) * (R * a ^ i.1)) ∧
      (∀ (j : ℕ) i, |w i / (R * a ^ j) - Ω a f g (factors z) i / a ^ j| ≤ D / (R * a ^ j)) := by
  have ha := zero_lt_one.trans H.grows
  have hL := mul_pos H.lower H.low
  obtain ⟨η,hη,hgap⟩ := H.separation
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (2*D / (f*lo)),
    eventually_gt_atTop (2*D / (η*(f*lo)))] with R hR h₁ h₂
  intro w hw
  have hmin (i : Label) : f*lo ≤ Ω a f g (factors z) i :=
    (le_mul_of_one_le_right hL.le (one_le_pow₀ H.grows.le)).trans (H.bounds i).1
  have hb (i : Label) : 2*D < R * Ω a f g (factors z) i :=
    ((div_lt_iff₀ hL).mp h₁).trans_le (mul_le_mul_of_nonneg_left (hmin i) hR.le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j he
    by_contra hn
    have h := ((div_lt_iff₀ (mul_pos hη hL)).mp h₂).trans_le
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        ((hmin i).trans (le_max_left _ _)) hη.le).trans (hgap i j hn)) hR.le)
    rw [← abs_of_pos hR, ← abs_mul, mul_sub] at h
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hw i)
    obtain ⟨h₅,h₆⟩ := abs_le.mp (hw j)
    exact h.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
  · intro i
    linarith [(abs_le.mp (hw i)).1, hb i]
  · intro i
    obtain ⟨hl,hu⟩ := H.bounds i
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hw i)
    constructor
    · linarith [hb i, mul_le_mul_of_nonneg_left hl hR.le]
    · linarith [hb i, mul_le_mul_of_nonneg_left hu hR.le]
  · intro j i
    have he : w i / (R * a ^ j) - Ω a f g (factors z) i / a ^ j =
        (w i - R * Ω a f g (factors z) i) / (R * a ^ j) := by field_simp
    rw [he, abs_div, abs_of_pos (mul_pos hR (pow_pos ha _))]
    exact div_le_div_of_nonneg_right (hw i) (by positivity)

theorem Chosen.admissible (H : Chosen F a f g lo hi K z) :
    ∀ᶠ R : ℕ in atTop, Frequencies.Admissible R (Ω a f g (factors z)) := by
  obtain ⟨η,hη,hgap⟩ := H.separation
  have hL := mul_pos H.lower H.low
  have hg : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ), hg.eventually (eventually_ge_atTop (1/(f*lo))),
    hg.eventually (eventually_gt_atTop (1/(η*(f*lo))))] with R hR hl hs
  exact Frequencies.admissible_of_relative H.grows.le hL hη (fun i => (H.bounds i).1)
    hgap hR ((div_le_iff₀ hL).mp hl) ((div_lt_iff₀ (mul_pos hη hL)).mp hs)

open Frequencies (ω ρ)

theorem Chosen.rounding (H : Chosen F a f g lo hi K z) :
    ∀ᶠ R : ℕ in atTop,
      let A := Ω a f g (factors z)
      Injective (ω R A) ∧ (∀ i, 0 < ω R A i) ∧
      (∀ i, (ω R A i : ℝ) = (round ((R:ℝ) * A i) : ℝ)) ∧
      (∀ i, |(ω R A i : ℝ) - R * A i| ≤ 1/2) ∧
      (∀ j i, |ρ R A a j i - A i / a ^ j| ≤ 1 / (2 * R * a ^ j)) ∧
      ∀ (j : ℕ) (i : Label), f * lo / 2 * (a ^ i.1 / a ^ j) ≤ ρ R A a j i ∧
        ρ R A a j i ≤ 3 * (g * hi) / 2 * (a ^ i.1 / a ^ j) := by
  have ha := zero_lt_one.trans H.grows
  filter_upwards [H.admissible] with R hR
  exact ⟨hR.injective, hR.positive, hR.cast_ω, hR.rounding, hR.scaled_rounding ha,
    fun j i => hR.scaled_shape ha j i (H.bounds i).1 (H.bounds i).2⟩

/-- Rounded active data eventually lie in every common domain of the
ideal box. The finite view of the factors may vary from edge to edge. -/
theorem Chosen.rounded_domain (H : Chosen F a f g lo hi K z)
    {S : Set EdgeData} (hS : ∀ (q : ℕ) [NeZero q], ∀ b : Values q, b ∈ box lo hi →
      ∀ m, edgeData a f g b m ∈ S) :
    ∀ᶠ R : ℕ in atTop, ∀ m, Profile.data (ρ R (Ω a f g (factors z)) a) m ∈ S := by
  obtain ⟨d,hd,hsub⟩ := Profile.factors_margin H.box_mem
  have hg : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [H.admissible, hg.eventually (eventually_ge_atTop (1 / (f*d)))] with R hR hr
  have ht := (div_le_iff₀ (mul_pos H.lower hd)).mp hr
  have h (i : Label) : Profile.roundedFactor R a f g (factors z) i ∈ Set.Ioo lo hi := by
    refine hsub (slot p i) (Metric.mem_ball.mpr ?_)
    exact (Profile.roundedFactor_dist H.grows.le H.lower H.ordered hR hd ht i).trans_lt
      (by linarith)
  intro m
  rw [Profile.rounded_eq (zero_lt_one.trans H.grows) H.lower H.ordered hR]
  exact hS _ _ (fun i => h (i.1.val, i.2)) m

end Kirchhoff.Weights.Coupled
