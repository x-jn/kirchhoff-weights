module

public import Damping.GrowthDamping
public import Damping.GrowthNodes
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The damping factor over a finite set of steps

In the past the sign of the exponent is positive. The estimates below
use that sign. They are uniform in the selected interval and are also
valid for any subset of its steps.
-/

noncomputable section

namespace Damping.Waits

open Finset Filter
open scoped Topology

variable {R a C d β ω : ℝ} {γ U H S : ℕ → ℝ} {J : ℕ → ℕ} {D : ℕ → ℝ}
    {l K : ℕ} {F : Finset ℕ}

/-- Node counting with a fixed scalar coefficient. -/
theorem node_exposure_le {w b : ℕ → ℝ} {A : ℝ}
    (hcount : ∀ j, ((F.filter (fun s => J s = j)).card : ℝ) ≤ C * H (j + 1))
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hD : ∀ s ∈ F, D s ≤ d)
    (hw : ∀ j, 0 ≤ w j) (hs : Summable (fun j => H (j + 1) * w j))
    (hb : ∀ s ∈ F, 0 ≤ b s ∧ b s ≤ A * w (J s)) :
    (∑ s ∈ F, b s * D s) ≤ C * d * (∑' j, H (j + 1) * w j) * A := by
  calc
    _ ≤ d * A * ∑ s ∈ F, w (J s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs' => ?_
      have hu := mul_le_mul_of_nonneg_left (hD s hs') (hb s hs').1
      apply hu.trans
      rw [mul_comm (b s), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb s hs').2 hd
    _ ≤ d * A * (C * ∑' j, H (j + 1) * w j) :=
      mul_le_mul_of_nonneg_left (node_sum_le_finset hcount hw hs) (mul_nonneg hd hA)
    _ = _ := by ring

/-- The first estimate of `eq:damp`. Here `g` is γ(ω), independent of
the generation in which a step is taken. -/
theorem damping_sum_le {g : ℝ}
    (hR : 0 < R) (ha : 1 < a) (hβ : β ≤ 1) (hg0 : 0 ≤ g) (hg : 1 + g ≤ U l)
    (hcount : ∀ j, ((F.filter (fun s => J s = j)).card : ℝ) ≤ C * H (j + 1))
    (hd : 0 ≤ d) (hD : ∀ s ∈ F, D s ≤ d)
    (hs : Summable (fun j => H (j + 1) / freq R a j)) :
    (∑ s ∈ F, Real.sqrt β * g / freq R a (J s) * D s) ≤
      C * d * (∑' j, H (j + 1) / freq R a j) * U l := by
  have hf := freq_pos hR (zero_lt_one.trans ha)
  have hu : 0 ≤ U l := (add_nonneg zero_le_one hg0).trans hg
  have hscaled := scaled_damping_le (γ := fun _ => g) (ω := 0) (U := U) (l := l) hβ hg0 hg
  simp only [div_eq_mul_inv] at hs ⊢
  refine node_exposure_le (w := fun j => (freq R a j)⁻¹) hcount hu hd hD
    (fun j => (inv_pos.mpr (hf j)).le) hs ?_
  intro s _
  have hi := (inv_pos.mpr (hf (J s))).le
  exact ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hg0) hi,
    mul_le_mul_of_nonneg_right hscaled hi⟩

/-- On a band, every generation is within the forward comparison range
for Υ. This gives a bound independent even of `S l`. -/
theorem band_damping_sum_le {g : ℝ}
    (hR : 0 < R) (ha : 1 < a) (hβ : β ≤ 1) (hg0 : 0 ≤ g) (hg : 1 + g ≤ U l)
    (hU1 : ∀ i, 1 ≤ U i) (hU : ∀ i, U i ≤ U (i + 1) ∧ U (i + 1) ≤ a * U i)
    (hband : ∀ s ∈ F, l ≤ J s + K + 1)
    (hcount : ∀ j, ((F.filter (fun s => J s = j)).card : ℝ) ≤ C * H (j + 1))
    (hd : 0 ≤ d) (hD : ∀ s ∈ F, D s ≤ d)
    (hs : Summable (fun j => H (j + 1) * err U R a j)) :
    (∑ s ∈ F, Real.sqrt β * g / freq R a (J s) * D s) ≤
      C * d * (∑' j, H (j + 1) * err U R a j) * a ^ (K + 1) := by
  have ha0 := zero_lt_one.trans ha
  refine node_exposure_le hcount (pow_nonneg ha0.le _) hd hD
    (fun i => (err_pos hR ha hU1 i).le) hs ?_
  intro s hs'
  have hf := (freq_pos hR ha0 (J s)).le
  have hm : Monotone U := monotone_nat_of_le_succ fun i => (hU i).1
  have h := hband s hs'
  rw [Nat.add_assoc] at h
  have hscaled := scaled_damping_le (γ := fun _ => g) (ω := 0) (U := U) (l := l) hβ hg0 hg
  refine ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hg0) hf, ?_⟩
  rw [err, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hscaled.trans (hm h)).trans
    (geom_step_iterate ha0.le (fun i => (hU i).2) (J s) (K + 1))) hf

/-- The fixed choice of 1/64 in the exponential reserve is one instance
of a uniform little-o estimate valid for every positive δ. -/
theorem damping_sum_small {𝒰 ℋ 𝒮 : ℝ → ℕ → ℝ}
    (ha : 1 < a) (hβ : β ≤ 1) (hd : 0 ≤ d)
    (hu : ∀ᶠ R : ℝ in atTop, ∀ j, 1 ≤ 𝒰 R j ∧ 𝒰 R j ≤ 𝒮 R j)
    (hs : ∀ᶠ R : ℝ in atTop, Summable (fun j => ℋ R (j + 1) / freq R a j))
    (ht : Tendsto (fun R => ∑' j, ℋ R (j + 1) / freq R a j) atTop (𝓝 0))
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (F : Finset ℕ) (J : ℕ → ℕ) (D : ℕ → ℝ) (l : ℕ) (g : ℝ),
      0 ≤ g → 1 + g ≤ 𝒰 R l →
      (∀ j, ((F.filter (fun s => J s = j)).card : ℝ) ≤ C * ℋ R (j + 1)) →
      (∀ s ∈ F, D s ≤ d) →
      (∑ s ∈ F, Real.sqrt β * g / freq R a (J s) * D s) ≤ δ * 𝒮 R l := by
  have hlim : Tendsto (fun R => C * d * ∑' j, ℋ R (j + 1) / freq R a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (C * d)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hu, hs, hlim.eventually (ge_mem_nhds hδ)]
    with R hR hu' hs' hlim'
  intro F J D l g hg0 hg hcount hD
  have hb := damping_sum_le hR ha hβ hg0 hg hcount hd hD hs'
  exact hb.trans ((mul_le_mul_of_nonneg_right hlim' (zero_le_one.trans (hu' l).1)).trans
    (mul_le_mul_of_nonneg_left (hu' l).2 hδ.le))

end Damping.Waits
