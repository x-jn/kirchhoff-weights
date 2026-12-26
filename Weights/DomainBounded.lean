module

public import Weights.DomainPower

/-!
# Bounds for multipliers on individual spectral supports

Only the bound on the actual vector measure is used. In particular the
estimate applies to discontinuous monotone weights on a complete band.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory Filter
open scoped InnerProductSpace unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
variable {x z : E} {f : ℝ → ℝ} {M : ℝ}

theorem HasFrequencyValue.bound (hz : HasFrequencyValue hA hn f x z)
    (hb : ∀ᵐ w ∂frequencyMeasure hA hn x, ‖f w‖ ≤ M) : ‖z‖ ≤ M * ‖x‖ := by
  let h := shiftedInverse_unit hA hn
  let μ := h.scalarMeasure x
  obtain ⟨u, hu, rfl⟩ := hz
  let one : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const I (1 : ℝ))
  have he : ‖one‖ = ‖x‖ := by
    rw [← (h.cyclic x).norm_map one, show h.cyclic x one = x from h.cyclic_one x]
  have hle : ‖u‖ ≤ M * ‖one‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have ht := ae_of_ae_map resolventFrequency_measurable.aemeasurable hb
    filter_upwards [hu, ht, (ContinuousMap.const I (1 : ℝ)).coeFn_toLp
      (p := 2) (𝕜 := ℝ) μ] with t ht' h1 h2
    change ‖u t‖ ≤ M * ‖ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const I (1 : ℝ)) t‖
    rw [ht', h2, ContinuousMap.const_apply, norm_one, mul_one]
    exact h1
  rwa [LinearIsometry.norm_map, ← he]

theorem hasFrequencyValue_of_bound (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) (hf : Measurable f) (hb : ∀ᵐ w ∂frequencyMeasure hA hn x, ‖f w‖ ≤ M) :
    ∃ z, HasFrequencyValue hA hn f x z ∧ ‖z‖ ≤ M * ‖x‖ := by
  have hm : MemLp f 2 (frequencyMeasure hA hn x) := by
    refine (memLp_const (1 : ℝ)).of_le_mul (c := M) hf.aestronglyMeasurable ?_
    simpa only [norm_one, mul_one] using hb
  obtain ⟨z, hz⟩ := (hasFrequencyValue_iff_memLp hA hn x hf).mpr hm
  exact ⟨z, hz, hz.bound hb⟩

theorem HasFrequencyValue.add_const (hz : HasFrequencyValue hA hn f x z) (c : ℝ) :
    HasFrequencyValue hA hn (fun w => f w + c) x (z + c • x) := by
  let h := shiftedInverse_unit hA hn
  let μ := h.scalarMeasure x
  obtain ⟨u, hu, rfl⟩ := hz
  let v : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const I c)
  have hv : v =ᵐ[μ] fun _ => c := (ContinuousMap.const I c).coeFn_toLp μ
  have he : h.cyclic x v = c • x := by
    dsimp only [v, μ]
    rw [h.cyclic_continuous, h.calculus_const]
  refine ⟨u + v, ?_, ?_⟩
  · filter_upwards [hu, hv, Lp.coeFn_add u v] with t h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
    rfl
  · rw [map_add]
    exact congrArg (_ + ·) he

/-- A bounded spectral window gives a vector in the actual graph,
with the corresponding residual estimate. -/
theorem graph_residual_of_window (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) {c : ℝ} (hb : ∀ᵐ w ∂frequencyMeasure hA hn x, |w ^ 2 - c| ≤ M) :
    ∃ z, (x, z) ∈ A.graph ∧ ‖z - c • x‖ ≤ M * ‖x‖ := by
  obtain ⟨u, hu, hu'⟩ := hasFrequencyValue_of_bound hA hn x
    (f := fun w => w ^ 2 - c) (M := M)
    ((measurable_id.pow_const (2 : ℕ)).sub measurable_const) (by simpa [Real.norm_eq_abs] using hb)
  have hh := hu.add_const c
  have he : (fun w : ℝ => w ^ 2 - c + c) = fun w => w ^ (2 * (1 : ℝ)) := by
    funext w
    rw [sub_add_cancel, mul_one, Real.rpow_two]
  rw [he] at hh
  refine ⟨u + c • x, (hasSpectralPower_one hA hn _ _).mp hh, ?_⟩
  rwa [add_sub_cancel_right]

end Kirchhoff.Weights
