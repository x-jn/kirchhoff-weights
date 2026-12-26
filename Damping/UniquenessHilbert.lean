module

public import Damping.UniquenessTail
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# High spectral mass in the norm of the original Hilbert space

This interface takes a linear isometry into the multiplication model.
An operator with pure continuous spectrum needs no special case.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace Damping.SpectralTail

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ} {x v : ℝ → Y → E} {T : ℝ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F : H →ₗᵢ[ℝ] Lp E 2 ν}

/-- Cauchy data are represented by classes modulo null sets. -/
theorem mass_norm (X V : Lp E 2 ν) {f g : Y → E}
    (hx : ∀ᵐ y ∂ν, X y = f y) (hv : ∀ᵐ y ∂ν, V y = g y) :
    Integrable (mass f g) ν ∧ (∫ y, mass f g y ∂ν) = ‖X‖ ^ 2 + ‖V‖ ^ 2 := by
  have hm : (fun y => ⟪X y, X y⟫ + ⟪V y, V y⟫) =ᵐ[ν] mass f g := by
    filter_upwards [hx, hv] with y hX hV
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX, hV]
    rfl
  have hi := L2.integrable_inner (𝕜 := ℝ) X X
  have hj := L2.integrable_inner (𝕜 := ℝ) V V
  exact ⟨(hi.add hj).congr hm, (integral_congr_ae hm.symm).trans
    ((integral_add hi hj).trans (congrArg₂ (· + ·)
      (real_inner_self_eq_norm_sq X) (real_inner_self_eq_norm_sq V)))⟩

theorem mass_isometry (i : H →ₗᵢ[ℝ] Lp E 2 ν) {X V : H} {f g : Y → E}
    (hx : ∀ᵐ y ∂ν, i X y = f y) (hv : ∀ᵐ y ∂ν, i V y = g y) :
    Integrable (mass f g) ν ∧ (∫ y, mass f g y ∂ν) = ‖X‖ ^ 2 + ‖V‖ ^ 2 := by
  simpa only [i.norm_map] using mass_norm (i X) (i V) hx hv

/-- Strong convergence in H of A^(1/2)u and u' implies a trace in the
spectral energy coordinates. Representatives may change with time. -/
theorem hasTrace_of_strong {U V : ℝ → H} {P Q : H}
    (hu : ∀ᶠ t in 𝓝[<] T, ∀ᵐ y ∂ν, F (U t) y = x t y)
    (hv : ∀ᶠ t in 𝓝[<] T, ∀ᵐ y ∂ν, F (V t) y = v t y)
    (hU : Tendsto U (𝓝[<] T) (𝓝 P)) (hV : Tendsto V (𝓝[<] T) (𝓝 Q)) :
    HasTrace ν T x v (F P) (F Q) := by
  have hdiff : ∀ᶠ t in 𝓝[<] T,
      Integrable (mass (x t - ⇑(F P)) (v t - ⇑(F Q))) ν ∧
      (∫ y, mass (x t - ⇑(F P)) (v t - ⇑(F Q)) y ∂ν) = ‖U t - P‖ ^ 2 + ‖V t - Q‖ ^ 2 := by
    filter_upwards [hu, hv] with t ht ht'
    refine mass_isometry F (X := U t - P) (V := V t - Q) ?_ ?_
    · rw [map_sub]
      filter_upwards [Lp.coeFn_sub (F (U t)) (F P), ht] with y hy hy'
      simpa only [Pi.sub_apply, hy'] using hy
    · rw [map_sub]
      filter_upwards [Lp.coeFn_sub (F (V t)) (F Q), ht'] with y hy hy'
      simpa only [Pi.sub_apply, hy'] using hy
  refine ⟨(mass_norm (F P) (F Q) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl)).1, hdiff.mono fun _ h => h.1, ?_⟩
  have h := ((hU.sub_const P).norm.pow 2).add ((hV.sub_const Q).norm.pow 2)
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact h.congr' (hdiff.mono fun _ hh => hh.2.symm)

/-- No strong energy limit in the original Hilbert space. -/
theorem Escapes.no_strong (he : Escapes ν ω T x v) (hω : Measurable ω)
    {U V : ℝ → H}
    (hu : ∀ᶠ t in 𝓝[<] T, ∀ᵐ y ∂ν, F (U t) y = x t y)
    (hv : ∀ᶠ t in 𝓝[<] T, ∀ᵐ y ∂ν, F (V t) y = v t y) (P Q : H) :
    ¬ (Tendsto U (𝓝[<] T) (𝓝 P) ∧ Tendsto V (𝓝[<] T) (𝓝 Q)) := by
  rintro ⟨hU,hV⟩
  have hm : ∀ᶠ t in 𝓝[<] T, Integrable (mass (x t) (v t)) ν := by
    filter_upwards [hu,hv] with t ht ht'
    exact (mass_norm _ _ ht ht').1
  exact he.no_trace hω hm _ _ (hasTrace_of_strong hu hv hU hV)

omit [MeasurableSpace Y] in
/-- No inverse frequency occurs in the multiplier identity. -/
lemma higher_mass (hω : ∀ y, 0 ≤ ω y) {b : ℝ} (f g : Y → E) :
    higher ω b f g = mass (fun y => ω y ^ (2 * b) • f y)
      (fun y => ω y ^ (2 * b) • g y) := by
  funext y
  have hp : ω y ^ (4 * b) = (ω y ^ (2 * b)) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast (hω y)]
    congr 1
    push_cast
    ring
  have h := Real.rpow_nonneg (hω y) (2 * b)
  simp only [higher, mass, hp, norm_smul, Real.norm_of_nonneg h, mul_pow, mul_add]

/-- Multiplying the spectral gradient by λ^(2b) is the displacement
multiplier for A^(1/2+b), including at λ=0. -/
lemma gradient_power {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (u : E) :
    r ^ (2 * b) • (r • u) = r ^ (1 + 2 * b) • u := by
  rw [smul_smul, Real.rpow_add_of_nonneg hr zero_le_one (by positivity), Real.rpow_one,
    mul_comm]

theorem Escapes.divergent_norms (he : Escapes ν ω T x v) (hω : Measurable ω)
    (hω₀ : ∀ y, 0 ≤ ω y) (hm : ∀ᶠ t in 𝓝[<] T, Integrable (mass (x t) (v t)) ν)
    {b : ℝ} (hb : 0 < b) {U V : ℝ → H}
    (hu : ∀ᶠ t in 𝓝[<] T, ∀ᵐ y ∂ν, F (U t) y = ω y ^ (2 * b) • x t y)
    (hv : ∀ᶠ t in 𝓝[<] T, ∀ᵐ y ∂ν, F (V t) y = ω y ^ (2 * b) • v t y) :
    Tendsto (fun t => ‖U t‖ ^ 2 + ‖V t‖ ^ 2) (𝓝[<] T) atTop := by
  have h : ∀ᶠ t in 𝓝[<] T, Integrable (higher ω b (x t) (v t)) ν ∧
      (∫ y, higher ω b (x t) (v t) y ∂ν) = ‖U t‖ ^ 2 + ‖V t‖ ^ 2 := by
    filter_upwards [hu, hv] with t ht ht'
    rw [higher_mass hω₀]
    exact mass_isometry F ht ht'
  exact (he.full_limit hω hω₀ hm hb (h.mono fun _ hi => hi.1)).congr' (h.mono fun _ hi => hi.2)

end Damping.SpectralTail
