module

public import Damping.UniquenessNormalize
public import Damping.UniquenessScale

@[expose] public section

/-!
# The escape criterion in the physical equation

A common lower bound on the two squared amplitudes transfers the mass
estimate. The graph-class endpoint cannot be reached by a different
representative of the same physical Cauchy data.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Local

open Damping.SpectralTail

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {β T : ℝ}
  {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

omit [MeasurableSpace Y] in
private theorem mass_scale (ω : Y → ℝ) (k d : ℝ) (x z : Y → E) (y : Y) :
    min (k ^ 2) (d ^ 2) * mass (fun w => ω w • x w) z y ≤
      mass (fun w => ω w • (k • x w)) (fun w => d • z w) y := by
  dsimp only [mass]
  rw [smul_comm (ω y) k, norm_smul k, norm_smul d,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

theorem IsSolution.normalized_escape (hβ : 0 < β)
    (h : IsSolution ν ω (fun y => Real.sqrt β * g y) (fun x => β + x)
      (Ico 0 T) 0 u₀ v₀ u v)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (he : Escapes ν ω T (fun t y => ω y • u t y) v) :
    Escapes ν ω (Real.sqrt β * T)
      (fun t y => ω y • ((Real.sqrt β)⁻¹ • u (t / Real.sqrt β) y))
      (fun t y => β⁻¹ • v (t / Real.sqrt β) y) := by
  let b := Real.sqrt β
  let m := min (b⁻¹ ^ 2) (β⁻¹ ^ 2)
  have hb : 0 < b := Real.sqrt_pos.mpr hβ
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨d, hd, hhigh⟩ := he
  have h' := h.normalization hβ hmω hω
  refine ⟨m * d, mul_pos hm hd, fun R hR => ?_⟩
  filter_upwards [Ico_mem_nhdsLT h'.start.2, (scaled_time_left hb T).eventually (hhigh R hR)]
    with t ht hh
  have hi := h.integrable_mass hmω hω _ (scaled_time_mem hb ht)
  have hj := h'.integrable_mass hmω hω t ht
  refine (mul_le_mul_of_nonneg_left hh hm.le).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (hi.const_mul m).integrableOn hj.integrableOn
    (mass_scale ω b⁻¹ β⁻¹ (u (t / b)) (v (t / b)))

theorem IsSolution.normalized_no_extension (hβ : 0 < β)
    (h : IsSolution ν ω (fun y => Real.sqrt β * g y) (fun x => β + x)
      (Ico 0 T) 0 u₀ v₀ u v)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (he : Escapes ν ω T (fun t y => ω y • u t y) v)
    {J : Set ℝ} (hJ : J.OrdConnected) (hT : Real.sqrt β * T ∈ J)
    {p q : Y → E} (hp : (fun y => (Real.sqrt β)⁻¹ • u₀ y) =ᵐ[ν] p)
    (hq : (fun y => β⁻¹ • v₀ y) =ᵐ[ν] q) :
    ¬ ∃ w z, IsSolution ν ω g (fun x => 1 + x) J 0 p q w z := by
  rintro ⟨w,z,hw⟩
  have h' := h.normalization hβ hmω hω
  have hl : LipschitzWith 1 (fun s : ℝ => 1 + s) :=
    LipschitzWith.of_dist_le_mul (by intro x y; simp)
  exact h'.no_extension_of_escape hmω hω hg hl.locallyLipschitz.locallyLipschitzOn zero_lt_one
    (fun _ hs => le_add_of_nonneg_right hs) (h.normalized_escape hβ hmω hω he)
    hp hq hJ hT hw

end Damping.Local
