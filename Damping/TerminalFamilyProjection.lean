module

public import Damping.TerminalFamilySpectrum
public import Damping.TerminalFamilyStrong

@[expose] public section

/-!
# The sparse Fourier data in every spectral representation

The spectral projection onto a positive integer frequency has norm
equal to the absolute value of the corresponding normalized sine
coefficient. This expresses both the location and the exponential
estimate without choosing a basis in the target representation.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Cascade Damping.String Damping.Clusters Damping.Spectral
open Set MeasureTheory Filter

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {F : Dirichlet.H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ}
    (hF : Represents (Friction.powerOperator 1) F ξ)

include hF

/-- The formula for the scalar measure is independent of the target
representation. It works without any measurability test on later
weights because every mass is concentrated on a singleton. -/
theorem sine_measure (x : Dirichlet.H) :
    scalarMeasure F ξ x = Measure.sum (fun n =>
      ENNReal.ofReal (sineBasis.repr x n ^ 2) • Measure.dirac (freq n)) := by
  rw [hF.scalarMeasure_eq sineModel_represents (Friction.powerOperator_selfAdjoint 1)
    laplacian_nonnegative x]
  ext B hB
  rw [scalarMeasure,Measure.map_apply sineModel_represents.1 hB,
    withDensity_apply _ (sineModel_represents.1 hB),
    ← lintegral_indicator (sineModel_represents.1 hB),lintegral_count,Measure.sum_apply _ hB]
  refine tsum_congr fun n => ?_
  by_cases e : freq n ∈ B <;> simp [sineModel_apply,Measure.dirac_apply,e]

theorem sine_moment (x z : Dirichlet.H) (f : ℝ → ℝ) :
    (∫⁻ r, ENNReal.ofReal (f r) ∂(scalarMeasure F ξ x + scalarMeasure F ξ z)) =
      ∑' n, ENNReal.ofReal (f (freq n) *
        (sineBasis.repr x n ^ 2 + sineBasis.repr z n ^ 2)) := by
  rw [lintegral_add_measure,sine_measure hF x,sine_measure hF z]
  simp only [lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
  rw [← tsum_add]
  refine tsum_congr fun n => ?_
  rw [← add_mul,← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)),mul_comm]

theorem all_weights_in_model {g φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ}
    {U V W D : OperatorPath} (hw : StrongWave g u T U V W D) (hT : 0 < T)
    (hd : AllWeights φ (sineCoefficient (u 0)) (sineCoefficient (velocity u 0)))
    {Θ q : ℝ} (hΘ : 0 < Θ) (hq : 0 < q) :
    (∫⁻ r, ENNReal.ofReal (Real.exp (Θ * φ r) * r ^ q)
      ∂(scalarMeasure F ξ (U 0 0) + scalarMeasure F ξ (V 0 0))) < ⊤ := by
  rw [sine_moment hF _ _ (fun r => Real.exp (Θ * φ r) * r ^ q)]
  obtain ⟨hx,hy⟩ := hw.fourier (left_mem_Ico.mpr hT)
  rw [hx,hy] at hd
  have hs := (summable_nat_add_iff 1).mpr (hd Θ hΘ q hq)
  simp only [freq_cast] at hs
  exact hs.tsum_ofReal_lt_top

theorem projected_mode {B : Set ℝ} (hB : MeasurableSet B) (x : Dirichlet.H) (n : ℕ) :
    sineBasis.repr (projection F ξ hF.1 B x) n =
      B.indicator (fun _ => (1:ℝ)) (freq n) • sineBasis.repr x n := by
  let f := B.indicator (fun _ => (1:ℝ))
  have hm : Measurable f := measurable_const.indicator hB
  have hh : Multiplies F (f ∘ ξ) x (projection F ξ hF.1 B x) := by
    filter_upwards [projection_ae F ξ hF.1 hB x] with y hy
    rw [hy]
    by_cases e : ξ y ∈ B <;> simp [f,e]
  have hs := (sineModel_represents.multiplies_iff hF (Friction.powerOperator_selfAdjoint 1)
    laplacian_nonnegative hm).mpr hh
  simpa only [sineModel_apply,Function.comp_apply,f] using Measure.ae_count_iff.mp hs n

theorem projected_norm (x : Dirichlet.H) (n : ℕ) :
    ‖projection F ξ hF.1 {freq n} x‖ = |Friction.sineCoord x (n+1)| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [← (Dirichlet.hasSum_repr_sq sineBasis _).tsum_eq,sq_abs,Friction.sineCoord_succ,
    tsum_eq_single n]
  · rw [projected_mode hF (measurableSet_singleton _) x n]
    simp
  intro k hk
  rw [projected_mode hF (measurableSet_singleton _) x k]
  simp [freq_injective.ne hk]

theorem supported_on_labels {ω : Label → ℕ} (x : Dirichlet.H)
    (h : ∀ n ∉ range ω, Friction.sineCoord x n = 0) :
    ∀ᵐ y ∂ν, ξ y ∉ range (fun i => (ω i : ℝ)) → F x y = 0 := by
  let B := range (fun i => (ω i : ℝ))
  have hB : MeasurableSet B := by
    apply ((countable_range (fun n : ℕ => (n:ℝ))).mono _).measurableSet
    rintro _ ⟨i,rfl⟩
    exact ⟨ω i,rfl⟩
  apply fixed_ae_zero F ξ hF.1 hB
  apply sineBasis.repr.injective
  apply lp.ext
  funext n
  rw [projected_mode hF hB x n]
  by_cases he : n+1 ∈ range ω
  · obtain ⟨i,hi⟩ := he
    have hf : freq n ∈ B := ⟨i,by change (ω i : ℝ) = freq n; rw [hi,freq_cast]⟩
    rw [indicator_of_mem hf,one_smul]
  have hz : sineBasis.repr x n = 0 := h (n+1) he
  rw [hz,smul_zero]

namespace FamilySolution

variable {R a L A μ C T c t : ℝ} {ω : Label → ℕ} {H : ℕ → ℝ} {g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {U V W D : OperatorPath}
    (h : FamilySolution ω R a L A μ C H g T c u)

include h

theorem projected_support (hw : StrongWave g u T U V W D) (hg : ∀ n : ℕ, 0 ≤ g n)
    (ht : t ∈ Ico 0 T) :
    ∀ᵐ y ∂ν, ξ y ∉ range (fun i => (ω i : ℝ)) → F (U t 0) y = 0 ∧ F (V t 0) y = 0 := by
  obtain ⟨hx,hy⟩ := hw.fourier ht
  have hu (n : ℕ) (hn : n ∉ range ω) : Friction.sineCoord (U t 0) n = 0 :=
    (congrFun hx.symm n).trans (h.support hg ht n hn).1
  have hv (n : ℕ) (hn : n ∉ range ω) : Friction.sineCoord (V t 0) n = 0 :=
    (congrFun hy.symm n).trans (h.support hg ht n hn).2
  filter_upwards [supported_on_labels hF _ hu,supported_on_labels hF _ hv] with y h1 h2 hz
  exact ⟨h1 hz,h2 hz⟩

theorem projected_estimate (hw : StrongWave g u T U V W D)
    (i : Label) (hl : 1 ≤ i.1) (hi : i ≠ (1,.F)) :
    ‖projection F ξ hF.1 {(ω i : ℝ)} (U 0 0)‖ + ‖projection F ξ hF.1 {(ω i : ℝ)} (V 0 0)‖ ≤
      C * Real.exp (-μ * H (i.1-1)) := by
  have he := h.data.estimate i hl hi
  obtain ⟨hx,hy⟩ := hw.fourier (left_mem_Ico.mpr h.physical.time_pos)
  rw [hx,hy] at he
  let n := ω i - 1
  have hn : ω i = n+1 := (Nat.sub_add_cancel (h.data.positive i)).symm
  rw [hn] at he
  rw [hn,freq_cast,projected_norm hF,projected_norm hF]
  exact he

end FamilySolution
end Damping.Terminal
