module

public import Damping.SparseProfile
public import Damping.SparseAbsolute
public import Damping.SparsePackets
public import Damping.SpectralSeries

@[expose] public section

/-!
# Initial vectors for an arbitrary family of disjoint spectral windows

The placement is in the real Hilbert space of the represented operator.
The individual profiles depend on the actual spectral parameter of
the square root. All weighted integrals refer to the spectral measures
of the resulting two vectors.
-/

noncomputable section
namespace Damping.Sparse

open Damping.Clusters Damping.Waits MeasureTheory Set Filter
open scoped ENNReal

variable {ι Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (hω : Measurable ω)
    {a b : ι → ℝ} {g : ι → E}

theorem high_of_packets (ha : ∀ i, 1 ≤ a i)
    (hg : ∀ i, projection U ω hω (Icc (a i) (b i)) (g i) = g i)
    {u : E} (hu : HasSum g u) : projection U ω hω (Ici 1) u = u := by
  have hf (i : ι) : projection U ω hω (Ici 1) (g i) = g i := by
    apply U.injective
    apply Lp.ext
    filter_upwards [projection_ae U ω hω measurableSet_Ici (g i),
      fixed_ae_zero U ω hω measurableSet_Icc (hg i)] with y hp hzero
    rw [hp]
    by_cases h : ω y ∈ Ici (1 : ℝ)
    · exact indicator_of_mem (show y ∈ ω ⁻¹' Ici (1:ℝ) from h) _
    rw [indicator_of_notMem (show y ∉ ω ⁻¹' Ici (1:ℝ) from h)]
    exact (hzero fun hy => h ((ha i).trans hy.1)).symm
  rw [← (hu.mapL (projection U ω hω (Ici 1))).tsum_eq, ← hu.tsum_eq]
  exact tsum_congr hf

theorem initial_measure_eq (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hg : ∀ i, projection U ω hω (Icc (a i) (b i)) (g i) = g i)
    {β : ℝ} (hβ : 0 < β) (x v : ι → ℝ) {u₀ v₀ : E}
    (hu : HasSum (fun i => packetPosition U ω hω (g i) (ha i) (hab i) hβ (x i)) u₀)
    (hv : HasSum (fun i => (v i / β) • g i) v₀) :
    spectralMeasure U ω u₀ + spectralMeasure U ω v₀ =
      initialMeasure (fun i => spectralMeasure U ω (g i)) x v β := by
  have h₁ (i : ι) := position_fixed U ω hω (g i) (ha i) (hab i) hβ (hg i) (x i)
  have h₂ (i : ι) : projection U ω hω (Icc (a i) (b i)) ((v i / β) • g i) =
      (v i / β) • g i := by rw [map_smul, hg]
  rw [spectralMeasure_hasSum U ω hω (fun _ => measurableSet_Icc) hd h₁ hu,
    spectralMeasure_hasSum U ω hω (fun _ => measurableSet_Icc) hd h₂ hv,
    Measure.sum_add_sum, initialMeasure]
  exact congrArg Measure.sum (funext fun i =>
    packet_measures U ω hω (g i) (ha i) (hab i) hβ (hg i) (x i) (v i))

/-- One fixed pair of initial vectors from the central data. The sums
defining them converge absolutely. -/
theorem spectral_data_of_prepared [CompleteSpace E] {D : Type*} [Fintype D]
    {γ φ : ℝ → ℝ} {R r A μ C β : ℝ} {k : ℕ} {x v : ℕ × D → ℝ}
    {a b : ℕ × D → ℝ} {g : ℕ × D → E} (F : D)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (hr : 1 < r) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C) (hβ : 0 < β)
    (hk : 1 ≤ k) (hshift : A ≤ r ^ (k-1))
    (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hcap : ∀ i : ℕ × D, b i ≤ A * freq R r i.1)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hn : ∀ i, ‖g i‖ = 1)
    (hg : ∀ i, projection U ω hω (Icc (a i) (b i)) (g i) = g i)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) → x i ^ 2 + v i ^ 2 ≤
      (C * Real.exp (-μ * long γ φ (tail γ φ) R r A k (i.1 - 1))) ^ 2) :
    ∃ u₀ v₀ : E,
      HasSum (fun i => packetPosition U ω hω (g i) (ha i) (hab i) hβ (x i)) u₀ ∧
      HasSum (fun i => (v i / β) • g i) v₀ ∧
      projection U ω hω (Ici 1) u₀ = u₀ ∧ projection U ω hω (Ici 1) v₀ = v₀ ∧
      ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
        (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
          ∂(spectralMeasure U ω u₀ + spectralMeasure U ω v₀)) < ∞ := by
  have hs := absolute_of_prepared F hR hr hμ hC
    (long_ge_log_sq (k := k) hγ.2.1 hφ.2 hR hr hA) hcoeff
  have hu : Summable (fun i => packetPosition U ω hω (g i) (ha i) (hab i) hβ (x i)) := by
    refine Summable.of_norm_bounded (hs.div_const (Real.sqrt β)) fun i => ?_
    exact (position_bound U ω hω (g i) (ha i) (hab i) hβ (hn i) (x i)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (Real.sqrt_nonneg _))
  have hv : Summable (fun i => (v i / β) • g i) := by
    refine Summable.of_norm_bounded (hs.div_const β) fun i => ?_
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hβ]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hβ.le
  have h₁ (i : ℕ × D) := position_fixed U ω hω (g i) (ha i) (hab i) hβ (hg i) (x i)
  have h₂ (i : ℕ × D) : projection U ω hω (Icc (a i) (b i)) ((v i / β) • g i) =
      (v i / β) • g i := by rw [map_smul, hg]
  refine ⟨_,_,hu.hasSum,hv.hasSum,high_of_packets U ω hω ha h₁ hu.hasSum,
    high_of_packets U ω hω ha h₂ hv.hasSum,?_⟩
  rw [initial_measure_eq U ω hω ha hab hd hg hβ x v hu.hasSum hv.hasSum]
  let _ : ∀ i, IsProbabilityMeasure (spectralMeasure U ω (g i)) :=
    fun i => spectralMeasure_probability U ω hω (hn i)
  refine cluster_data_of_pairs (ν := fun i => spectralMeasure U ω (g i))
    F hγ hφ hfin hR hr hA hμ hC hβ hk hshift ?_ hcoeff
  intro i
  filter_upwards [spectralMeasure_support U ω hω measurableSet_Icc (hg i)] with w hw
  exact ⟨(ha i).trans hw.1, hw.2.trans (hcap i)⟩

end Damping.Sparse
