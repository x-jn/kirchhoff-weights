module

public import Damping.SparseSelection
public import Damping.SparseLift
public import Damping.SpectralWindows

@[expose] public section

/-!
# From the finite criterion and relative density to initial data

The cap and the wait offset are fixed first. For all sufficiently large
scales, every choice of positive window widths up to one is possible,
with a common family of centres. For the chosen windows the physical
data are the two packet sums, with an exact scalar spectral measure.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Coupled Set Filter MeasureTheory
open Damping.Waits Damping.Clusters
open scoped ENNReal InnerProductSpace

variable {p K : ℕ} [NeZero p] {a f g lo hi : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p}

theorem separated_targets (H : Chosen F a f g lo hi K z) (L D : ℝ) :
    let Ω₀ := Ω a f g (factors z)
    ∀ᶠ R : ℝ in atTop, (∀ i, L ≤ R * Ω₀ i) ∧
      ∀ i j, i ≠ j → D < |R * Ω₀ i - R * Ω₀ j| := by
  intro Ω₀
  have hL := mul_pos H.lower H.low
  have hmin (i : Label) : f * lo ≤ Ω₀ i :=
    (le_mul_of_one_le_right hL.le (one_le_pow₀ H.grows.le)).trans (H.bounds i).1
  obtain ⟨η,hη,hgap⟩ := H.separation
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (L / (f*lo)),
    eventually_gt_atTop (D / (η*(f*lo)))] with R hR h₁ h₂
  refine ⟨fun i => ((div_le_iff₀ hL).mp h₁).trans
    (mul_le_mul_of_nonneg_left (hmin i) hR.le),?_⟩
  intro i j hij
  rw [← mul_sub,abs_mul,abs_of_pos hR]
  exact ((div_lt_iff₀ (mul_pos hη hL)).mp h₂).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      ((hmin i).trans (le_max_left _ _)) hη.le).trans (hgap i j hij)) hR.le)

variable {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {B : E →ₗ.[ℝ] E} {γ φ : ℝ → ℝ}

/-- The arbitrary positive widths can be specified after the centres and
after the real damping is known. The same projected unit vectors handle
every prepared pair, independently of the power and radius. -/
theorem selected_spectral_data (H : Chosen F a f g lo hi K z)
    (hU : Spectral.Represents B U ω) (hB : IsSelfAdjoint B)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum B))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : criterion γ φ < ⊤) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k-1) ∧ Admissible γ φ a A θ k ∧
      ∃ C₀ > 0, ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∃ c : Label → ℝ,
        (∀ i, c i ∈ Kirchhoff.Weights.frequencySpectrum B ∧ 2 ≤ c i ∧
          |c i - R * Ω a f g (factors z) i| ≤ C₀) ∧
        ∀ δ : Label → ℝ, (∀ i, 0 < δ i) → (∀ i, δ i ≤ 1) →
          Pairwise (fun i j => Disjoint (band γ (δ i) (c i)) (band γ (δ j) (c j))) ∧
          (∀ i, ∀ y ∈ band γ (δ i) (c i), 1 ≤ y ∧ y ≤ A * freq R a i.1 ∧
            ∀ m, i ∈ activeAt m → y ≤ A * freq R a (m/4)) ∧
          ∃ G : Label → E,
            (∀ i, ‖G i‖ = 1 ∧ projection U ω hU.1 (band γ (δ i) (c i)) (G i) = G i) ∧
            Pairwise (fun i j => ⟪G i, G j⟫_ℝ = 0) ∧
            ∀ (x v : Label → ℝ) (μ C β : ℝ), 0 < μ → 0 ≤ C → 0 < β →
              (∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → x i ^ 2 + v i ^ 2 ≤
                (C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1-1)))^2) →
              ∃ u₀ v₀ : E,
                projection U ω hU.1 (Ici 1) u₀ = u₀ ∧ projection U ω hU.1 (Ici 1) v₀ = v₀ ∧
                spectralMeasure U ω u₀ + spectralMeasure U ω v₀ =
                  initialMeasure (fun i => spectralMeasure U ω (G i)) x v β ∧
                ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
                  (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
                    ∂(spectralMeasure U ω u₀ + spectralMeasure U ω v₀)) < ∞ := by
  have hf : Converges γ φ := (finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hfin
  obtain ⟨A,hA,θ,hθ,hθ',_,k,hk,hshift,had,_,hcap⟩ := schedule_for_chosen H hγ hφ hf
  obtain ⟨C₀,hC₀,L,_,hpick⟩ := hU.fixed_centres (ι := Label) hB hrel
  refine ⟨A,hA,θ,hθ,hθ',k,hk,hshift,had,C₀,hC₀,?_⟩
  filter_upwards [hcap C₀,separated_targets H L (2*C₀+2)] with R hR hs
  obtain ⟨c,hc,hwin⟩ := hpick (fun i => R * Ω a f g (factors z) i) hs.1 hs.2
  refine ⟨hR.1,c,hc,?_⟩
  intro δ hδ hδ'
  obtain ⟨hd,G,hG,ho⟩ := hwin γ hγ δ hδ hδ'
  have hbnd i := Spectral.regular_band hγ (hc i).2.1 (hδ i) (hδ' i)
  have hfreq (i : Label) (y : ℝ) (hy : y ∈ band γ (δ i) (c i)) :=
    hR.2 c (fun j => (hc j).2.2) i y (((hbnd i).2.2 _ hy _ (hbnd i).1).1.trans (hδ' i))
  refine ⟨hd,hfreq,G,hG,ho,?_⟩
  intro x v μ C β hμ hC hβ hcoeff
  let l i := c i - δ i / (2 * (1 + γ 1))
  let b i := c i + δ i / (2 * (1 + γ 1))
  have hlb (i) : l i ≤ b i := (hbnd i).1.1.trans (hbnd i).1.2
  have hl (i) : 1 ≤ l i := (hfreq i _ (left_mem_Icc.mpr (hlb i))).1
  have hb (i) : b i ≤ A * freq R a i.1 := (hfreq i _ (right_mem_Icc.mpr (hlb i))).2.1
  obtain ⟨u₀,v₀,hu,hv,hPu,hPv,hi⟩ :=
    spectral_data_of_prepared U ω hU.1 .F hγ hφ hf hR.1 H.grows hA hμ hC hβ hk hshift
      hl hlb hb hd (fun i => (hG i).1) (fun i => (hG i).2) hcoeff
  exact ⟨u₀,v₀,hPu,hPv,initial_measure_eq U ω hU.1 hl hlb hd
    (fun i => (hG i).2) hβ x v hu hv,hi⟩

end Damping.Sparse
