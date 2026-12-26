module

public import Damping.Spectral
public import Damping.SpectralSupport
public import Damping.Statement
public import Damping.Dini

@[expose] public section

/-!
# From the hypotheses on the operator to narrow spectral windows

The representation is chosen before the targets, their widths, or the
damping. Spectral centres can also be fixed before specifying the
widths. No positivity of the projection of a singleton is required.
-/

noncomputable section
open Set MeasureTheory Filter Kirchhoff.Weights
open scoped InnerProductSpace
namespace Damping.Spectral
open Damping.Clusters

variable {ι H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {A : H →ₗ.[ℝ] H}

/-- The real form uses exactly the graph hypotheses in DomainSpectrum. -/
theorem exists_real_representation (hA : IsSelfAdjoint A) (h : OperatorNonnegative A) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval),
      (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
        Represents A U ω :=
  exists_representation hA (nonnegative_iff.mpr h)

variable {γ : ℝ → ℝ}

theorem continuous_damping (hγ : RegularDamping γ) : ContinuousOn γ (Ici 1) := by
  obtain ⟨hm,hp,θ,hθ,hr⟩ := hγ
  exact Dini.damping_continuous (hm.mono (Ici_subset_Ici.mpr zero_le_one))
    (fun _ hx => hp _ (zero_le_one.trans hx)) hθ hr

theorem regular_band (hγ : RegularDamping γ) {c b : ℝ} (hc : 2 ≤ c) (hb : 0 < b)
    (hb' : b ≤ 1) :
    c ∈ band γ b c ∧ band γ b c ⊆ Ici 1 ∧
    (∀ x ∈ band γ b c, ∀ y ∈ band γ b c, |x-y| ≤ b ∧ |γ x - γ y| ≤ b) := by
  obtain ⟨hm,hp,θ,hθ,hr⟩ := hγ
  exact band_bounds (fun _ hx => hp _ (zero_le_one.trans hx))
    (hm.mono (Ici_subset_Ici.mpr zero_le_one)) hθ.le hr hb hb' hc

variable [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}

/-- A chosen spectral centre still admits a unit vector at every
positive accuracy, simultaneously in frequency and damping. -/
theorem Represents.unit_window (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    (hγ : RegularDamping γ) {c b : ℝ} (hc : c ∈ frequencySpectrum A) (hb : 0 < b) :
    ∃ g : H, ‖g‖ = 1 ∧ projection U ω hU.1 (band γ b c) g = g := by
  have hg := hγ.2.1 1 zero_le_one
  exact exists_projected_unit _ (hU.projection_ne_zero hA c hc
    (b / (2 * (1 + γ 1))) (div_pos hb (by linarith)))
    (projection_idem U ω hU.1 _ measurableSet_Icc)

/-- Separation is uniform over all later choices of damping and
accuracy, with a single pair of constants from relative density. -/
theorem Represents.fixed_centres (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    (hrel : RelativelyDense (frequencySpectrum A)) :
    ∃ C > 0, ∃ L > 0, ∀ p : ι → ℝ, (∀ i, L ≤ p i) →
      (∀ i j, i ≠ j → 2*C + 2 < |p i - p j|) →
      ∃ c : ι → ℝ, (∀ i, c i ∈ frequencySpectrum A ∧ 2 ≤ c i ∧ |c i - p i| ≤ C) ∧
        ∀ (γ : ℝ → ℝ), RegularDamping γ → ∀ b : ι → ℝ,
          (∀ i, 0 < b i) → (∀ i, b i ≤ 1) →
          Pairwise (fun i j => Disjoint (band γ (b i) (c i)) (band γ (b j) (c j))) ∧
          ∃ g : ι → H,
            (∀ i, ‖g i‖ = 1 ∧ projection U ω hU.1 (band γ (b i) (c i)) (g i) = g i) ∧
            Pairwise (fun i j => ⟪g i, g j⟫_ℝ = 0) := by
  obtain ⟨C,hC,L,hL,hs⟩ := hrel
  refine ⟨C,hC,max L (C+2),hL.trans_le (le_max_left _ _), ?_⟩
  intro p hp hsep
  choose c hc hclose using fun i => hs (p i) ((le_max_left _ _).trans (hp i))
  have hc' (i) : 2 ≤ c i := by
    linarith [(abs_le.mp (hclose i)).1, (le_max_right _ _).trans (hp i)]
  refine ⟨c,fun i => ⟨hc i,hc' i,hclose i⟩,?_⟩
  intro γ hγ b hb hb'
  have hbnd i := regular_band hγ (hc' i) (hb i) (hb' i)
  have hd : Pairwise (fun i j => Disjoint (band γ (b i) (c i)) (band γ (b j) (c j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hxi := abs_le.mp ((hbnd i).2.2 _ hi _ (hbnd i).1).1
    have hxj := abs_le.mp ((hbnd j).2.2 _ hj _ (hbnd j).1).1
    have hci := abs_le.mp (hclose i)
    have hcj := abs_le.mp (hclose j)
    exact (not_le.mpr (hsep i j hij)) (abs_le.mpr (by
      constructor <;> linarith [hb' i, hb' j]))
  choose g hg hPg using fun i => hU.unit_window hA hγ (hc i) (hb i)
  exact ⟨hd, g, fun i => ⟨hg i,hPg i⟩, fun i j hij => orthogonal_of_disjoint U ω hU.1
    measurableSet_Icc measurableSet_Icc (hd hij) (hPg i) (hPg j)⟩

end Damping.Spectral
