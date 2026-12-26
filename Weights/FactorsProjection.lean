module

public import Weights.FactorsSchedule
public import Weights.DomainWindow
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

/-!
# Real spectral packets for the selected cluster windows

The orthonormal vectors come from the spectral projections of the
operator. Their scalar measures are supported on the entire permitted
windows and are probability measures, also for continuous spectrum.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Filter Set Topology MeasureTheory
open scoped InnerProductSpace ENNReal

variable {p K : ℕ} [NeZero p] {a f g lo hi R : ℝ} {φ : ℝ → ℝ}
  {σ : Type*} {F : Family σ} {z : Param p}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E}

theorem measurableSet_cluster (a R : ℝ) (w : Label → ℝ) (i : Label) :
    MeasurableSet (cluster a R w i) := measurableSet_Icc

theorem cluster_units (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {w : Label → ℝ} (hw : ∀ i, w i ∈ frequencySpectrum A)
    (hd : Pairwise (fun i j => Disjoint (cluster a R w i) (cluster a R w j))) :
    ∃ G : Label → E, Orthonormal ℝ G ∧
      ∀ i, frequencyProjection hA hn (measurableSet_cluster a R w i) (G i) = G i ∧
        IsProbabilityMeasure (frequencyMeasure hA hn (G i)) ∧
        ∀ᵐ ξ ∂frequencyMeasure hA hn (G i), ξ ∈ cluster a R w i := by
  have hp (i : Label) : frequencyProjection hA hn (measurableSet_cluster a R w i) ≠ 0 :=
    frequencyProjection_nonzero_of_mem hA hn (hw i) (Real.exp_pos (-(scale R a i.1)^2))
  choose G hG he using fun i => frequencyProjection_unit hA hn (hp i)
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · intro i j hij
    have h := frequencyProjection_disjoint hA hn (measurableSet_cluster a R w i)
      (measurableSet_cluster a R w j) (hd hij) (G i) (G j)
    rwa [he,he] at h
  · intro i
    refine ⟨he i,⟨?_⟩,(frequencyProjection_fixed_iff hA hn _ _).mp (he i)⟩
    have h := congrArg ENNReal.ofReal (frequencyMeasure_univ hA hn (G i))
    rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _), hG, one_pow,
      ENNReal.ofReal_one] at h

/-- The same shift controls all points of the spectral packets associated
with a fixed scale, and works at every sufficiently large scale. -/
theorem Chosen.spectral_packets (H : Chosen F a f g lo hi K z)
    (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hS : RelativelyDense (frequencySpectrum A)) (hw : IsWeight φ) (hf : FiniteWeight φ) :
    ∃ k : ℕ, 1 ≤ k ∧
      Tendsto (fun R => StageWeight.budget a R (wait φ a k R)) atTop (𝓝 0) ∧
      Tendsto (fun R => StageWeight.total a R (wait φ a k R)) atTop (𝓝 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop,
        StageWeight.Waits a R (wait φ a k R) ∧
        Tendsto (fun j => Real.sqrt (tail (augmented φ) (scale R a (j+1)))) atTop (𝓝 0) ∧
        ∃ (w : Label → ℝ) (G : Label → E), Function.Injective w ∧ Orthonormal ℝ G ∧
          (∀ i, w i ∈ frequencySpectrum A ∧ |w i - R * Ω a f g (factors z) i| ≤ C) ∧
          Pairwise (fun i j => Disjoint (cluster a R w i) (cluster a R w j)) ∧
          (∀ i, cluster a R w i ⊆ Ici 1 ∩ window a f g (factors z) R (C+1) i) ∧
          (∀ i, frequencyProjection hA hn (measurableSet_cluster a R w i) (G i) = G i ∧
            IsProbabilityMeasure (frequencyMeasure hA hn (G i)) ∧
            ∀ᵐ ξ ∂frequencyMeasure hA hn (G i), ξ ∈ cluster a R w i) ∧
          ∀ (j : ℕ) (d : Letter), ∀ x ∈ cluster a R w (j+1,d),
            x ≤ scale R a (j+k) ∧
            φ x ≤ Real.sqrt (tail (augmented φ) (scale R a (j+1))) * wait φ a k R j := by
  obtain ⟨k,hk,hb,ht,C,hC,hs⟩ := H.spectral_schedule hw hf hS
  refine ⟨k,hk,hb,ht,C,hC,?_⟩
  filter_upwards [hs] with R hR
  obtain ⟨hW,hlim,w,hinj,hω,_,hd,he,hφ⟩ := hR
  obtain ⟨G,hG,hg⟩ := cluster_units hA hn (fun i => (hω i).1) hd
  exact ⟨hW,hlim,w,G,hinj,hG,hω,hd,he,hg,hφ⟩

end Kirchhoff.Weights.Coupled
