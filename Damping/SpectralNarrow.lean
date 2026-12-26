module

public import Damping.SpectralBand
public import Damping.SpectralFamily

@[expose] public section

/-!
# Choosing narrow positive-frequency windows from the actual operator

The spectral centres precede all later choices of scales and damping.
The point around which the two-parameter response is evaluated may be
chosen anywhere in the selected interval.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Set Kirchhoff.Weights Kirchhoff.Weights.Cluster

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Narrow (ι : Type*) (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (γ : ℝ → ℝ)
    (c r : ι → ℝ) where
  high : ∀ i, 2 ≤ c i
  regular : RegularDamping γ
  meas : Measurable ω
  disjoint : Pairwise (fun i j => Disjoint
    (phaseWindow γ (c i) (r i)) (phaseWindow γ (c j) (r j)))
  g : ι → H
  unit : ∀ i, ‖g i‖ = 1
  fixed : ∀ i, projection U ω meas (phaseWindow γ (c i) (r i)) (g i) = g i

namespace Narrow
variable {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r : ι → ℝ}
  (F : Narrow ι U ω γ c r)

include F in
theorem centre_mem (i : ι) : c i ∈ phaseWindow γ (c i) (r i) :=
  (phaseWindow_bounds F.regular (F.high i)).1

def windows : Windows ι U ω where
  meas := F.meas
  lo i := c i - Real.exp (-(r i ^ 2)) / (2 * (1 + γ 1))
  hi i := c i + Real.exp (-(r i ^ 2)) / (2 * (1 + γ 1))
  ordered i := (F.centre_mem i).1.trans (F.centre_mem i).2
  positive i := (phaseWindow_bounds (r := r i) F.regular (F.high i)).2.1
    (left_mem_Icc.mpr ((F.centre_mem i).1.trans (F.centre_mem i).2))
  disjoint := F.disjoint
  g := F.g
  unit := F.unit
  fixed := F.fixed

theorem cell_eq (i : ι) : F.windows.cell i = phaseWindow γ (c i) (r i) := rfl

def curve {β : ℝ} (hβ : β ≤ 1) {d : ι → ℝ} (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
    (i : ι) : C(↥(F.windows.cell i), Band (spectralParam β γ (d i)) (r i)) :=
  phaseCurve F.regular (F.high i) hβ (hd i)

theorem curve_val {β : ℝ} (hβ : β ≤ 1) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i)) (i : ι) (x : ↥(F.windows.cell i)) :
    (F.curve hβ hd i x).val = spectralParam β γ x.val := rfl

theorem window_hi (i : ι) : F.windows.hi i ≤ c i + 1 := by
  have h := phaseWindow_bounds (r := r i) F.regular (F.high i)
  have hx : F.windows.hi i ∈ phaseWindow γ (c i) (r i) :=
    right_mem_Icc.mpr (F.windows.ordered i)
  have he := (h.2.2 _ hx _ h.1).1.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  linarith [(abs_le.mp he).2]

theorem window_lo (i : ι) : c i - 1 ≤ F.windows.lo i := by
  have h := phaseWindow_bounds (r := r i) F.regular (F.high i)
  have hx : F.windows.lo i ∈ phaseWindow γ (c i) (r i) :=
    left_mem_Icc.mpr (F.windows.ordered i)
  have he := (h.2.2 _ hx _ h.1).1.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  linarith [(abs_le.mp he).1]

end Narrow
end Damping.Clusters

namespace Damping.Spectral
open Damping.Clusters MeasureTheory Set Kirchhoff.Weights
variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : H →ₗ.[ℝ] H} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}

/-- Once separated targets have been fixed, the same spectral centres
work for every later choice of the frequency scales. -/
theorem Represents.narrow (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    (hrel : RelativelyDense (frequencySpectrum A)) :
    ∃ C > 0, ∃ L > 0, ∀ p : ι → ℝ, (∀ i, L ≤ p i) →
      (∀ i j, i ≠ j → 2*C + 2 < |p i - p j|) →
      ∃ c : ι → ℝ, (∀ i, c i ∈ frequencySpectrum A ∧ 2 ≤ c i ∧ |c i - p i| ≤ C) ∧
        ∀ (γ : ℝ → ℝ), RegularDamping γ → ∀ r : ι → ℝ,
          Nonempty (Narrow ι U ω γ c r) := by
  obtain ⟨C,hC,L,hL,hs⟩ := hU.fixed_centres (ι := ι) hA hrel
  refine ⟨C,hC,L,hL,?_⟩
  intro p hp hsep
  obtain ⟨c,hc,h⟩ := hs p hp hsep
  refine ⟨c,hc,?_⟩
  intro γ hγ r
  obtain ⟨hd,g,hg,-⟩ := h γ hγ (fun i => Real.exp (-(r i ^ 2)))
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  exact ⟨⟨fun i => (hc i).2.1,hγ,hU.1,hd,g,fun i => (hg i).1,fun i => (hg i).2⟩⟩

end Damping.Spectral
