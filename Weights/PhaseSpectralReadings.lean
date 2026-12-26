module

public import Weights.PhaseSpectralPoint
public import Unified.SelectSpectrum
public import Damping.SpectralReadings

@[expose] public section

/-!
# Selecting point masses from the common readings

The hypotheses used here are exactly those supplied by the same
reader that rounds the string. The margin of one unit allows the
spectral radii to be chosen independently for all labels afterwards.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Select Damping.Clusters Damping.Spectral
open MeasureTheory Set Filter

variable {Y B : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] {A : B →ₗ.[ℝ] B}
    {U : B ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ φ : ℝ → ℝ}
    {p k : ℕ} [NeZero p] {z : Param p} {a R M L C : ℝ} {c r : Label → ℝ}

theorem windows (hU : Represents A U ω) (hγ : Damping.RegularDamping γ)
    (hr : Select.Readings (eigenfrequencies A) γ φ a R M L C k z) :
    ∃ c : Label → ℝ, (∀ i, c i ∈ eigenfrequencies A ∧
      |c i - R * Ω a 1 (18/5) (factors z) i| ≤ C) ∧
      ∀ r : Label → ℝ, ∃ N : Narrow Label U ω γ c r, Atoms N ∧ N.Readings φ a R M L k := by
  obtain ⟨w,-,hw,hd,hall⟩ := hr.centres
  have hh := (hr.every _ (hall (fun i => w i - 1) (fun i => by
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_one]))).2
  have hw' (i) : 2 ≤ w i := by
    have h : 1 ≤ w i - 1 := (hh.1 i).1
    linarith only [h]
  refine ⟨w,hw,?_⟩
  intro r
  have hp (i : Label) {x : ℝ} (hx : x ∈ phaseWindow γ (w i) (r i)) : |x - w i| ≤ 1 := by
    have hs := phaseWindow_bounds (r := r i) hγ (hw' i)
    exact (hs.2.2 _ hx _ hs.1).1.trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have hs (i : Label) : phaseWindow γ (w i) (r i) ⊆ Icc (w i - 1) (w i + 1) := by
    intro x hx
    constructor <;> linarith only [abs_le.mp (hp i hx)]
  obtain ⟨N,hN⟩ := narrow (r := r) hU hγ (fun i => (hw i).1) hw'
    (fun i j hij => (hd hij).mono (hs i) (hs j))
  exact ⟨N,hN,fun d h => (hr.every _ (hall d (fun i => hp i (h i)))).2⟩

def lower (R a L : ℝ) (j : ℕ) := L⁻¹ * Damping.Waits.freq R a (j/4)

theorem lower_tendsto (hR : 0 < R) (ha : 1 < a) (hL : 0 < L) :
    Tendsto (lower R a L) atTop atTop := by
  have ht : Tendsto (fun j : ℕ => j/4) atTop atTop := tendsto_atTop.mpr fun n =>
    (eventually_ge_atTop (4*n)).mono fun _ h => by omega
  exact (((tendsto_pow_atTop_atTop_of_one_lt ha).comp ht).const_mul_atTop hR).const_mul_atTop
    (inv_pos.mpr hL)

theorem active {N : Narrow Label U ω γ c r} (hN : N.Readings φ a R M L k)
    (hR : 0 < R) (ha : 1 < a) (hL : 0 < L) :
    ∀ j, ∀ i ∈ activeAt j, lower R a L j ≤ N.windows.lo i := by
  intro j i hi
  have hji : j/4 ≤ i.1 := by
    rcases mem_active_generation hi with h|h <;> omega
  exact (inv_mul_le_iff₀ hL).mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le hji) hR.le).trans (hN.lower i))

end Kirchhoff.Weights.Phase.Atomic
