module

public import Damping.SpectralEquation
public import Damping.UniquenessPhysical

@[expose] public section

/-!
# Physical damping work as an inner product

The true damping vector on a smooth trajectory determines the
instantaneous loss. The spectral integral is integrable at each
individual time by the L² pairing.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Set Filter
open Damping.Clusters Damping.SpectralTail
open scoped InnerProductSpace ContDiff

variable {H Y ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ρ g : Y → ℝ} {γ : ℝ → ℝ}
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H} {β T : ℝ}
  {P Q : ℝ → H}

theorem Multiplies.rate {v d : H} {f : Y → ℝ} (hm : Multiplies U g v d)
    (hf : ⇑(U v) =ᵐ[ν] f) :
    Integrable (fun y => g y * ‖f y‖^2) ν ∧
    (∫ y, g y * ‖f y‖^2 ∂ν) = ⟪d,v⟫_ℝ := by
  have he : (fun y => ⟪U d y,U v y⟫_ℝ) =ᵐ[ν] fun y => g y * ‖f y‖^2 := by
    filter_upwards [hm,hf] with y hy hz
    rw [hy,real_inner_smul_left,hz,real_inner_self_eq_norm_sq]
  rw [← U.inner_map_map d v,L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) (U d) (U v)).congr he,integral_congr_ae he.symm⟩

theorem SmoothEvolution.damping (hs : SmoothEvolution A U ρ g T P Q) :
    ∃ D : ℝ → H, ContDiffOn ℝ ∞ D (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T, Multiplies U g (Q t) (D t) := by
  obtain ⟨_,_,_,hq,_⟩ := hs.equations
  obtain ⟨_,D,_,_,hd,_,h⟩ := hq.acceleration
  exact ⟨D,hd,fun t ht => (h t ht).2.1⟩

theorem SmoothEvolution.physical_loss [CompleteSpace H] [Countable ι]
    {S : Windows ι U ρ} {z : ℝ → S.Profile} {δ : ℝ}
    (hs : SmoothEvolution A U ρ (γ ∘ ρ) (Real.sqrt β * T) P (physicalV S β z))
    (hz : S.Rapid (Ico 0 T) z) (hβ : 0 < β)
    (hi : IntegrableOn (physicalPower S β γ z) (Ico 0 (Real.sqrt β * T)))
    (hl : 4 * (∫ t in Ico 0 (Real.sqrt β * T), physicalPower S β γ z t) ≤ δ) :
    let T' := Real.sqrt β * T
    let V := physicalV S β z
    ∃ D : ℝ → H, ContDiffOn ℝ ∞ D (Ico 0 T') ∧
      (∀ t ∈ Ico 0 T', Multiplies U (γ ∘ ρ) (V t) (D t)) ∧
      IntegrableOn (fun t => ⟪D t,V t⟫_ℝ) (Ico 0 T') ∧
      4 * (∫ t in Ico 0 T', ⟪D t,V t⟫_ℝ) ≤ δ := by
  intro T' V
  obtain ⟨D,hD,hd⟩ := hs.damping
  have he : physicalPower S β γ z =ᵐ[volume.restrict (Ico 0 T')] fun t => ⟪D t,V t⟫_ℝ := by
    refine ae_restrict_of_forall_mem measurableSet_Ico ?_
    intro t ht
    refine ((hd t ht).rate (f := fun y => β⁻¹ • S.coord (z (t / Real.sqrt β)) y) ?_).2
    have htime := scaled_time_mem (Real.sqrt_pos.mpr hβ) ht
    rw [physicalV,map_smul]
    filter_upwards [Lp.coeFn_smul β⁻¹ (U (S.total (z (t / Real.sqrt β)))),
      S.coe_total (hz.summable htime)] with y hy hy'
    rw [hy,Pi.smul_apply,hy']
  exact ⟨D,hD,hd,Integrable.congr hi he,by rw [← integral_congr_ae he]; exact hl⟩

end Damping.Spectral
