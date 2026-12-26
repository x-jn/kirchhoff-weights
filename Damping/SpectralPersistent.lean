module

public import Damping.SpectralOutcome
public import Damping.CyclicProjection
public import Damping.LocalModes
public import Damping.Uniqueness

@[expose] public section

/-!
# Persistence of the spectral support

Each missing frequency solves a linear initial-value problem with zero
data and a continuous prescribed coefficient. This includes frequency
zero because the displacement equation is part of the modal system.
-/

noncomputable section
namespace Damping.Spectral

open MeasureTheory Set Filter
open Damping.Clusters (projection projection_ae)

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Y] {ν : Measure Y} {A : H →ₗ.[ℝ] H}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω g : Y → ℝ} {T : ℝ} {p q : H}
    {P Q : ℝ → H} {B : Set ℝ}

theorem fixed_iff_zero_off (hω : Measurable ω) (hB : MeasurableSet B) (x : H) :
    projection U ω hω B x = x ↔ ∀ᵐ y ∂ν, ω y ∉ B → U x y = 0 := by
  have hp := projection_ae U ω hω hB x
  constructor
  · intro hx
    rw [hx] at hp
    filter_upwards [hp] with y hy h
    exact hy.trans (indicator_of_notMem (show y ∉ ω ⁻¹' B from h) _)
  intro hx
  apply U.injective
  apply Lp.ext
  filter_upwards [hp,hx] with y hy hz
  rw [hy]
  by_cases hh : ω y ∈ B
  · exact indicator_of_mem (show y ∈ ω ⁻¹' B from hh) _
  exact (indicator_of_notMem (show y ∉ ω ⁻¹' B from hh) _).trans (hz hh).symm

theorem Evolution.projection_fixed
    (hs : Evolution U ω g (fun s => 1+s) (Ico 0 T) p q P Q)
    (hA : Represents A U ω) (hB : MeasurableSet B)
    (hp : projection U ω hA.1 B p = p) (hq : projection U ω hA.1 B q = q)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    projection U ω hA.1 B (P t) = P t ∧ projection U ω hA.1 B (Q t) = Q t := by
  obtain ⟨u,v,h,he⟩ := hs.modal
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  obtain ⟨_,hlip⟩ := h.lipschitz_strain_on hA.1 hA.2.1 ordConnected_Ico hsub
  have hm := (h.restrictTo hsub (left_mem_Icc.mpr ht.1)).modes
  have hc : ContinuousOn (fun r => 1 + Local.strain ν ω (u r)) (Icc 0 t) :=
    continuousOn_const.add hlip.continuousOn
  have hp' := (fixed_iff_zero_off hA.1 hB p).mp hp
  have hq' := (fixed_iff_zero_off hA.1 hB q).mp hq
  have hz : ∀ᵐ y ∂ν, ω y ∉ B → U (P t) y = 0 ∧ U (Q t) y = 0 := by
    filter_upwards [hm,hp',hq',(he t ht).1,(he t ht).2] with y hy h₁ h₂ h₃ h₄ hB'
    have hu : Local.IsModal (Icc 0 t) 0 (ω y) (g y)
        (fun r => 1 + Local.strain ν ω (u r)) (U p y) (U q y)
        (fun _ => 0) (fun _ => 0) := by
      refine ⟨(h₁ hB').symm,(h₂ hB').symm,fun r _ => ?_,fun r _ => ?_⟩
      · exact hasDerivWithinAt_const r _ (0 : ℝ)
      simp only [smul_zero,sub_zero]
      exact hasDerivWithinAt_const r _ (0 : ℝ)
    rw [h₃,h₄]
    exact hy.unique hu hc t (right_mem_Icc.mpr ht.1)
  exact ⟨(fixed_iff_zero_off hA.1 hB _).mpr (hz.mono fun _ h' h₀ => (h' h₀).1),
    (fixed_iff_zero_off hA.1 hB _).mpr (hz.mono fun _ h' h₀ => (h' h₀).2)⟩

end Damping.Spectral
