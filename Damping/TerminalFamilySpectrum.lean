module

public import Damping.TerminalFamilyModel
public import Damping.TerminalFamilyMultiplier
public import Damping.SpectralIndependent
public import Damping.LocalConverse

@[expose] public section

/-!
# Arbitrary damping functions in any representation of the string

A spectral representation may use a measure space much larger than
the sine spectrum. Each L² vector vanishes off that spectrum. This
allows changing the damping away from the positive integers, also in
the strong derivative identities and in the time-uniform modal equation.
No measurability of the original function is required.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Unified.Stage.WaitFamily Set Filter MeasureTheory
open Damping.Local Damping.Spectral

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {F : Dirichlet.H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ}

theorem sine_support (hF : Represents (Friction.powerOperator 1) F ξ)
    (x : Dirichlet.H) : ∀ᵐ y ∂ν, ξ y ∉ range freq → F x y = 0 := by
  have hs : Multiplies sineModel (sineRestriction (fun _ => 1) ∘ freq) x x := by
    apply Measure.ae_count_iff.mpr
    intro n
    simp only [Function.comp_apply,sineRestriction_freq,one_smul]
  have hv := (sineModel_represents.multiplies_iff hF (Friction.powerOperator_selfAdjoint 1)
    laplacian_nonnegative (measurable_sineRestriction _)).mp hs
  filter_upwards [hv] with y hy h
  simpa only [Function.comp_apply,sineRestriction,indicator_of_notMem h,zero_smul] using hy

theorem lp_sine_support (hF : Represents (Friction.powerOperator 1) F ξ)
    (x : Lp ℝ 2 ν) : ∀ᵐ y ∂ν, ξ y ∉ range freq → x y = 0 := by
  simpa only [F.apply_symm_apply] using sine_support hF (F.symm x)

variable {g γ m : ℝ → ℝ} {J : Set ℝ} {u v : ℝ → Y → ℝ} {p q : Dirichlet.H}

theorem replace_graph_damping (hF : Represents (Friction.powerOperator 1) F ξ)
    (he : ∀ n, g (freq n) = γ (freq n))
    (h : IsGraphSolution ν ξ (g ∘ ξ) m J 0 (F p) (F q) u v) :
    IsGraphSolution ν ξ (γ ∘ ξ) m J 0 (F p) (F q) u v := by
  obtain ⟨U,D,V,B,hh⟩ := h.motion
  refine ⟨h.start,h.initialU,h.initialV,h.domain,h.cont,U,D,V,B,fun t ht => ?_⟩
  obtain ⟨hu,hv,hU,hD,hV,hB⟩ := hh t ht
  refine ⟨hu,hv,hU,hD,hV,hB.trans ?_⟩
  filter_upwards [hD,lp_sine_support hF (D t)] with y hy hz
  by_cases hi : ξ y ∈ range freq
  · obtain ⟨n,hn⟩ := hi
    simp only [Function.comp_apply,← hn,he]
  simp only [acc,hy.symm.trans (hz hi),smul_zero]

theorem replace_modal_damping (hF : Represents (Friction.powerOperator 1) F ξ)
    (he : ∀ n, g (freq n) = γ (freq n))
    (h : IsSolution ν ξ (g ∘ ξ) m J 0 (F p) (F q) u v)
    (hJ : J.OrdConnected) (hJ' : J ⊆ Ici 0) (hm : ContinuousOn m (Ici 0)) :
    IsSolution ν ξ (γ ∘ ξ) m J 0 (F p) (F q) u v := by
  refine ⟨h.start,h.domain,h.cont,?_⟩
  filter_upwards [h.modes,sine_support hF p,sine_support hF q] with y hy hp hq
  by_cases hi : ξ y ∈ range freq
  · obtain ⟨n,hn⟩ := hi
    simpa only [Function.comp_apply,← hn,he] using hy
  refine ⟨hy.initialU,hy.initialV,hy.du,fun t ht => ?_⟩
  have hs : Icc 0 t ⊆ J := hJ.out h.start ht
  have hz : IsModal (Icc 0 t) 0 (ξ y) ((g ∘ ξ) y)
      (fun s => m (Local.strain ν ξ (u s))) (F p y) (F q y) (fun _ => 0) (fun _ => 0) := by
    refine ⟨(hp hi).symm,(hq hi).symm,fun _ _ => hasDerivWithinAt_const _ _ _,?_⟩
    intro s _
    simp only [smul_zero,sub_zero]
    exact hasDerivWithinAt_const _ _ _
  have hc := (h.continuousOn_coefficient hJ hF.2.1 hF.1 hm).mono hs
  have hv := ((Uniqueness.restrict_modal hy hs).unique hz hc t
    (right_mem_Icc.mpr (hJ' ht))).2
  simpa only [hv,smul_zero] using hy.dv t ht

end Damping.Terminal
