module

public import Damping.SpectralPersistent

@[expose] public section

/-!
# Exact joint support of the displacement and velocity

The reverse implication uses uniqueness anchored at the terminal
point of each compact interval. The damping is left unchanged. In
particular the joint frequency measure has exactly the same measurable
null sets as at time zero.
-/

noncomputable section
namespace Damping.Local

open Set Filter
open scoped NNReal

private theorem deriv_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a b t : ℝ} {v : E}
    (h : HasDerivWithinAt u v (Icc a b) t) (ht : t ∈ Ioc a b) :
    HasDerivWithinAt u v (Iic t) t :=
  h.mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right ht.2))

theorem IsModal.terminal_zero {b ω g p q : ℝ} {c u v : ℝ → ℝ}
    (h : IsModal (Icc 0 b) 0 ω g c p q u v) (hb : 0 ≤ b)
    (hc : ContinuousOn c (Icc 0 b)) (hu : u b = 0) (hv : v b = 0) :
    p = 0 ∧ q = 0 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let K : ℝ≥0 := ⟨max M 0, le_max_right ..⟩
  have hK (t : ℝ) (ht : t ∈ Ioc 0 b) : ‖c t‖ ≤ K :=
    (hM t (Ioc_subset_Icc_self ht)).trans (le_max_left ..)
  have hz : IsModal (Icc 0 b) 0 ω g c (0:ℝ) 0 (fun _ => 0) (fun _ => 0) := by
    refine ⟨rfl,rfl,fun r _ => ?_,fun r _ => ?_⟩
    · exact hasDerivWithinAt_const r _ (0:ℝ)
    simp only [smul_zero,sub_zero]
    exact hasDerivWithinAt_const r _ (0:ℝ)
  have hq := ODE_solution_unique_of_mem_Icc_left
    (v := fun t => Linear.field (ω^2) (2*g) (c t)) (s := fun _ => univ)
    (fun t ht => (Linear.lipschitz (hK t ht) _ _).lipschitzOnWith)
    (HasDerivWithinAt.continuousOn h.field_deriv)
    (fun t ht => deriv_left (h.field_deriv t (Ioc_subset_Icc_self ht)) ht)
    (fun _ _ => trivial) (HasDerivWithinAt.continuousOn hz.field_deriv)
    (fun t ht => deriv_left (hz.field_deriv t (Ioc_subset_Icc_self ht)) ht)
    (fun _ _ => trivial) (by simp [hu,hv])
  rw [← h.initialU,← h.initialV]
  exact Prod.mk.inj (hq (left_mem_Icc.mpr hb))

end Damping.Local

namespace Damping.Spectral

open MeasureTheory Set Filter
open Damping.Clusters (projection projection_ae)

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Y] {ν : Measure Y} {A : H →ₗ.[ℝ] H}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω g : Y → ℝ} {T : ℝ} {p q : H}
    {P Q : ℝ → H} {B : Set ℝ}

theorem Evolution.projection_fixed_iff
    (hs : Evolution U ω g (fun s => 1+s) (Ico 0 T) p q P Q)
    (hA : Represents A U ω) (hB : MeasurableSet B)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (projection U ω hA.1 B (P t) = P t ∧ projection U ω hA.1 B (Q t) = Q t) ↔
      projection U ω hA.1 B p = p ∧ projection U ω hA.1 B q = q := by
  refine ⟨?_,fun h => hs.projection_fixed hA hB h.1 h.2 ht⟩
  rintro ⟨hp,hq⟩
  obtain ⟨u,v,h,he⟩ := hs.modal
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  obtain ⟨_,hlip⟩ := h.lipschitz_strain_on hA.1 hA.2.1 ordConnected_Ico hsub
  have hm := (h.restrictTo hsub (left_mem_Icc.mpr ht.1)).modes
  have hc : ContinuousOn (fun r => 1 + Local.strain ν ω (u r)) (Icc 0 t) :=
    continuousOn_const.add hlip.continuousOn
  have hp' := (fixed_iff_zero_off hA.1 hB (P t)).mp hp
  have hq' := (fixed_iff_zero_off hA.1 hB (Q t)).mp hq
  have hz : ∀ᵐ y ∂ν, ω y ∉ B → U p y = 0 ∧ U q y = 0 := by
    filter_upwards [hm,hp',hq',(he t ht).1,(he t ht).2] with y hy h₁ h₂ h₃ h₄ hB'
    exact hy.terminal_zero ht.1 hc (h₃.symm.trans (h₁ hB')) (h₄.symm.trans (h₂ hB'))
  exact ⟨(fixed_iff_zero_off hA.1 hB _).mpr (hz.mono fun _ h' h₀ => (h' h₀).1),
    (fixed_iff_zero_off hA.1 hB _).mpr (hz.mono fun _ h' h₀ => (h' h₀).2)⟩

end Damping.Spectral
