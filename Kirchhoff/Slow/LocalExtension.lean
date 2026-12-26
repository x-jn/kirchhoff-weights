module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Extension of section maps near the compact set of reference hits

A smooth scalar cutoff equals one on a neighborhood of the prescribed compact
set and vanishes on a neighborhood of every point outside the smooth domain.
This gives global functions for substitution on bounded sequence spaces without
requiring control of the return near the boundary of its original chart.
-/

noncomputable section

namespace Kirchhoff.Slow

open Set Filter
open scoped Topology ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth cutoff with two neighborhood guarantees. -/
theorem exists_smooth_cutoff {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1) ∧ (∀ x ∉ U, ∀ᶠ y in 𝓝 x, χ y = 0) := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨fun _ => 0, contDiff_const, by simp [h], fun _ _ => Eventually.of_forall fun _ => rfl⟩
  obtain ⟨g, hgu, hg, hg01⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h hg.continuous.continuousOn
  have hc : 0 < g z := by
    have hne : g z ≠ 0 := show z ∈ Function.support g by rw [hgu]; exact hKU hz
    exact lt_of_le_of_ne (hg01 (mem_range_self z)).1 hne.symm
  let w := fun y => 3 * g y / g z - 1
  have hw : ContDiff ℝ ∞ w := by
    unfold w
    fun_prop
  refine ⟨Real.smoothTransition ∘ w, Real.smoothTransition.contDiff.comp hw, ?_, ?_⟩
  · intro x hx
    have hp : 1 < w x := by
      unfold w
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hc]
      linarith [show g z ≤ g x from hmin hx]
    filter_upwards [hw.continuous.continuousAt.tendsto.eventually (lt_mem_nhds hp)] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  · intro x hx
    have hzero : g x = 0 := by
      by_contra hne
      exact hx (hgu ▸ (show x ∈ Function.support g from hne))
    have hn : w x < 0 := by simp [w, hzero]
    filter_upwards [hw.continuous.continuousAt.tendsto.eventually (gt_mem_nhds hn)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)

/-- The extension agrees with the map as a germ at each reference point.
In particular all derivatives at those points are preserved. -/
theorem exists_contDiff_extension {K U : Set X} {f : X → E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : X → E, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
  obtain ⟨χ,hχ,h₁,h₀⟩ := exists_smooth_cutoff hK hU hKU
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [h₀ x hx] with y hy
      simp [hy]
  · intro x hx
    filter_upwards [h₁ x hx] with y hy
    simp [hy]

/-- Local smoothness in an open neighborhood is sufficient for a single
point. The original function need not be continuous away from that neighborhood. -/
theorem exists_contDiff_local_extension {x : X} {f : X → E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : X → E, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨U, hU, hopen, hx⟩ := mem_nhds_iff.mp hf
  obtain ⟨g, hg, he⟩ := exists_contDiff_extension (f := f) isCompact_singleton hopen
    (singleton_subset_iff.mpr hx) (fun y hy => (hU hy).contDiffWithinAt)
  exact ⟨g, hg, he x (mem_singleton _)⟩

end Kirchhoff.Slow
