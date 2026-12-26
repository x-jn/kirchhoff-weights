module

public import Damping.TerminalFamilySpectrum
public import Damping.TerminalFamilyEvolution

@[expose] public section

/-!
# Transport of the full equation with the original damping

The Borel extension is used only during the change of model. The
target evolution uses the original damping function, even when no
regularity away from the sine frequencies has been assumed.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.WaitFamily

open Set Filter

variable {a A θ : ℝ} {g : ℝ → ℝ} {V S H : ℝ → ℕ → ℝ}

theorem restriction_nonneg (hg : ∀ n, 0 ≤ g (freq n)) (x : ℝ) :
    0 ≤ sineRestriction g x := by
  by_cases e : x ∈ range freq
  · obtain ⟨n,rfl⟩ := e
    rw [sineRestriction_freq]
    exact hg n
  rw [sineRestriction,indicator_of_notMem e]

theorem restricted (w : WaitFamily a A θ g V S H) :
    WaitFamily a A θ (sineRestriction g) V S H := by
  refine ⟨w.toFamily,fun x _ => restriction_nonneg (fun n => w.nonneg _ (freq_pos _).le) x,
    w.positive,w.exponent,w.short,?_⟩
  filter_upwards [w.majorant] with R hr
  intro j x hx he
  refine (add_le_add le_rfl ?_).trans (hr j x hx he)
  by_cases e : x ∈ range freq
  · exact (indicator_of_mem e _).le
  rw [sineRestriction,indicator_of_notMem e]
  exact w.nonneg _ hx

theorem restriction_comp (g : ℝ → ℝ) : sineRestriction g ∘ freq = g ∘ freq :=
  funext (sineRestriction_freq g)

end Kirchhoff.Unified.Stage.WaitFamily

namespace Damping.Terminal

open Kirchhoff Kirchhoff.Unified.Stage.WaitFamily Damping.Local Damping.Spectral
open MeasureTheory Set Filter

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {F : Dirichlet.H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ} {g : ℝ → ℝ} {T : ℝ}
    {P Q : ℝ → Dirichlet.H}

theorem sine_transport (hF : Represents (Friction.powerOperator 1) F ξ)
    (hg : ∀ n, 0 ≤ g (freq n))
    (hs : SmoothEvolution (Friction.powerOperator 1) sineModel freq (g ∘ freq) T P Q) :
    SmoothEvolution (Friction.powerOperator 1) F ξ (g ∘ ξ) T P Q := by
  rw [← restriction_comp g] at hs
  have ht := hs.change_model hF (Friction.powerOperator_selfAdjoint 1) laplacian_nonnegative
    ((measurable_sineRestriction _).comp measurable_subtypeVal) (fun x _ => restriction_nonneg hg x)
  have he : Evolution F ξ (g ∘ ξ) (fun r => 1+r) (Ico 0 T) (P 0) (Q 0) P Q := by
    obtain ⟨h₀,hc,hd,hp,x,y,hxy,he⟩ := ht.solution
    exact ⟨h₀,hc,hd,hp,x,y,replace_modal_damping hF (sineRestriction_freq _) hxy
      ordConnected_Ico Ico_subset_Ici_self Powers.string_law.1.continuousOn,he⟩
  exact he.smooth_equations hF ht.powers.1 ht.powers.2

/-- Only the positive integer values matter even in the dual-norm graph
equation. No measurability of g is needed to recover a modal solution. -/
theorem graph_to_modal (hF : Represents (Friction.powerOperator 1) F ξ)
    (hg : ∀ n, 0 ≤ g (freq n)) {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J ⊆ Ici 0)
    {x y : ℝ → Y → ℝ} {p q : Dirichlet.H}
    (h : IsGraphSolution ν ξ (g ∘ ξ) (fun r => 1+r) J 0 (F p) (F q) x y) :
    ∃ u v, IsSolution ν ξ (g ∘ ξ) (fun r => 1+r) J 0 (F p) (F q) u v ∧
      ∀ t ∈ J, x t =ᵐ[ν] u t ∧ y t =ᵐ[ν] v t := by
  have hr := replace_graph_damping hF (fun n => (sineRestriction_freq g n).symm) h
  obtain ⟨u,v,hs,he⟩ := hr.spectral hJ hJ' hF.2.1 hF.1
    (fun _ => restriction_nonneg hg _) ((measurable_sineRestriction _).comp hF.1)
    Powers.string_law.1.continuousOn
  exact ⟨u,v,replace_modal_damping hF (sineRestriction_freq g) hs hJ hJ'
    Powers.string_law.1.continuousOn,he⟩

end Damping.Terminal
