module

public import Damping.SpectralEquation
public import Damping.GlobalIndependent
public import Damping.GlueCover
public import Damping.PowersReductions

@[expose] public section

/-!
# Independence on a half-open time interval

Transport to a second spectral model is first performed on closed
subintervals. Uniqueness gives consistent modal representatives on a
countable exhaustion, so the null set for the equation is independent
of time. The physical curves and all their graph powers are unchanged.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Set Filter

variable {H Y Z : Type*} [NormedAddCommGroup H] [MeasurableSpace Y] [MeasurableSpace Z]
  {ν : Measure Y} {μ : Measure Z} {ω : Y → ℝ} {ξ : Z → ℝ}
  {γ m : ℝ → ℝ} {T : ℝ} {p q : H} {P Q : ℝ → H} [CompleteSpace H]

section
variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 H]
  {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ} {A : H →ₗ.[𝕜] H}

theorem Evolution.change_model_Ico (hs : Evolution U ω (γ ∘ ω) m (Ico 0 T) p q P Q)
    (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) (hg : ∀ r ≥ 0, 0 ≤ γ r)
    (hm : KirchhoffLaw m) :
    Evolution V ξ (γ ∘ ξ) m (Ico 0 T) p q P Q := by
  have eq : SameMeasures U ω V ξ := hU.scalarMeasure_eq hV hA hnn
  have hT : 0 < T := by
    obtain ⟨_,_,h,_⟩ := hs.modal
    exact h.start.2
  have closed (t : ℝ) (ht : t ∈ Ico 0 T) :
      Evolution V ξ (γ ∘ ξ) m (Icc 0 t) p q P Q := by
    let γ' (r : ℝ) := γ (max 0 r)
    have hm' : Measurable γ' :=
      hγ.comp (show Measurable (fun r : ℝ => (⟨max 0 r, mem_Ici.mpr (le_max_left _ _)⟩ : Ici (0 : ℝ))) from
        Measurable.subtype_mk (measurable_const.max measurable_id))
    have hu : γ' ∘ ω = γ ∘ ω := funext fun y => congrArg γ (max_eq_right (hU.2.1 y))
    have hv : γ' ∘ ξ = γ ∘ ξ := funext fun y => congrArg γ (max_eq_right (hV.2.1 y))
    rw [← hu] at hs
    rw [← hv]
    exact eq.evolution_window hU hV hm' hm.1.continuousOn hs ordConnected_Ico ht ht.1
  obtain ⟨hlip,b,hb,hbm⟩ := hm
  have uniq : Local.UniqueClosed μ ξ (γ ∘ ξ) m (V p) (V q) :=
    Local.uniqueClosed_of_equation _ _ hV.1 hV.2.1 (fun z => hg _ (hV.2.1 z)) hlip hb hbm
  obtain ⟨f,g,hfg⟩ := uniq.glue_Ico hT (by
    intro t ht
    obtain ⟨f,g,hfg,_⟩ := (closed t ht).modal
    exact ⟨f,g,hfg⟩)
  obtain ⟨X,W,hX,hW,hgraph⟩ := hs.graphs
  refine ⟨hs.initial,hs.cont,hs.derivative,⟨X,W,hX,hW,?_⟩,⟨f,g,hfg,?_⟩⟩
  · intro t ht
    exact ⟨eq.multiplies hU.1 hV.1 (measurable_id.pow_const (2 * (3/4 : ℝ))) (hgraph t ht).1,
      eq.multiplies hU.1 hV.1 (measurable_id.pow_const (2 * (1/4 : ℝ))) (hgraph t ht).2⟩
  · intro t ht
    obtain ⟨u,v,huv,hcoord⟩ := (closed t ht).modal
    have hc := uniq t u v f g huv
      (hfg.restrictTo (Icc_subset_Ico_right ht.2) (left_mem_Icc.mpr ht.1))
    have ht' := right_mem_Icc.mpr ht.1
    exact ⟨(hcoord t ht').1.trans (hc.mono fun _ hy => (hy t ht').1),
      (hcoord t ht').2.trans (hc.mono fun _ hy => (hy t ht').2)⟩
end

variable [InnerProductSpace ℝ H] {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
  {V : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {A : H →ₗ.[ℝ] H}

theorem SmoothPowers.change_model {J : Set ℝ} (hs : SmoothPowers U ω J P)
    (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) : SmoothPowers V ξ J P := by
  refine ⟨hs.1,?_⟩
  intro a ha
  obtain ⟨X,hX,hm⟩ := hs.2 a ha
  exact ⟨X,hX,fun t ht => (hU.multiplies_iff hV hA hnn
    (measurable_id.pow_const (2*a))).mp (hm t ht)⟩

theorem SmoothEvolution.change_model (hs : SmoothEvolution A U ω (γ ∘ ω) T P Q)
    (hV : Represents A V ξ) (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) (hg : ∀ r ≥ 0, 0 ≤ γ r) :
    SmoothEvolution A V ξ (γ ∘ ξ) T P Q := by
  have he := hs.solution.change_model_Ico hs.representation hV hA hnn hγ hg Powers.string_law
  exact he.smooth_equations hV (hs.powers.1.change_model hs.representation hV hA hnn)
    (hs.powers.2.change_model hs.representation hV hA hnn)

end Damping.Spectral
