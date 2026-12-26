module

public import Damping.DecayGap
public import Damping.DecayInvisible
public import Damping.GlobalIndependent
public import Damping.GlobalGraph
public import Damping.Spectral

@[expose] public section

/-!
# Operator gaps in arbitrary spectral representations

An arbitrary measure space in a multiplication representation need not
be semifinite. A gap in the operator spectrum makes every L² vector
vanish below the gap. This suffices to choose a pointwise gapped
frequency without altering the graph of the given operator.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν}
    {A : H →ₗ.[𝕜] H} {ω : Y → ℝ} {p q : H} {m γ : ℝ → ℝ} {P Q : ℝ → H}

theorem Represents.zero_below_one (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    (hnn : Nonnegative A) (hgap : ResolventBelowOne A) (x : H) :
    ∀ᵐ y ∂ν, ω y < 1 → U x y = 0 := by
  obtain ⟨s,μ,hμ,V,ξ,hV⟩ := exists_representation hA hnn
  let _ : ∀ i, IsFiniteMeasure (μ i) := hμ
  let f : ℝ → ℝ := (Ici 1).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Ici
  have hm : Multiplies V (f ∘ ξ) x x := by
    filter_upwards [hV.gap hgap] with y hy
    simp [f,hy]
  have hm' := (hV.multiplies_iff hU hA hnn hf).mp hm
  filter_upwards [hm'] with y hy
  intro h
  simpa [f,h.not_ge] using hy

theorem Represents.raise (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    (hnn : Nonnegative A) (hgap : ResolventBelowOne A) :
    Represents A U (raised ω) := by
  refine ⟨measurable_const.max hU.1,
    fun y => zero_le_one.trans (le_max_left _ _),?_⟩
  intro x z
  rw [hU.2.2]
  refine eventually_congr ?_
  filter_upwards [hU.zero_below_one hA hnn hgap x] with y hy
  rcases le_or_gt 1 (ω y) with h|h
  · simp [raised,max_eq_right h]
  · simp [hy h]

theorem ModalEstimate.restore (hd : ModalEstimate U (raised ω) (γ ∘ raised ω) m p q P Q)
    (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    (hnn : Nonnegative A) (hgap : ResolventBelowOne A) :
    ModalEstimate U ω (γ ∘ ω) m p q P Q := by
  obtain ⟨u,v,hs,hcoord,hdec⟩ := hd
  obtain ⟨hs',hd'⟩ := hdec.restore hs (by
    filter_upwards [hU.zero_below_one hA hnn hgap p,
      hU.zero_below_one hA hnn hgap q] with y hp hq
    exact fun hy => ⟨hp hy,hq hy⟩)
  exact ⟨u,v,hs',hcoord,hd'⟩

omit [CompleteSpace H] in
theorem ModalEstimate.congr_on {R S : ℝ → H}
    (hd : ModalEstimate U ω (γ ∘ ω) m p q P Q)
    (hP : ∀ t ≥ 0, R t = P t) (hQ : ∀ t ≥ 0, S t = Q t) :
    ModalEstimate U ω (γ ∘ ω) m p q R S := by
  obtain ⟨u,v,hs,hcoord,hdec⟩ := hd
  refine ⟨u,v,hs,?_,hdec⟩
  intro t ht
  rw [hP t ht,hQ t ht]
  exact hcoord t ht

end Damping.Spectral
