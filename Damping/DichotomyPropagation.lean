module

public import Damping.CyclicIntrinsic
public import Damping.GlobalGraphLift
public import Damping.ModalPropagation
public import Damping.DiniApply

@[expose] public section

/-!
# Propagation of the intrinsic data moments

A single positive gain works throughout the forward interval and for
all initial weights. In the undamped case the same argument preserves
the full exponent, including any attained finite radius.
-/

open Set MeasureTheory

namespace Damping.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {γ φ m : ℝ → ℝ}
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ}
  {J : Set ℝ} {P Q : ℝ → H}

/-- Intrinsic form of the modal estimates, with no lower bound on the
frequencies or on the damping. -/
theorem Evolution.propagate_intrinsic_moments (hs : Evolution U ω (γ ∘ ω) m J p q P Q)
    (hU : Represents A U ω) (hA : IsSelfAdjoint A) (h : Nonnegative A)
    (hγ : RegularDamping γ) (hm : KirchhoffLaw m)
    (hJ : J.OrdConnected) (hp : J ⊆ Ici 0) :
    ∃ k > (0 : ℝ), ∀ ψ : ℝ → ℝ, MonotoneOn ψ (Ici 1) →
      Dini.spectralMoment (intrinsicMeasure hA h p) 3 ψ +
        Dini.spectralMoment (intrinsicMeasure hA h q) 1 ψ < ⊤ →
      ∀ t ∈ J,
        Dini.spectralMoment (intrinsicMeasure hA h (P t)) 3 (fun x => ψ x + k * γ x * t) +
          Dini.spectralMoment (intrinsicMeasure hA h (Q t)) 1 (fun x => ψ x + k * γ x * t) < ⊤ := by
  obtain ⟨u, v, huv, hcoord⟩ := hs.modal
  obtain ⟨hg, hg0, θ, hθ, hq⟩ := hγ
  obtain ⟨hlip, μ, hμ, hμm⟩ := hm
  have hb := Dini.damping_linear_bound hg hg0 hθ hq
  obtain ⟨k, hk, hprop⟩ := Modal.weighted_propagation huv hJ hp hU.2.1 hU.1
    (fun y => hg0 _ (hU.2.1 y)) (Dini.measurable_damping hg hU.1 hU.2.1)
    (add_nonneg zero_le_one (hg0 1 zero_le_one)) (fun y => hb _ (hU.2.1 y))
    hlip hμ hμm
  refine ⟨k, hk, ?_⟩
  intro ψ hψ hdata t ht
  have ht0 : 0 ≤ t := hp ht
  have hψ' : MonotoneOn (fun x => ψ x + k * γ x * t) (Ici 1) := by
    intro x hx y hy hxy
    have hg' := hg.mono (Ici_subset_Ici.mpr zero_le_one)
    exact add_le_add (hψ hx hy hxy)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg' hx hy hxy) hk.le) ht0)
  have hi := (hU.hasData_iff_intrinsicMeasure hA h hψ p q).mpr hdata
  obtain ⟨C, _, hC⟩ := hprop t ht
  have ht' := (hC ψ hψ hi t ⟨ht0, le_rfl⟩).1
  apply (hU.hasData_iff_intrinsicMeasure hA h hψ' (P t) (Q t)).mp
  refine Integrable.congr ht' ?_
  filter_upwards [ae_restrict_of_ae (hcoord t ht).1, ae_restrict_of_ae (hcoord t ht).2]
    with y hy hz
  simp only [Modal.weightedMoment, Function.comp_apply, hy, hz]

end Damping.Spectral
