module

public import Damping.SpectralCommonOutcome
public import Damping.LocalConverse
public import Weights.DomainWindow

@[expose] public section

/-!
# The equation and all spectral null sets of the common solution

The strain and damping curves appearing in the energy identity are
also the two graph images used in the strong equation. The equality
of joint spectral supports is stated for every Borel set.
-/

noncomputable section
namespace Damping.Spectral.CommonOutcome

open MeasureTheory Set Filter
open Kirchhoff.Weights
open scoped InnerProductSpace ContDiff Topology

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {hA : IsSelfAdjoint A} {hn : Nonnegative A}
    {T ε : ℝ} {P Q L D : ℝ → H}

variable (h : CommonOutcome hA hn γ φ ε T P Q L D)
include h

theorem equation :
    ∃ R Z : ℝ → H, ContDiffOn ℝ ∞ R (Ico 0 T) ∧ ContDiffOn ℝ ∞ Z (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t ∧
        HasDerivWithinAt Q (Z t) (Ico 0 T) t ∧ (P t,R t) ∈ A.graph ∧
        Z t + (2:ℝ) • D t + (1 + ‖L t‖^2) • R t = 0 := by
  obtain ⟨_,_,_,_,he,_⟩ := h.model
  obtain ⟨X,_,hX,hg,_⟩ := he.equations
  obtain ⟨R,D',Z,hR,_,hZ,hb⟩ := hg.acceleration
  refine ⟨R,Z,hR,hZ,fun t ht => ?_⟩
  obtain ⟨hgr,hD',hd,heq⟩ := hb t ht
  obtain ⟨hL,hD⟩ := h.multipliers he.representation ht
  refine ⟨hg.derivative t ht,hd,hgr,?_⟩
  rw [hL.unique (hX t ht),hD.unique hD']
  exact heq

theorem same_null_sets {B : Set ℝ} (hB : MeasurableSet B) {t : ℝ} (ht : t ∈ Ico 0 T) :
    let μ := frequencyMeasure hA (nonnegative_iff.mp hn)
    ((μ (P t) + μ (Q t)) B = 0) ↔ ((μ (P 0) + μ (Q 0)) B = 0) := by
  intro μ
  have hh := h.support_iff hB.compl ht
  dsimp only at hh
  have eq (x : H) :
      frequencyProjection hA (nonnegative_iff.mp hn) hB.compl x = x ↔ μ x B = 0 := by
    rw [frequencyProjection_fixed_iff,ae_iff]
    simp [μ]
  rw [eq,eq,eq,eq] at hh
  simpa using hh

variable {Y : Type v} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ}

/-- The obstruction holds at the natural graph regularity, for any
representatives of the data in any scalar spectral model. -/
theorem no_graph_extension (hU : Represents A U ξ) (hγ : RegularDamping γ)
    {J : Set ℝ} (hJ : J.OrdConnected) (hj : J ⊆ Ici 0) (hT : T ∈ J)
    {f g : Y → ℝ} (hf : ⇑(U (P 0)) =ᵐ[ν] f) (hg : ⇑(U (Q 0)) =ᵐ[ν] g) :
    ¬ ∃ x v, Local.IsGraphSolution ν ξ (γ ∘ ξ) (fun s => 1+s) J 0 f g x v := by
  rintro ⟨x,v,hs⟩
  obtain ⟨_,_,_,_,_,_,hnx⟩ := h.in_model hU hγ
  obtain ⟨u,w,hw,_⟩ := hs.spectral hJ hj hU.2.1 hU.1 (fun y => hγ.2.1 _ (hU.2.1 y))
    (Dini.measurable_damping hγ.1 hU.1 hU.2.1) (continuous_const.add continuous_id).continuousOn
  exact hnx J hJ hT f g hf hg ⟨u,w,hw⟩

end Damping.Spectral.CommonOutcome
