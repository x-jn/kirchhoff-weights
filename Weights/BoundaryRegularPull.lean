module

public import Weights.BoundaryRegularPlot
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Bounded pullback on restricted real L²

Domination of the pushforward suffices. The same construction gives the
restriction between nested open sets and composition by a diffeomorphism.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

variable {d : ℕ} {U Ω : Set (Space d)} {φ : Space d → Space d} {c : ℝ≥0∞}

namespace BoundaryJet

/-- Pullback by an ambient map, from Ω to U, characterized a.e. on U.
Only used for maps whose pushforward is dominated by a finite multiple
of restricted Lebesgue measure on Ω. -/
def pull (Ω U : Set (Space d)) (φ : Space d → Space d) : H Ω →L[ℝ] H U := by
  classical
  exact if h : ∃ R : H Ω →L[ℝ] H U, ∀ f, R f =ᵐ[μ U] f ∘ φ then h.choose else 0

def pullBound (c : ℝ≥0∞) := (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal

theorem norm_bound_of_pull_ae (hq : QuasiMeasurePreserving φ (μ U) (μ Ω))
    (hc : c ≠ ⊤) (hm : (μ U).map φ ≤ c • μ Ω)
    {f : H Ω} {v : H U} (hv : v =ᵐ[μ U] f ∘ φ) :
    ‖v‖ ≤ pullBound c * ‖f‖ := by
  have hF := (Lp.memLp f).of_measure_le_smul hc hm
  have h : eLpNorm v 2 (μ U) ≤ c ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 (μ Ω) := by
    rw [eLpNorm_congr_ae hv, ← eLpNorm_map_measure hF.aestronglyMeasurable
      hq.aemeasurable]
    exact (eLpNorm_mono_measure _ hm).trans (eLpNorm_smul_measure_le _ _ _ _)
  rw [Lp.norm_def, Lp.norm_def, pullBound, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc)
      (Lp.memLp f).eLpNorm_ne_top) h

theorem pull_ae (hq : QuasiMeasurePreserving φ (μ U) (μ Ω))
    (hc : c ≠ ⊤) (hm : (μ U).map φ ≤ c • μ Ω) (f : H Ω) :
    pull Ω U φ f =ᵐ[μ U] f ∘ φ := by
  have hF (g : H Ω) : MemLp (g ∘ φ) 2 (μ U) :=
    ((Lp.memLp g).of_measure_le_smul hc hm).comp_of_map hq.aemeasurable
  let V (g : H Ω) := (hF g).toLp (g ∘ φ)
  have hV (g : H Ω) : V g =ᵐ[μ U] g ∘ φ := (hF g).coeFn_toLp
  let L : H Ω →ₗ[ℝ] H U :=
    { toFun := V
      map_add' := by
        intro g h
        apply Lp.ext
        exact (hV (g+h)).trans <| (hq.ae_eq_comp (Lp.coeFn_add g h)).trans <|
          ((hV g).symm.add (hV h).symm).trans (Lp.coeFn_add _ _).symm
      map_smul' := by
        intro a g
        apply Lp.ext
        exact (hV (a • g)).trans <| (hq.ae_eq_comp (Lp.coeFn_smul a g)).trans <|
          ((hV g).symm.const_smul a).trans (Lp.coeFn_smul _ _).symm }
  have hL (g : H Ω) : ‖L g‖ ≤ pullBound c * ‖g‖ :=
    norm_bound_of_pull_ae hq hc hm (hV g)
  have hex : ∃ R : H Ω →L[ℝ] H U, ∀ g, R g =ᵐ[μ U] g ∘ φ :=
    ⟨L.mkContinuous (pullBound c) hL, hV⟩
  unfold pull
  rw [dite_eq_left hex]
  exact hex.choose_spec f

theorem norm_pull_le (hq : QuasiMeasurePreserving φ (μ U) (μ Ω))
    (hc : c ≠ ⊤) (hm : (μ U).map φ ≤ c • μ Ω) :
    ‖pull Ω U φ‖ ≤ pullBound c := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (fun f => ?_)
  exact norm_bound_of_pull_ae hq hc hm (pull_ae hq hc hm f)

theorem restrict_ae (h : U ⊆ Ω) (f : H Ω) :
    pull Ω U id f =ᵐ[μ U] f := by
  have hm : (μ U).map id ≤ μ Ω := by
    rw [Measure.map_id]
    exact Measure.restrict_mono h le_rfl
  have hq : QuasiMeasurePreserving id (μ U) (μ Ω) :=
    ⟨measurable_id.aemeasurable, Measure.absolutelyContinuous_of_le hm⟩
  exact pull_ae hq ENNReal.one_ne_top (by simpa using hm) f

end BoundaryJet

theorem L2Plot.restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {f : E → Space d → ℝ} (hf : L2Plot Ω P f) (h : U ⊆ Ω) :
    L2Plot U P f := by
  obtain ⟨F,hF,he⟩ := hf
  refine ⟨_, (BoundaryJet.pull Ω U id).contDiff.contDiffOn.comp hF (mapsTo_univ _ _),
    fun p hp => ?_⟩
  exact ((he p hp).filter_mono (ae_mono (Measure.restrict_mono h le_rfl))).trans
    (BoundaryJet.restrict_ae h (F p)).symm

end Kirchhoff.Weights.Domains
