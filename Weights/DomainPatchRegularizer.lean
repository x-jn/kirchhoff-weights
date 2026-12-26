module

public import Weights.DomainPrimitive
public import Weights.DomainRegularizer
public import Weights.DomainNormalize
public import Weights.DomainChartReference

/-!
# A smooth regularizer on a normal coordinate patch
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} {A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}
  {ρ : Space d → ℝ} {a : Space d} {e : OpenPartialHomeomorph M (Space d)}
  {R : Radial G e.target a} (P : Patch R)

theorem regularizer [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    (hA : IsSelfAdjoint A) (hL : ExtendsExpression A e G b)
    (hg : ContDiffOn ℝ ∞ G e.target) (hb : ContDiffOn ℝ ∞ b e.target)
    (hs : ∀ z ∈ e.target, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (hp : ∀ z ∈ e.target, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫)
    (hc : ContinuousOn ρ e.target) (hpρ : ∀ y ∈ e.target, 0 < ρ y)
    (hν : (chartMeasure e ν).restrict e.target =
      (volume.restrict e.target).withDensity (fun y => ENNReal.ofReal (ρ y))) :
    Nonempty (Regularizer (chartMeasure e ν) P.U (WeakTower (chartMeasure e ν) e.target G b)) := by
  have ho := e.open_target
  have hi : P.U ⊆ e.target := P.U_subset.trans P.K_subset
  have hpos (W : Set (Space d)) (hw : IsOpen W) (hne : W.Nonempty) (hsub : W ⊆ P.U) :=
    chartMeasure_pos e ν W hw hne (hsub.trans hi)
  have hfin := (chartMeasure_compact_lt_top e ν P.compact_K P.K_subset).ne
  obtain ⟨F,hf,hn,hd,hsource⟩ := R.amplitude_zero hg hb hs
  choose H hH using fun k => P.leading_eval k hfin ho hg hb hs hp hf hsource
  obtain ⟨v,hv,hcut,hvs⟩ := weakTower_of_test hA hL hg hb P.referenceTest
  have ht k x hx := hH k v hv x hx (P.good_of_smooth ho hc hpρ hν hvs hx)
  have hvpos k x hx := P.avg_cut_pos ho hc hpρ hν hf hn hd hcut hx (ht k x hx)
  refine ⟨Regularizer.of_evaluations P.open_U hpos H v hvpos ?_⟩
  intro k u hu
  filter_upwards [P.good_ae ho hc hpρ hν u,
    P.avg_normalize_ae ho hc hpρ hν hf Domains.Radial.base hcut (u 0)] with x hx he h
  exact he h _ _ (hH k u hu x h (hx h)) (ht k x h) (hvpos k x h)

end Kirchhoff.Weights.Domains.Chart.Patch
