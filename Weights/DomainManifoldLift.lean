module

public import Weights.DomainLocalSmooth

/-!
# Transfer of regularizing evaluations from a chart to the manifold
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} {A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}
  {e : OpenPartialHomeomorph M (Space d)} {U : Set (Space d)}

theorem ae_in_chart {P : Space d → Prop} (h : ∀ᵐ y ∂chartMeasure e ν, P y) :
    ∀ᵐ x ∂ν, x ∈ e.source → P (e x) :=
  ae_imp_of_ae_restrict (ae_of_ae_map (chart_aemeasurable e ν) h)

theorem ae_in_source {P : M → Prop} (h : ∀ᵐ x ∂ν, x ∈ e.source → P x) :
    ∀ᵐ y ∂chartMeasure e ν, P (e.symm y) := by
  have hh : ∀ᵐ x ∂(chartMeasure e ν).map e.symm, P x := by
    rw [map_symm_chartMeasure]
    exact (ae_restrict_iff' e.open_source.measurableSet).mpr h
  exact ae_of_ae_map (chart_symm_aemeasurable e ν) hh

theorem ae_chart_of_ae {f : M → ℝ} {u : Lp ℝ 2 ν} (h : f =ᵐ[ν] u)
    (e : OpenPartialHomeomorph M (Space d)) :
    ∀ᵐ y ∂chartMeasure e ν, y ∈ e.target → f (e.symm y) = restrictData e ν u y := by
  have hh := ae_in_source (e := e) (P := fun x => f x = u x)
    (h.mono fun _ hx _ => hx)
  filter_upwards [hh,restrictData_ae e ν u] with y hy hy' _
  exact hy.trans hy'.symm

variable [ChartedSpace (Space d) M]

omit [BorelSpace M] [MeasurableSpace M] in
theorem contMDiffOn_in_chart (he : ContMDiffOn 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) ∞ e e.source)
    {J : Set ℝ} {f : ℝ × Space d → ℝ} (hf : ContDiffOn ℝ ∞ f (J ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f (p.1,e p.2)) (J ×ˢ (e.source ∩ e ⁻¹' U)) := by
  let W := J ×ˢ (e.source ∩ e ⁻¹' U)
  have h₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => p.1) W := contMDiff_fst.contMDiffOn
  have h₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, Space d) ∞
      (fun p : ℝ × M => e p.2) W :=
    he.comp contMDiff_snd.contMDiffOn (fun _ h => h.2.1)
  exact hf.contMDiffOn.comp (h₁.prodMk_space h₂) (fun _ h => ⟨h.1,h.2.2⟩)

def LocalSmooth.ofChart (hA : IsSelfAdjoint A) (hL : ExtendsExpression A e G b)
    (he : ContMDiffOn 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) ∞ e e.source)
    (R : Regularizer (chartMeasure e ν) U (WeakTower (chartMeasure e ν) e.target G b)) :
    LocalSmooth d A (e.source ∩ e ⁻¹' U) where
  value u x := R.value (fun j => restrictData e ν (u j)) (e x)
  ae := by
    intro u hu
    have h₁ := R.ae _ (weakTower_of_graph hA hL u hu)
    filter_upwards [ae_in_chart h₁,ae_in_chart (restrictData_ae e ν (u 0))] with x hx hy h
    exact (hx h.1 h.2).trans ((hy h.1).trans (congrArg (⇑(u 0)) (e.left_inv h.1)))
  smooth := by
    intro J u hu hs
    exact contMDiffOn_in_chart he (R.smooth (J := J)
      (fun j t => restrictData e ν (u j t))
      (fun t ht => weakTower_of_graph hA hL (fun j => u j t) (hu t ht))
      (fun j => (restrictData e ν).contDiff.fun_comp_contDiffOn (hs j)))
  deriv := by
    intro J t u v hu x
    exact R.deriv (J := J) (t := t)
      (u := fun j s => restrictData e ν (u j s))
      (v := fun j => restrictData e ν (v j))
      (fun j => (restrictData e ν).hasFDerivAt.comp_hasDerivWithinAt t (hu j)) (e x)

end Kirchhoff.Weights.Domains.Chart
