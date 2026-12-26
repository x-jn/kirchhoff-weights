module

public import Weights.ChartConeBase
public import Weights.ChartBoundsMetric
public import Weights.ChartBoundsLog

/-!
# Smoothness on the full normal coordinate domain

Only the first coordinate needs a neighbourhood of ellipticity. Openness
of the coordinate domain provides it even if V itself is not open.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Radial

open Set Filter Function
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a : Space d} (R : Radial G V a)

/-- An order-k derivative is continuous across scale zero for every k < m. -/
theorem contDiffOn_scaled (hg : ContDiffOn ℝ ∞ G V)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u, u⟫)
    (θ : Domains.Radial.Profile) {k m : ℕ} (hk : k < m) :
    ContDiffOn ℝ k (scaled R.q θ m) (univ ×ˢ R.D) := by
  intro p h
  have hx := R.base_mem_nhds h.2
  obtain ⟨ε,c,_,hε,hc,_,hi,hl⟩ := metric_bounds hg hp hx
  have hL := R.smooth_log.contDiffAt (R.open_D.mem_nhds h.2)
  exact (contDiffAt_scaled_of_bounds (p := p) hg hL hε hc hi
    (fun x hx u => (hl x hx u).1) θ hk).contDiffWithinAt

/-- A smooth amplitude supported in the coordinate domain gives a
globally Cᵏ kernel. This permits integration over an ambient measure
without extending the coordinate logarithm smoothly across the boundary. -/
theorem contDiff_mul_scaled (hg : ContDiffOn ℝ ∞ G V)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u, u⟫)
    (θ : Domains.Radial.Profile) {k m : ℕ} (hk : k < m)
    {A : Space d × Space d → ℝ} (ha : ContDiffOn ℝ k A R.D)
    (hs : tsupport A ⊆ R.D) :
    ContDiff ℝ k (fun p : ℝ × Space d × Space d => A p.2 * scaled R.q θ m p) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hx : p.2 ∈ R.D
  · have hd : univ ×ˢ R.D ∈ 𝓝 p :=
      (isOpen_univ.prod R.open_D).mem_nhds ⟨mem_univ _,hx⟩
    have ht := (R.contDiffOn_scaled hg hp θ hk).contDiffAt hd
    exact ((ha.contDiffAt (R.open_D.mem_nhds hx)).comp p contDiffAt_snd).mul ht
  · have ho : (tsupport A)ᶜ ∈ 𝓝 p.2 :=
      (isClosed_tsupport A).isOpen_compl.mem_nhds (fun h => hx (hs h))
    have h₂ : ContinuousAt Prod.snd p := continuousAt_snd
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h₂.eventually ho] with q hq
    have hz : A q.2 = 0 := image_eq_zero_of_notMem_tsupport hq
    rw [hz, zero_mul]

end Kirchhoff.Weights.Domains.Chart.Radial
