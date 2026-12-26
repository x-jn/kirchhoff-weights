module

public import Unified.ForecastCompact
public import Weights.FactorsCompatible

@[expose] public section

/-!
# One common parameter and factor neighborhood

The four patches are chosen before any period or band width. The
admissible small parameter is uniform over the entire patch, including
the section with a moving energy.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference (MovingMarks)
open Weights.Coupled (Data₂)
open Filter Metric Set
open scoped Topology ContDiff

variable {β E a f g r : ℝ} {B : Fin 4 → Return} {V : Set Key}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}

def vertex (a f g : ℝ) (j : Fin 4) := key a false (Profile.nominal a f g j)

def point (a f g : ℝ) (j : Fin 4) (u : (ℝ × ℝ) × Profile.Quad) : Data₂ :=
  (u.1,(key a false (Profile.template a f g j u.2)).2)

def region (a f g β E r : ℝ) (j : Fin 4) : Set Data₂ :=
  point a f g j '' closedBall ((β,E),(1:Profile.Quad)) r

theorem continuous_point (a f g : ℝ) (j : Fin 4) : Continuous (point a f g j) :=
  continuous_fst.prodMk (((continuous_key a false).comp
    ((Profile.continuous_template a f g j).comp continuous_snd)).snd)

def Patches (m : MovingMarks β E B V y T) (a f g r : ℝ) : Prop :=
  ∀ j, Patch m (vertex a f g j) (region a f g β E r j)

theorem neighborhoods (m : MovingMarks β E B V y T) (hβ : 0 < β)
    (hV : ∀ j, vertex a f g j ∈ V) :
    ∃ r : ℝ, 0 < r ∧ Patches m a f g r := by
  let c := ((β,E),(1:Profile.Quad))
  have hall : ∀ᶠ u in 𝓝 c, ∀ j : Fin 4,
      let k := vertex a f g j
      let p := point a f g j u
      0 < p.1.1 ∧ ContDiffAt ℝ ∞ (m.state k) p ∧ ContDiffAt ℝ ∞ (m.period k) p ∧
      Weights.CutReference.MarkAt (B k.1) p (m.state k p) (m.period k p) := by
    apply eventually_all.mpr
    intro j
    have hpos : ∀ᶠ u in 𝓝 c, 0 < u.1.1 :=
      continuous_fst.fst.continuousAt.eventually (lt_mem_nhds hβ)
    have hc : Tendsto (point a f g j) (𝓝 c) (𝓝 ((β,E),(vertex a f g j).2)) :=
      (continuous_point a f g j).continuousAt
    exact hpos.and (hc.eventually (m.local_return _ (hV j)))
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp hall
  refine ⟨r,hr,fun j => ?_⟩
  refine ⟨(isCompact_closedBall c r).image (continuous_point a f g j),?_,?_,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (h hu j).1
  · rintro _ ⟨u,hu,rfl⟩
    exact (h hu j).2.1
  · rintro _ ⟨u,hu,rfl⟩
    exact (h hu j).2.2.1
  · rintro _ ⟨u,hu,rfl⟩
    exact (h hu j).2.2.2

theorem Patches.shrink (h : Patches m a f g r) {s : ℝ} (hs : s ≤ r) :
    Patches m a f g s := by
  intro j
  have hsub : region a f g β E s j ⊆ region a f g β E r j :=
    image_mono (closedBall_subset_closedBall hs)
  exact ⟨(isCompact_closedBall ..).image (continuous_point a f g j),
    fun p hp => (h j).positive p (hsub hp),fun p hp => (h j).state p (hsub hp),
    fun p hp => (h j).period p (hsub hp),fun p hp => (h j).mark p (hsub hp)⟩

end Kirchhoff.Unified.Forecast.Native
