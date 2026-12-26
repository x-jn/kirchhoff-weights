module

public import Damping.SpectralFamily
public import Damping.SpectralGraphContinuity
public import Damping.GlobalGraphLift
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Genuine solutions from continuous window profiles

Only the time derivative of a single scalar profile is needed. The
countable disjoint sum has a common set of representatives for the
modal equations, and four continuous Hilbert curves control the
graph distance. The coefficient is evaluated on the full strain.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Filter Set
open scoped Topology

theorem modal_amplitude {J : Set ℝ} {a r d : ℝ} {c c' f v : ℝ → ℝ}
    (h : Local.IsModal J a r d c (f a) (v a) f v) (hc : EqOn c c' J) (k : ℝ) :
    Local.IsModal J a r d c' (f a * k) (v a * k)
      (fun t => f t * k) (fun t => v t * k) := by
  refine ⟨rfl,rfl,fun t ht => (h.du t ht).mul_const k,fun t ht => ?_⟩
  rw [← hc ht]
  convert (h.dv t ht).mul_const k using 1
  simp only [smul_eq_mul]
  ring

namespace Windows
variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {S : Windows ι U ω}
  {J : Set ℝ} {γ m c : ℝ → ℝ} {u v : ℝ → S.Profile}

/-- Modal equations in scalar frequency coordinates on each window. -/
def Solves (S : Windows ι U ω) (J : Set ℝ) (γ c : ℝ → ℝ)
    (u v : ℝ → S.Profile) : Prop :=
  ∀ i, ∀ z : ↥(S.cell i), Local.IsModal J 0 z.val (γ z.val) c
    (u 0 i z) (v 0 i z) (fun t => u t i z) (fun t => v t i z)

variable [Countable ι]

theorem Solves.modes (h : S.Solves J γ c u v) {c' : ℝ → ℝ} (hc : EqOn c c' J) :
    ∀ᵐ y ∂ν, Local.IsModal J 0 (ω y) ((γ ∘ ω) y) c'
      (S.coord (u 0) y) (S.coord (v 0) y)
      (fun t => S.coord (u t) y) (fun t => S.coord (v t) y) := by
  refine stitch_isModal ω S.disjoint (u := fun i t => S.value (u t) i)
    (v := fun i t => S.value (v t) i) ?_
  intro i
  filter_upwards with y hy
  simp only [value, projIcc_of_mem (S.ordered i) hy]
  exact modal_amplitude (a := 0) (f := fun t => u t i ⟨ω y,hy⟩)
    (v := fun t => v t i ⟨ω y,hy⟩) (h i ⟨ω y,hy⟩) hc (U (S.g i) y)

variable [CompleteSpace H]

theorem Rapid.coord_power (h : S.Rapid J u) {q t : ℝ} (hq : 0 ≤ q) (ht : t ∈ J) :
    ⇑(U (S.powerTotal q (u t))) =ᵐ[ν] fun y =>
      Local.Graph.factor q (ω y) (S.coord (u t) y) := by
  filter_upwards [h.multiplies hq ht, S.coe_total (h.summable ht)] with y hy hz
  rw [hy,hz]
  rfl

theorem Rapid.strain (h : S.Rapid J u) {t : ℝ} (ht : t ∈ J) :
    Local.strain ν ω (S.coord (u t)) = ‖S.powerTotal (1/2) (u t)‖^2 := by
  rw [← U.norm_map, sq_norm_l2]
  apply integral_congr_ae
  filter_upwards [h.coord_power (q := 1/2) (by norm_num) ht] with y hy
  rw [hy, Local.Graph.factor, show (2:ℝ) * (1/2) = 1 by norm_num, Real.rpow_one,
    Real.norm_eq_abs, sq_abs]

/-- The same formula in every window gives a genuine spectral solution.
In particular, the exceptional set for the differential equations does
not vary with the time variable. -/
theorem Solves.isSolution (hs : S.Solves J γ c u v) (h0 : 0 ∈ J)
    (hw : ∀ y, 0 ≤ ω y) (hu : S.Rapid J u) (hv : S.Rapid J v)
    (hc : EqOn c (fun t => m (‖S.powerTotal (1/2) (u t)‖^2)) J) :
    Local.IsSolution ν ω (γ ∘ ω) m J 0 (S.coord (u 0)) (S.coord (v 0))
      (fun t => S.coord (u t)) (fun t => S.coord (v t)) := by
  have h3 : 0 ≤ (3/4 : ℝ) := by norm_num
  have h1 : 0 ≤ (1/4 : ℝ) := by norm_num
  refine ⟨h0,fun t ht => Spectral.domain_of_coordinates S.meas hw
    (S.coe_total (hu.summable ht)) (S.coe_total (hv.summable ht))
    (hu.coord_power h3 ht) (hv.coord_power h1 ht),?_,hs.modes ?_⟩
  · exact Spectral.graph_tendsto_of_coordinates hw hu.continuous hv.continuous
      (hu.power_continuous h3) (hv.power_continuous h1)
      (fun _ ht => S.coe_total (hu.summable ht)) (fun _ ht => S.coe_total (hv.summable ht))
      (fun _ ht => hu.coord_power h3 ht) (fun _ ht => hv.coord_power h1 ht)
  · intro t ht
    exact (hc ht).trans (congrArg m (hu.strain ht).symm)

theorem Solves.evolution (hs : S.Solves J γ c u v) (h0 : 0 ∈ J)
    (hJ : J.OrdConnected) (hw : ∀ y, 0 ≤ ω y) (hu : S.Rapid J u) (hv : S.Rapid J v)
    (hc : EqOn c (fun t => m (‖S.powerTotal (1/2) (u t)‖^2)) J) :
    Spectral.Evolution U ω (γ ∘ ω) m J (S.total (u 0)) (S.total (v 0))
      (fun t => S.total (u t)) (fun t => S.total (v t)) := by
  have hsol := hs.isSolution h0 hw hu hv hc
  refine ⟨⟨rfl,rfl⟩, ⟨hu.continuous,hv.continuous⟩, ?_, ?_, ?_⟩
  · obtain ⟨F,G,hFG,-,-,hder⟩ := hsol.displacement_derivative hJ hw S.meas
    let L := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have he (s : ℝ) (hs' : s ∈ J) : S.total (u s) = L (F s) := by
      apply U.injective
      change U (S.total (u s)) = U (U.symm (F s))
      rw [U.apply_symm_apply]
      exact Lp.ext ((S.coe_total (hu.summable hs')).trans (hFG s hs').1.symm)
    intro t ht
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (hder t ht)
    refine (hd.congr_of_mem he ht).congr_deriv ?_
    apply U.injective
    change U (U.symm (G t)) = U (S.total (v t))
    rw [U.apply_symm_apply]
    exact Lp.ext ((hFG t ht).2.trans (S.coe_total (hv.summable ht)).symm)
  · have h3 : 0 ≤ (3/4 : ℝ) := by norm_num
    have h1 : 0 ≤ (1/4 : ℝ) := by norm_num
    exact ⟨_,_,hu.power_continuous h3,hv.power_continuous h1,fun _ ht =>
      ⟨hu.multiplies h3 ht,hv.multiplies h1 ht⟩⟩
  · refine ⟨fun t => S.coord (u t),fun t => S.coord (v t),?_,fun _ ht =>
      ⟨S.coe_total (hu.summable ht),S.coe_total (hv.summable ht)⟩⟩
    refine ⟨hsol.start,hsol.domain,hsol.cont,?_⟩
    filter_upwards [hsol.modes,S.coe_total (hu.summable h0),S.coe_total (hv.summable h0)]
      with y hy h1 h2
    rw [h1,h2]
    exact hy

end Windows
end Damping.Clusters
