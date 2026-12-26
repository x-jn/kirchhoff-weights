module

public import Kirchhoff.Gevrey.IdealTaylorMarks

@[expose] public section

/-!
# Two-point estimates on ideal active sections

A single Lipschitz bound and a single radius for each requested linearization
error work jointly at all visits and both limiting marked points.
-/

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace Kirchhoff.Gevrey

open Cascade Cascade.UniformInverse

/-- Estimates for a pair of inputs near one nominal center. -/
structure SectionEstimate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V → ℝ) (F : V → V) (A : V →L[ℝ] V) (z : V) (C r ε : ℝ) : Prop where
  time : ∀ {x y : V}, ‖x - z‖ ≤ r → ‖y - z‖ ≤ r →
    |T x - T y| ≤ C * ‖x - y‖
  map : ∀ {x y : V}, ‖x - z‖ ≤ r → ‖y - z‖ ≤ r →
    ‖F x - F y‖ ≤ C * ‖x - y‖
  strict : ∀ {x y : V}, ‖x - z‖ ≤ r → ‖y - z‖ ≤ r →
    ‖F x - F y - A (x - y)‖ ≤ ε * ‖x - y‖
  time_strict : ∀ {x y : V}, ‖x - z‖ ≤ r → ‖y - z‖ ≤ r →
    |T x - T y - fderiv ℝ T z (x - y)| ≤ ε * ‖x - y‖

namespace Pattern
variable {B : Box} {K : ℕ} (p : Pattern B K)

structure IdealTaylor (C r ε : ℝ) : Prop where
  profile : ∀ k i, SectionEstimate (p.idealTime k i) (p.familyMap k i)
    (p.jac k i) (p.x k i) C r ε
  left : ∀ k i, i < 0 → SectionEstimate (p.idealTime k i) (p.familyMap k i)
    (p.leftJac k) (p.z k) C r ε
  right : ∀ k i, 0 < i → SectionEstimate (p.idealTime k i) (p.familyMap k i)
    (p.rightJac k) (p.z' k) C r ε

end Pattern

namespace SectionEstimate

open ParameterBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem mono {T : V → ℝ} {F : V → V} {A : V →L[ℝ] V} {z : V} {C C' r r' ε ε' : ℝ}
    (h : SectionEstimate T F A z C r ε) (hC : C ≤ C') (hr : r' ≤ r) (he : ε ≤ ε') :
    SectionEstimate T F A z C' r' ε' :=
  ⟨fun hx hy => (h.time (hx.trans hr) (hy.trans hr)).trans
     (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
   fun hx hy => (h.map (hx.trans hr) (hy.trans hr)).trans
     (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
   fun hx hy => (h.strict (hx.trans hr) (hy.trans hr)).trans
     (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
   fun hx hy => (h.time_strict (hx.trans hr) (hy.trans hr)).trans
     (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

private theorem remainder {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : V → Y} {S : Set V} {C R r : ℝ}
    (hf : Bound S R C F) (hd : Bound S R C (fderiv ℝ F))
    (hc : 0 ≤ C) (hr : r ≤ R) {z x y : V} (hz : z ∈ S)
    (hx : ‖x - z‖ ≤ r) (hy : ‖y - z‖ ≤ r) :
    ‖F x - F y - fderiv ℝ F z (x-y)‖ ≤ C * r * ‖x - y‖ := by
  have sub : closedBall z r ⊆ cthickening R S :=
    (closedBall_subset_closedBall hr).trans (closedBall_subset_cthickening hz R)
  apply (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (hf.smooth x (sub hx)).differentiableAt one_ne_zero) _
    (mem_closedBall_iff_norm.mpr hy) (mem_closedBall_iff_norm.mpr hx)
  exact fun w hw => (hd.change w (sub hw) z (self_subset_cthickening S hz)).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw) hc)

theorem compact [ProperSpace V] {T : V → ℝ} {F : V → V} {S : Set V}
    (hS : IsCompact S) (ht : ∀ x ∈ S, ContDiffAt ℝ ∞ T x)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ F x) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z ∈ S, ∀ r ≤ R,
      SectionEstimate T F (fderiv ℝ F z) z C r (C * r) := by
  let G (x : V) := (T x, F x, fderiv ℝ T x, fderiv ℝ F x)
  have hg : ∀ x ∈ S, ContDiffAt ℝ ∞ G x := by
    intro x hx
    exact (ht x hx).prodMk ((hf x hx).prodMk
      (((ht x hx).fderiv_right (by simp)).prodMk ((hf x hx).fderiv_right (by simp))))
  obtain ⟨R,C,hR,hC,h⟩ := compact_bound hS hg
  refine ⟨C,R,hC,hR,?_⟩
  intro z hz r hr
  have near {u : V} (hu : ‖u-z‖ ≤ r) : u ∈ cthickening R S :=
    closedBall_subset_cthickening hz R (mem_closedBall_iff_norm.mpr (hu.trans hr))
  refine ⟨?_,fun hx hy => h.snd.fst.change _ (near hx) _ (near hy), ?_, ?_⟩
  · intro x y hx hy
    rw [← Real.norm_eq_abs]
    exact h.fst.change _ (near hx) _ (near hy)
  · intro x y hx hy
    exact remainder h.snd.fst h.snd.snd.snd hC.le hr hz hx hy
  · intro x y hx hy
    rw [← Real.norm_eq_abs]
    exact remainder h.fst h.snd.snd.fst hC.le hr hz hx hy

end SectionEstimate

namespace Pattern

open Cascade.EdgeSampling BoundedContinuousFunction

variable {B : Box} {K : ℕ} (p : Pattern B K)

private def centers (k : EdgeTypes.K p.p Bool) (j : Fin 3) : Set (Space (EdgeTypes.S k)) :=
  closure ((fun i => p.x k i) '' {i | Cut.tag i = j})

private theorem centers_compact (k : EdgeTypes.K p.p Bool) (j : Fin 3) :
    IsCompact (p.centers k j) := by
  refine (isCompact_closedBall (0 : Space (EdgeTypes.S k)) ‖p.x k‖).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_closedBall)
  rintro _ ⟨n,_,rfl⟩
  rw [mem_closedBall, dist_zero_right]
  exact norm_coe_le_norm (p.x k) n

private theorem centers_inside (k : EdgeTypes.K p.p Bool) (j : Fin 3) :
    ∀ q ∈ p.centers k j, (base B.β B.E B.a B.f B.g p.b k,q) ∈ (p.cuts k).source j := by
  let a := base B.β B.E B.a B.f B.g p.b k
  have hs : p.centers k j ⊆ Prod.mk a ⁻¹' Cut.visits a (p.x k) j := by
    refine closure_minimal ?_ (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
    rintro _ ⟨n,hn,rfl⟩
    exact subset_closure ⟨n,hn,rfl⟩
  exact fun q hq => (p.family.continued k).inside j (hs hq)

private theorem center_bounds (k : EdgeTypes.K p.p Bool) (j : Fin 3) :
    let a := base B.β B.E B.a B.f B.g p.b k
    let T (q : Space (EdgeTypes.S k)) := (p.cuts k).time j (a,q)
    let F (q : Space (EdgeTypes.S k)) := (p.cuts k).map j (a,q)
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z ∈ p.centers k j, ∀ r ≤ R,
      SectionEstimate T F (fderiv ℝ F z) z C r (C * r) := by
  apply SectionEstimate.compact (p.centers_compact k j)
  · intro q hq
    exact ((p.cuts k).smooth_time (j := j) (p.centers_inside k j q hq).1).comp q
      (contDiffAt_const.prodMk contDiffAt_id)
  · intro q hq
    exact ((p.cuts k).smooth_map (p.centers_inside k j q hq)).comp q
      (contDiffAt_const.prodMk contDiffAt_id)

theorem idealTaylor :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ p.IdealTaylor C r ε := by
  choose C R _ hR h using fun k j => p.center_bounds k j
  have large : ∀ᶠ c in atTop, ∀ k j, C k j ≤ c :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨c,hc,hc'⟩ := ((eventually_gt_atTop 0).and large).exists
  refine ⟨c,hc,?_⟩
  intro ε hε
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k j, r < R k j :=
    eventually_all.mpr fun k => eventually_all.mpr fun j =>
      (gt_mem_nhds (hR k j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr₁,hr₂⟩ := (eventually_mem_nhdsWithin.and
    (small.and ((gt_mem_nhds (div_pos hε hc)).filter_mono nhdsWithin_le_nhds))).exists
  have hp : 0 < r := hr
  have he (k j) : C k j * r ≤ ε :=
    (mul_le_mul_of_nonneg_right (hc' k j) hp.le).trans
      (by rw [mul_comm]; exact (le_div_iff₀ hc).mp (le_of_lt hr₂))
  refine ⟨r,hp,?_,?_,?_⟩
  · intro k i
    exact (h k (Cut.tag i) (p.x k i) (subset_closure ⟨i,rfl,rfl⟩)
      r (hr₁ _ _).le).mono (hc' _ _) le_rfl (he _ _)
  · intro k i hi
    have hz : p.z k ∈ p.centers k 0 := by
      apply mem_closure_of_tendsto (p.ideal_left_limit k)
      filter_upwards [eventually_lt_atBot (0 : ℤ)] with n hn
      exact ⟨n,Cut.tag_left hn,rfl⟩
    unfold idealTime familyMap maps Cut.F
    rw [Cut.tag_left hi]
    exact (h k 0 _ hz r (hr₁ _ _).le).mono (hc' _ _) le_rfl (he _ _)
  · intro k i hi
    have hz : p.z' k ∈ p.centers k 2 := by
      apply mem_closure_of_tendsto (p.ideal_right_limit k)
      filter_upwards [eventually_gt_atTop (0 : ℤ)] with n hn
      exact ⟨n,Cut.tag_right hn,rfl⟩
    unfold idealTime familyMap maps Cut.F
    rw [Cut.tag_right hi]
    exact (h k 2 _ hz r (hr₁ _ _).le).mono (hc' _ _) le_rfl (he _ _)

end Pattern
end Kirchhoff.Gevrey
