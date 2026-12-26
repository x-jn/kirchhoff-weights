module

public import Kirchhoff.Gevrey.OrbitLocalInput

@[expose] public section

/-!
# Uniform variation of nominal return times

The two inputs of adjacent steps can be near different reference points.
For a fixed section tag we use a single Lipschitz estimate on a closed
neighbourhood of the compact set of visits. This also covers the finitely
many returns near the flight.
-/

noncomputable section
namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Trial Filter Metric
open EdgeTypes (kind)
open Stationary (retained activeCost)

variable {B : Box} {K : ℕ} {p : Pattern B K}

private abbrev base (p : Pattern B K) :=
  EdgeSampling.base B.β B.E B.a B.f B.g p.b (σ := Bool)

private theorem clockBounds (p : Pattern B K) (k : EdgeTypes.K p.p Bool) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ j,
      ParameterBounds.Bound (Cut.visits (base p k) (p.x k) j) r L ((p.cuts k).time j) := by
  apply ParameterBounds.finite_bounds (Cut.compact_visits _ _)
  exact fun j _ hx => (p.cuts k).smooth_time ((p.family.continued k).inside j hx).1

private theorem retained_visit (o : Orbit p) (s : Node o.N o.w) {r : ℝ}
    (hr : Scale.eps o.J ≤ r) :
    let k := kind p.p p.tag s.1
    (base p k, retained o s) ∈ cthickening r
      (Cut.visits (base p k) (p.x k) (Cut.tag (Wiring.time s).val)) := by
  apply closedBall_subset_cthickening (Cut.mem_visits _ _ _) _
  rw [mem_closedBall_iff_norm]
  simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    max_eq_right (norm_nonneg _)] using (Stationary.retained_error o s).trans hr

theorem pair_tag {N : ℕ} {w : ℕ → ℕ} {s t u : Node N w} (hst : Step s t) (htu : Step t u)
    (h₁ : chart s = chart t) (h₂ : chart t = chart u) :
    Cut.tag (Wiring.time s).val = Cut.tag (Wiring.time t).val := by
  rw [Wiring.chart_time, Wiring.chart_time, Wiring.step_time hst, ← hst.1] at h₁
  rw [Wiring.chart_time, Wiring.chart_time, Wiring.step_time htu,
    Wiring.step_time hst, ← htu.1, ← hst.1] at h₂
  rw [Wiring.step_time hst]
  by_cases h : (Wiring.time s).val ≤ 0
  · have ht : (Wiring.time s).val + 1 < 0 := by split_ifs at h₁ h₂ <;> omega
    rw [Cut.tag_left ht, Cut.tag_left (by omega)]
  · rw [Cut.tag_right (show 0 < (Wiring.time s).val by omega), Cut.tag_right (by omega)]

theorem nominal_bound (p : Pattern B K) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ o in Orbit.large p, ∀ s t u : Node o.N o.w,
      Step s t → Step t u → chart s = chart t → chart t = chart u →
      |p.nominal o.x s - p.nominal o.x t| ≤ L * Stationary.activeCost o s t := by
  choose r C hr _ hb using clockBounds p
  have large : ∀ᶠ L in atTop, ∀ k, C k ≤ L :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨L,hL,hC⟩ := ((eventually_gt_atTop 0).and large).exists
  have small : ∀ᶠ o in Orbit.large p, ∀ k, Scale.eps o.J ≤ r k :=
    eventually_all.mpr fun k => (Orbit.tendsto_J p).eventually
      (Scale.eps_tendsto.eventually_le_const (hr k))
  refine ⟨L,hL,?_⟩
  filter_upwards [small] with o ho s t u hst htu hs ht
  have htag := pair_tag hst htu hs ht
  obtain ⟨e,i⟩ := s
  obtain ⟨e',j⟩ := t
  have he : e = e' := Fin.ext hst.1
  subst e'
  let k := kind p.p p.tag e
  let s : Node o.N o.w := ⟨e,i⟩
  let t : Node o.N o.w := ⟨e,j⟩
  have hx := retained_visit o s (ho k)
  have hy := retained_visit o t (ho k)
  change Cut.tag (Wiring.time s).val = Cut.tag (Wiring.time t).val at htag
  rw [htag] at hx
  have h := ((hb k _).mono le_rfl (hC k)).change _ hx _ hy
  have hd := Stationary.retained_change o (e := e) (i := i) (j := j) hs
  rw [norm_sub_rev] at hd
  change |(p.cuts k).time (Cut.tag (Wiring.time s).val) (base p k, retained o s) -
    (p.cuts k).time (Cut.tag (Wiring.time t).val) (base p k, retained o t)| ≤ _
  rw [htag, ← Real.norm_eq_abs]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hL.le
  change ‖(base p k, retained o s) - (base p k, retained o t)‖ ≤ _
  simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    max_eq_right (norm_nonneg _)] using hd

#print axioms nominal_bound

end Kirchhoff.Gevrey.PhysicalBand
