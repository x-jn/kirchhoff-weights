module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Extending a finite-dimensional flow using a bound on the orbit

This module proves a continuation principle by iterating Picard–Lindelöf
on uniform time windows. Only the endpoint of each such window needs to
satisfy the prescribed bound.
-/

noncomputable section

namespace Damping.Arcs

open Set Metric Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {u v : ℝ → E} {J : Set ℝ} {a b c : ℝ}

def Solves (F : E → E) (u : ℝ → E) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt u (F (u t)) J t

theorem Solves.restrict (h : Solves F u J) {K : Set ℝ} (hK : K ⊆ J) :
    Solves F u K :=
  fun t ht => (h t (hK ht)).mono hK

theorem Solves.congr (h : Solves F u J) (he : EqOn v u J) : Solves F v J := by
  intro t ht
  rw [he ht]
  exact (h t ht).congr_of_mem (fun _ h' => he h') ht

/-- Two solutions that coincide at a common endpoint give a single
differentiable solution, including at the joining time. -/
theorem Solves.glue (hu : Solves F u (Icc a b)) (hv : Solves F v (Icc b c))
    (hab : a ≤ b) (hbc : b ≤ c) (he : u b = v b) :
    ∃ w, w a = u a ∧ Solves F w (Icc a c) := by
  let w := fun t => if t ≤ b then u t else v t
  have hw₁ : EqOn w u (Icc a b) := fun _ ht => ite_eq_left ht.2
  have hw₂ : EqOn w v (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|l
    · subst t
      exact (ite_eq_left le_rfl).trans he
    · exact ite_eq_right l.not_ge
  have hl := hu.congr hw₁
  have hr := hv.congr hw₂
  refine ⟨w, hw₁ ⟨le_rfl,hab⟩, ?_⟩
  intro t ht
  rcases lt_trichotomy t b with h|h|h
  · refine (hl t ⟨ht.1,h.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with s hs hs' using ⟨hs.1, le_of_lt hs'⟩
  · subst t
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hl b ⟨hab,le_rfl⟩).union (hr b ⟨le_rfl,hbc⟩)
  · refine (hr t ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with s hs hs' using ⟨le_of_lt hs', hs.2⟩

theorem Solves.rightDeriv (hu : Solves F u (Icc a b)) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt u (F (u t)) (Ici t) t := by
  refine (hu t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with s hs hs' using ⟨ht.1.trans hs, le_of_lt hs'⟩

variable [FiniteDimensional ℝ E]

theorem Solves.unique (hu : Solves F u (Icc a b)) (hv : Solves F v (Icc a b))
    (hF : ContDiff ℝ 1 F) (he : u a = v a) : EqOn u v (Icc a b) := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hc' : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  obtain ⟨K, hK⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) (max R S)) (isCompact_closedBall _ _)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => closedBall (0:E) (max R S)) (K := K) (fun _ _ => hK)
    hc (fun _ ht => hu.rightDeriv ht) ?_ hc' (fun _ ht => hv.rightDeriv ht) ?_ he
  · intro t ht
    rw [mem_closedBall, dist_zero_right]
    exact (hR t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)
  · intro t ht
    rw [mem_closedBall, dist_zero_right]
    exact (hS t (Ico_subset_Icc_self ht)).trans (le_max_right _ _)

theorem uniform_interval (hF : ContDiff ℝ 1 F) (R : ℝ≥0) :
    ∃ δ > (0 : ℝ), ∀ a : ℝ, ∀ y : E, ‖y‖ ≤ R →
      ∃ v, v a = y ∧ Solves F v (Icc a (a + δ)) := by
  let S := R + 1
  have hc := isCompact_closedBall (0:E) (S : ℝ)
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:E) (S : ℝ)) hc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hF.continuous.continuousOn
  let L : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  let δ : ℝ := 1 / ((L : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hLδ : L * δ ≤ (1:ℝ) := by
    rw [show δ = 1 / ((L:ℝ)+1) by rfl, ← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro a y hy
  let t₀ : Icc a (a + δ) := ⟨a,le_rfl,le_add_of_nonneg_right hδ.le⟩
  have hpl : IsPicardLindelof (fun _ => F) t₀ 0 S R L K := by
    refine ⟨fun _ _ => hK, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro _ _ z hz
      exact (hM z hz).trans (le_max_left _ _)
    · change (L : ℝ) * max (a + δ - a) (a - a) ≤ (S : ℝ) - R
      rw [add_sub_cancel_left, sub_self, max_eq_left hδ.le]
      simpa [S] using hLδ
  have : y ∈ closedBall (0:E) R := by rwa [mem_closedBall, dist_zero_right]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt this

theorem exists_of_endpoint_bound (hF : ContDiff ℝ 1 F) (z : E) (R : ℝ≥0)
    (hbound : ∀ b : ℝ, 0 ≤ b → ∀ u : ℝ → E, u 0 = z → Solves F u (Icc 0 b) → ‖u b‖ ≤ R)
    (hz : ‖z‖ ≤ R) (T : ℝ) :
    ∃ u, u 0 = z ∧ Solves F u (Icc 0 T) := by
  obtain ⟨δ,hδ,hlocal⟩ := uniform_interval hF R
  have hn : ∀ n : ℕ, ∃ u, u 0 = z ∧ Solves F u (Icc 0 ((n:ℝ) * δ)) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨u,hu₀,hu⟩ := hlocal 0 z hz
      refine ⟨u,hu₀,hu.restrict (Icc_subset_Icc_right ?_)⟩
      simpa using hδ.le
    | succ n ih =>
      obtain ⟨u,hu₀,hu⟩ := ih
      have ha : 0 ≤ (n:ℝ) * δ := by positivity
      obtain ⟨v,hv₀,hv⟩ := hlocal ((n:ℝ) * δ) (u ((n:ℝ) * δ)) (hbound _ ha u hu₀ hu)
      obtain ⟨w,hw₀,hw⟩ := hu.glue hv ha (le_add_of_nonneg_right hδ.le) hv₀.symm
      refine ⟨w,hw₀.trans hu₀,?_⟩
      simpa only [Nat.cast_succ, add_mul, one_mul] using hw
  obtain ⟨n,hnT⟩ := exists_nat_gt (T / δ)
  obtain ⟨u,hu₀,hu⟩ := hn n
  exact ⟨u,hu₀,hu.restrict (Icc_subset_Icc_right ((div_lt_iff₀ hδ).1 hnT).le)⟩

end Damping.Arcs
