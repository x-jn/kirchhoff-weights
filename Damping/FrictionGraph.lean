module

public import Damping.StringDefs
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The string graph norm and the obstruction at the terminal time

The counting measure is taken over all natural slots, including the initial
zero slot. The graph norm controls the b = 1/4 energy. A path continuous in
this graph norm is locally bounded, which rules out continuation through a
positive blow-up time even if no strong time derivatives are assumed at the
terminal time.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Damping.Friction

open Damping.String Damping.Local

abbrev freq (n : ℕ) : ℝ := n

def graph (n : ℕ) (u v : ℝ) : ℝ :=
  ‖u‖ ^ 2 + density (freq n) u v

lemma graph_nonneg (n : ℕ) (u v : ℝ) : 0 ≤ graph n u v := by
  unfold graph density freq
  positivity

lemma density_nonneg (n : ℕ) (u v : ℝ) : 0 ≤ density (freq n) u v := by
  unfold density freq
  positivity

lemma graph_eq (n : ℕ) (u v : ℝ) :
    graph n u v = u ^ 2 + (1 + n : ℝ) * (((n : ℝ)*u)^2 + v ^ 2) := by
  simp only [graph, density, freq, smul_eq_mul, Real.norm_eq_abs, sq_abs]

lemma graph_sub_le (n : ℕ) (u v w z : ℝ) :
    graph n (u - w) (v - z) ≤ 2 * (graph n u v + graph n w z) := by
  have hs (x y : ℝ) : (x-y)^2 ≤ 2*(x^2 + y^2) := by
    linarith only [sq_nonneg (x+y)]
  simp only [graph_eq, mul_sub]
  have h := add_le_add (hs ((n : ℝ)*u) ((n : ℝ)*w)) (hs v z)
  linarith only [hs u w, mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 1+n by positivity)]

lemma graph_add_le (n : ℕ) (u v w z : ℝ) :
    graph n u v ≤ 2 * (graph n (u-w) (v-z) + graph n w z) := by
  have h := graph_sub_le n (u-w) (v-z) (-w) (-z)
  simpa only [sub_neg_eq_add, sub_add_cancel, graph_eq, mul_neg, neg_sq] using h

lemma graph_vel_le (n : ℕ) (k u v : ℝ) :
    graph n u (k*v) ≤ (1 + k^2) * graph n u v := by
  rw [graph_eq, graph_eq]
  have h₁ : 0 ≤ k^2 * u^2 := by positivity
  have h₂ : 0 ≤ (1 + n : ℝ) * (k^2 * ((n : ℝ) * u)^2 + v^2) := by positivity
  linarith only [h₁, h₂]

variable {u v w z : ℕ → ℝ}

lemma from_graph (h : Integrable (fun n => graph n (u n) (v n)) Measure.count) :
    InDomain Measure.count freq u v := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,
    (measurable_of_countable _).aestronglyMeasurable, ?_, ?_⟩
  · refine h.mono_nonneg (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun n => sq_nonneg _) (Eventually.of_forall fun n => ?_)
    exact le_add_of_nonneg_right (density_nonneg n _ _)
  · refine h.mono_nonneg (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun n => density_nonneg n _ _) (Eventually.of_forall fun n => ?_)
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma graph_integrable (h : InDomain Measure.count freq u v) :
    Integrable (fun n => graph n (u n) (v n)) Measure.count :=
  h.disp.add h.weighted

lemma graph_diff_integrable (h : InDomain Measure.count freq u v)
    (h' : InDomain Measure.count freq w z) :
    Integrable (fun n => graph n (u n - w n) (v n - z n)) Measure.count := by
  apply (((graph_integrable h).add (graph_integrable h')).const_mul 2).mono_nonneg
    (measurable_of_countable _).aestronglyMeasurable
  · exact Eventually.of_forall fun n => graph_nonneg n _ _
  · exact Eventually.of_forall fun n => graph_sub_le n _ _ _ _

lemma vel_domain (k : ℝ) (h : InDomain Measure.count freq u v) :
    InDomain Measure.count freq u (fun n => k * v n) := by
  apply from_graph
  apply ((graph_integrable h).const_mul (1+k^2)).mono_nonneg
    (measurable_of_countable _).aestronglyMeasurable
  · exact Eventually.of_forall fun n => graph_nonneg n _ _
  · exact Eventually.of_forall fun n => graph_vel_le n _ _ _

lemma graph_diff_vel_le (k : ℝ) (h : InDomain Measure.count freq u v)
    (h' : InDomain Measure.count freq w z) :
    (∫ n, graph n (u n - w n) (k * v n - k * z n) ∂Measure.count) ≤
      (1+k^2) * ∫ n, graph n (u n - w n) (v n - z n) ∂Measure.count := by
  rw [← integral_const_mul]
  apply integral_mono (graph_diff_integrable (vel_domain k h) (vel_domain k h'))
    ((graph_diff_integrable h h').const_mul _)
  intro n
  change graph n _ (k * v n - k * z n) ≤ _
  rw [← mul_sub]
  exact graph_vel_le n _ _ _

lemma term_quarter (u v : ℕ → ℝ) (n : ℕ) :
    higherTerm (1/4) u v n ≤ graph n (u n) (v n) := by
  rw [higherTerm, graph_eq, show (4:ℝ)*(1/4)=1 by norm_num, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (by positivity)).trans (le_add_of_nonneg_left (sq_nonneg _))

lemma quarter_integrable (h : InDomain Measure.count freq u v) :
    Integrable (higherTerm (1/4) u v) Measure.count := by
  refine (graph_integrable h).mono_nonneg (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun n => by unfold higherTerm; positivity)
    (Eventually.of_forall (term_quarter u v))

lemma quarter_bound (h : InDomain Measure.count freq u v)
    (h' : InDomain Measure.count freq w z) :
    HigherEnergy (1/4) u v ≤ 2 *
      ((∫ n, graph n (u n - w n) (v n - z n) ∂Measure.count) +
        ∫ n, graph n (w n) (z n) ∂Measure.count) := by
  have hq := quarter_integrable h
  have hsum : HigherEnergy (1/4) u v = ∫ n, higherTerm (1/4) u v n ∂Measure.count := by
    rw [integral_countable hq]
    simp [HigherEnergy, measureReal_def]
  have hd := graph_diff_integrable h h'
  have hw := graph_integrable h'
  rw [hsum, ← integral_add hd hw, ← integral_const_mul]
  apply integral_mono hq ((hd.add hw).const_mul 2)
  intro n
  exact (term_quarter u v n).trans (graph_add_le n _ _ _ _)

variable {m : ℝ → ℝ} {g : ℕ → ℝ} {T : ℝ} {J : Set ℝ}
  {u₀ v₀ : ℕ → ℝ} {U V W Z : ℝ → ℕ → ℝ}

/-- The point T must lie in the competing path's interval. The latter
need not be globally defined. -/
theorem cannot_match (hb : Blowup T U V) (hT : T ∈ J) (hI : Ico 0 T ⊆ J)
    (h : IsSolution Measure.count freq g m J 0 u₀ v₀ W Z)
    (he : ∀ t ∈ Ico 0 T, U t = W t ∧ V t = Z t) : False := by
  let M := ∫ n, graph n (W T n) (Z T n) ∂Measure.count
  have hlim := (hb.2 (1/4) (by norm_num)).2.eventually_gt_atTop (2*(1+M))
  have hsub : 𝓝[<] T ≤ 𝓝[J] T :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ico_mem_nhdsLT hb.1) hI))
  have hc := ((h.cont T hT).mono_left hsub).eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))
  have htime : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hb.1
  obtain ⟨t, ht, hgt, hlt⟩ := (htime.and (hlim.and hc)).exists
  obtain ⟨hu, hv⟩ := he t ht
  rw [hu, hv] at hgt
  have hle := quarter_bound (h.domain t (hI ht)) (h.domain T hT)
  change (∫ n, graph n (W t n - W T n) (Z t n - Z T n) ∂Measure.count) < 1 at hlt
  unfold M at hgt
  linarith only [hgt, hle, hlt]

end Damping.Friction
