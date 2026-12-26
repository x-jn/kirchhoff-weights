module

public import Weights.ClusterScaled
public import Unified.StageCalendar

@[expose] public section

/-!
# The actual schedule in the cluster comparison

The physical time unit is the reciprocal frequency. The stage weight
uses the larger ratio of the damping majorant to the frequency. No
bound on consecutive ratios of the long waits is used.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Damping.Waits (freq freq_pos clock_le_err cutoff middle nodeGen)
open Kirchhoff.Unified.Stage (Ready Schedule Allowed weight delta_pos total)
open Real Filter Finset
open scoped Topology

variable {a R α C B μ : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {k M N L l : ℕ}

/-- The reciprocal of the frequency of the current generation. -/
def timeUnit (a R : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (i : ℕ) : ℝ :=
  (freq R a (nodeGen S H p i))⁻¹

theorem stage_budget (hc : Ready a R α U S H k) (hp : Allowed S H L p)
    (hs : N ≤ middle S H p (M+1)) (hC : 1 ≤ C)
    (hT : C * (Unified.Stage.count L * total a R U H) ≤ 1) :
    Budget a C (timeUnit a R S H p) (weight a R α U S H p k M) (middle S H p M) N where
  growth := hc.growth
  size i _ := inv_nonneg.mpr (freq_pos hc.rpos hc.apos _).le
  pos i _ := hc.weight_pos ..
  small := by
    rw [cost, ← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)) hT
    refine le_trans ?_ (hc.sum_radius hp N)
    exact sum_le_sum fun i _ => clock_le_err hc.rpos hc.growth hc.one (nodeGen S H p i)
  compare i j hij hj := hc.local_compare hp hij (hj.trans hs)
  edge i _ hi := (clock_le_err hc.rpos hc.growth hc.one (nodeGen S H p i)).trans
    (Damping.Extension.radius_le_weight (r := Unified.Stage.radius a R U S H p)
      hi (delta_pos ..).le)

theorem recent_floor (hc : Ready a R α U S H k) (hα : α ≤ 1)
    (hl : M/4 ≤ l+k+2) (p : ℕ → ℕ) (n : ℕ) :
    exp (-((scale R a l)^2)/4) ≤ weight a R α U S H p k M n := by
  refine le_trans ?_ ((hc.recent hc.alpha hl).trans (hc.delta_le α p k M n))
  rw [cutoff, Real.rpow_def_of_pos (exp_pos _), log_exp, exp_le_exp]
  have hs : S l ≤ scale R a l := (hc.upper l).trans (hc.long_le hc.small l)
  have hs0 := zero_le_one.trans (hc.Sle l)
  have hs1 : 1 ≤ scale R a l := (hc.Sle l).trans hs
  nlinarith [mul_le_mul_of_nonneg_right hα hs0]

theorem eventually_budget {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Unified.Stage.Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hC : 1 ≤ C) (k L labels : ℕ) :
    ∀ᶠ R : ℝ in atTop, Ready a R α (𝒰 R) (𝒮 R) (ℋ R) k ∧ 14*C ≤ R ∧
      boxFactor a C labels R ≤ 1 ∧
      ∀ p, Allowed (𝒮 R) (ℋ R) L p → ∀ M N, N ≤ middle (𝒮 R) (ℋ R) p (M+1) →
        Budget a C (timeUnit a R (𝒮 R) (ℋ R) p)
          (weight a R α (𝒰 R) (𝒮 R) (ℋ R) p k M) (middle (𝒮 R) (ℋ R) p M) N := by
  have h0 : Tendsto (fun R => C * (Unified.Stage.count L * total a R (𝒰 R) (ℋ R)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (h.total_tendsto.const_mul (Unified.Stage.count L)).const_mul C
  filter_upwards [h.ready hα k, eventually_ge_atTop (14*C),
    (boxFactor_tendsto a C labels).eventually_le_const zero_lt_one,
    h0.eventually_le_const zero_lt_one] with R hr hR hb hT
  exact ⟨hr,hR,hb,fun _ hp _ _ hs => stage_budget hr hp hs hC hT⟩

/-- Both readings of the model at a middle are allowed. In the new
reading only sufficiently recent clusters can be omitted. -/
theorem stage_hbox {ι : Type*} [Fintype ι] {labels : Finset (ℕ × ι)}
    {σ : ℕ × ι → Param} {u : ℕ × ι → ℝ} {z w : ℕ × ι → Pair}
    {retained : ℕ → ℕ × ι → Bool} {D F : ℕ → ℝ} {c d : ℕ → ℝ → ℝ}
    (cut : ℕ) (hc : Ready a R α U S H k) (hp : Allowed S H L p)
    (hα : α ≤ 1) (hs : N ≤ middle S H p (M+1))
    (hB : 1 ≤ B) (hBC : 4 * B^2 * (1+B) ≤ C)
    (hμ : 0 < μ) (hμC : 2 * (1 - exp (-μ))⁻¹ ≤ C)
    (hC : 1 ≤ C) (hR : 14*C ≤ R)
    (hT : C * (Unified.Stage.count L * total a R U H) ≤ 1)
    (hsmall : boxFactor a C (Fintype.card ι) R ≤ 1)
    (h : Physical B N D c) (h' : Physical B N F d)
    (hu : ∀ j ∈ labels, 0 ≤ u j ∧ u j ≤ (freq R a j.1)^2)
    (hσ : ∀ j ∈ labels, ‖σ j‖ + 2 ≤ C * freq R a j.1)
    (hkept : ∀ i ≤ N, ∀ j ∈ labels, retained i j = true →
      ‖w j‖ ≤ C ∧ ‖z j - w j‖ ≤ C * weight a R α U S H p k M 0)
    (homit : ∀ i ≤ N, ∀ j ∈ labels, retained i j = false → M/4 ≤ j.1+k+2 ∧ ‖z j‖ ≤ C)
    (hstep : ∀ i < N, mass (h.regular (timeUnit a R S H p)) (h'.regular (timeUnit a R S H p))
      labels σ u z w (retained i) a R i ≤ weight a R α U S H p k M i →
      ∀ s ∈ Set.Icc 0 (min (D i) (F i)), |D i - F i| + |c i s - d i s| ≤
        B * (weight a R α U S H p k M i + profile μ (middle S H p M) cut i)) :
    ∀ s ≤ N, mass (h.regular (timeUnit a R S H p)) (h'.regular (timeUnit a R S H p))
      labels σ u z w (retained s) a R s ≤
        boxFactor a C (Fintype.card ι) R * weight a R α U S H p k M s := by
  refine packed_hbox cut (stage_budget hc hp hs hC hT) hB hBC hμ hμC hC hR hsmall
    h h' hu hσ hkept ?_ hstep
  intro i hi j hj hj'
  obtain ⟨hl, hz⟩ := homit i hi j hj hj'
  exact ⟨recent_floor hc hα hl p i,hz⟩

/-- Simultaneous estimate for all readings at a node. Taking J to be
Bool gives the incoming and outgoing readings at a middle. Both bounds
may be used together in comparing the next pair of flights. -/
theorem stage_hbox_readings {ι J : Type*} [Fintype ι] {labels : Finset (ℕ × ι)}
    {σ : ℕ × ι → Param} {u : ℕ × ι → ℝ} {z w : ℕ × ι → Pair}
    {retained : J → ℕ → ℕ × ι → Bool} {D F : ℕ → ℝ} {c d : ℕ → ℝ → ℝ}
    (cut : ℕ) (hc : Ready a R α U S H k) (hp : Allowed S H L p)
    (hα : α ≤ 1) (hs : N ≤ middle S H p (M+1))
    (hB : 1 ≤ B) (hBC : 4 * B^2 * (1+B) ≤ C)
    (hμ : 0 < μ) (hμC : 2 * (1 - exp (-μ))⁻¹ ≤ C)
    (hC : 1 ≤ C) (hR : 14*C ≤ R)
    (hT : C * (Unified.Stage.count L * total a R U H) ≤ 1)
    (hsmall : boxFactor a C (Fintype.card ι) R ≤ 1)
    (h : Physical B N D c) (h' : Physical B N F d)
    (hu : ∀ j ∈ labels, 0 ≤ u j ∧ u j ≤ (freq R a j.1)^2)
    (hσ : ∀ j ∈ labels, ‖σ j‖ + 2 ≤ C * freq R a j.1)
    (hkept : ∀ b, ∀ i ≤ N, ∀ j ∈ labels, retained b i j = true →
      ‖w j‖ ≤ C ∧ ‖z j - w j‖ ≤ C * weight a R α U S H p k M 0)
    (homit : ∀ b, ∀ i ≤ N, ∀ j ∈ labels, retained b i j = false → M/4 ≤ j.1+k+2 ∧ ‖z j‖ ≤ C)
    (hstep : ∀ i < N, (∀ b, mass (h.regular (timeUnit a R S H p)) (h'.regular (timeUnit a R S H p))
      labels σ u z w (retained b i) a R i ≤ weight a R α U S H p k M i) →
      ∀ s ∈ Set.Icc 0 (min (D i) (F i)), |D i - F i| + |c i s - d i s| ≤
        B * (weight a R α U S H p k M i + profile μ (middle S H p M) cut i)) :
    ∀ s ≤ N, ∀ b, mass (h.regular (timeUnit a R S H p)) (h'.regular (timeUnit a R S H p))
      labels σ u z w (retained b s) a R s ≤
        boxFactor a C (Fintype.card ι) R * weight a R α U S H p k M s := by
  let ρ := timeUnit a R S H p
  let f := profile μ (middle S H p M) cut
  have bd := stage_budget hc hp hs hC hT
  have ha := h.controls hB hBC bd.size
  have ha' := h'.controls hB hBC bd.size
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsN b
    refine hbox (e := f) bd hsN hC hR
      (fun _ _ => profile_nonneg ..) (fun _ _ hi => profile_before μ hi)
      ((profile_cost_uniform hμ _ _ _).trans hμC)
      (h.regular ρ) (h'.regular ρ)
      (fun i hi => ha i (hi.trans_le hsN)) (fun i hi => ha' i (hi.trans_le hsN))
      ?_ hu hσ (hkept b s hsN) ?_
    · intro i hi t ht
      have hiN := hi.trans_le hsN
      have hw := (bd.pos i hiN.le).le
      have hcomp := hstep i hiN (fun b' =>
        (ih i hi hiN.le b').trans (mul_le_of_le_one_left hw hsmall))
      refine (h.local_sub h' hB hBC hiN (bd.size i hiN)
        (add_nonneg hw (profile_nonneg ..)) hcomp t ht).trans ?_
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (le_mul_of_one_le_left hw hC) _)
        (mul_nonneg (zero_le_one.trans hC) (bd.size i hiN))
    intro j hj hj'
    obtain ⟨hl,hz⟩ := homit b s hsN j hj hj'
    exact ⟨recent_floor hc hα hl p s,hz⟩

end Kirchhoff.Weights.Cluster
