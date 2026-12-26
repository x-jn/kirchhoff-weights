module

public import Weights.InverseKernel

@[expose] public section

/-!
# Marked profiles with a separate temporal margin

The exponential rate μ governs approach to the mark as well as a
lower bound on the spectral gap. Conjugating the external variables
by exp (−α d) leaves room for any bound exp θ on consecutive temporal
quotients with α + θ < μ. In particular θ = α = μ / 4 is allowed.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Cascade.UniformInverse.Profile Filter
open scoped Topology

variable {J : Type*} [Fintype J] {μ α θ : ℝ}
    {A : ℤ → Operator J} {D : Operator J}

theorem near_diagonal {u s : J → ℝ} {d : ℝ} (hμ : 0 ≤ μ) (hg : Gap μ u s)
    (hd : ‖D - diagonal u s‖ ≤ d) : Near D (Real.exp (-μ)) d := by
  intro z j
  have he := ((D - diagonal u s).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  obtain ⟨h₁,h₂⟩ := coord_le ((D - diagonal u s) z) j
  have hs : |(D z j).2 - s j * (z j).2| ≤ d * ‖z‖ := h₂.trans he
  have hu : |(D z j).1 - u j * (z j).1| ≤ d * ‖z‖ := h₁.trans he
  obtain ⟨hu',hs'⟩ := hg j
  constructor
  · have h := (abs_sub_abs_le_abs_sub _ _).trans hs
    rw [abs_mul] at h
    linarith [mul_le_mul_of_nonneg_right hs' (abs_nonneg (z j).2)]
  · rw [abs_sub_comm] at hu
    have h := (abs_sub_abs_le_abs_sub _ _).trans hu
    have hq : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hμ)
    have hq' : 1 ≤ Real.exp (-μ) * |u j| := by
      rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_one]
      exact hu'
    calc
      _ ≤ Real.exp (-μ) * |u j| * |(z j).1| :=
        le_mul_of_one_le_left (abs_nonneg _) hq'
      _ = Real.exp (-μ) * |u j * (z j).1| := by rw [abs_mul, mul_assoc]
      _ ≤ Real.exp (-μ) * (|(D z j).1| + d * ‖z‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_of_le_one_left
          ((abs_nonneg _).trans hs) hq)

theorem tail_near {l : Filter ℤ} (ht : Tail A l μ) (hμ : 0 < μ)
    (hd : Tendsto distance l atTop) {d : ℝ} (hd' : 0 < d) :
    ∀ᶠ i in l, Near (A i) (Real.exp (-μ)) d := by
  obtain ⟨u,s,C,hg,hA⟩ := ht
  have hlim : Tendsto (fun i => C * Real.exp (-μ * distance i)) l (𝓝 0) := by
    have h₀ : Tendsto (fun i => Real.exp (-μ * distance i)) l (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hd.const_mul_atTop_of_neg (neg_neg_of_pos hμ))
    simpa using h₀.const_mul C
  filter_upwards [hA,hlim.eventually (ge_mem_nhds hd')] with i hi hi'
  exact near_diagonal hμ.le hg (hi.trans hi')

theorem hyperbolic_of_tails (hθ : 0 ≤ θ) (hμ : θ < μ) (hk : TrivialKernel A)
    (hl : Tail A atBot μ) (hr : Tail A atTop μ) : Hyperbolic A (Real.exp θ) := by
  have hpos := hθ.trans_lt hμ
  refine ⟨hk,Real.exp (-μ),(Real.exp_pos _).le,?_,?_⟩
  · rw [← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  intro d hd
  obtain ⟨l,hl'⟩ := eventually_atBot.mp (tail_near hl hpos distance_left hd)
  obtain ⟨r,hr'⟩ := eventually_atTop.mp (tail_near hr hpos distance_right hd)
  refine ⟨max l.natAbs r.natAbs,?_⟩
  rintro i (hi|hi)
  · exact hl' i (by omega)
  · exact hr' i (by omega)

/-- Record the remaining quantitative margin, not just a qualitative split. -/
theorem external_tail {l : Filter ℤ} {b : ℝ} (ext : J → Bool)
    (ha : 0 ≤ α) (hb : |b| ≤ 1) (ht : Tail A l μ)
    (hstep : ∀ᶠ i in l, distance (i+1) = distance i + b) :
    Tail (conjugate A (scale α ext)) l (μ-α) := by
  obtain ⟨u,s,C,hgap,hA⟩ := ht
  refine ⟨_,_, C * Real.exp α, hgap.scaled ha ext hb, ?_⟩
  filter_upwards [hstep,hA] with i hi hi'
  exact weighted_error ha ext hi hb hi'

theorem external_profile (ha : 0 ≤ α) (hθ : 0 ≤ θ) (hμ : α + θ < μ)
    (ext : J → Bool) (hk : TrivialKernel A)
    (hl : Tail A atBot μ) (hr : Tail A atTop μ) :
    Hyperbolic (conjugate A (scale α ext)) (Real.exp θ) := by
  refine hyperbolic_of_tails hθ (by linarith : θ < μ-α)
    (hk.conjugate _ ⟨1, fun i x => by simpa using scale_bound ha ext i x⟩)
    (external_tail ext ha (b := -1) (by norm_num) hl ?_)
    (external_tail ext ha (b := 1) (by norm_num) hr ?_)
  · filter_upwards [eventually_lt_atBot (0:ℤ)] with i hi
    simpa only [sub_eq_add_neg] using distance_left_step i hi
  · exact (eventually_gt_atTop (0:ℤ)).mono distance_right_step

section Marked

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℤ → V →L[ℝ] V} {L R : Space J ≃L[ℝ] V}

/-- Only the bounded physical kernel, smooth marked returns, exponential
approach and the spectral gap are required. -/
theorem marked_profile (ha : 0 ≤ α) (hθ : 0 ≤ θ) (hμ : α + θ < μ)
    (ext : J → Bool) (hk : TrivialKernel F)
    (hl : AtMark F L atBot μ) (hr : AtMark F R atTop μ) :
    Hyperbolic (conjugate F (weightedFrame α ext L R)) (Real.exp θ) := by
  rw [combined]
  have hpos := (add_nonneg ha hθ).trans_lt hμ
  refine external_profile ha hθ hμ ext (hk.conjugate _ (frames_bounded L R))
    (hl.tail hpos distance_left ?_) (hr.tail hpos distance_right ?_)
  · filter_upwards [eventually_lt_atBot (0:ℤ)] with i hi
    simp [frames,hi.le,show i+1 ≤ 0 by omega]
  · filter_upwards [eventually_gt_atTop (0:ℤ)] with i hi
    simp [frames,hi.not_ge,show ¬i+1 ≤ 0 by omega]

theorem marked_quarter (hμ : 0 < μ) (ext : J → Bool)
    (hk : TrivialKernel F) (hl : AtMark F L atBot μ) (hr : AtMark F R atTop μ) :
    Hyperbolic (conjugate F (weightedFrame (μ/4) ext L R)) (Real.exp (μ/4)) :=
  marked_profile (by positivity) (by positivity) (by linarith) ext hk hl hr

end Marked

end Kirchhoff.Weights.Inverse
