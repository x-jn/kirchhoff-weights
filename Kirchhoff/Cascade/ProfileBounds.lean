module

public import Kirchhoff.Cascade.WeightedProfiles

@[expose] public section

/-!
# Bounds on the unweighted derivatives along the ideal profiles

The two limiting marks give bounds outside a finite set of times.
A finite collection of profiles has a single bound, fixed before choosing
the waiting counts and truncation.
-/

noncomputable section

namespace Kirchhoff.Cascade.UniformInverse.Profile

open Filter Set

variable {J : Type*} [Fintype J] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : ℝ}

theorem AtMark.eventually_bounded {A : ℤ → V →L[ℝ] V} {E : Space J ≃L[ℝ] V}
    {l : Filter ℤ} (h : AtMark A E l μ) (hμ : 0 < μ) (hd : Tendsto distance l atTop) :
    ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C := by
  obtain ⟨F,p,_,_,_,_,_,hf,_,_,he,ha⟩ := h
  obtain ⟨M,hM⟩ := derivative_decay hμ hd hf he ha
  refine ⟨|M| + ‖fderiv ℝ F p‖, ?_⟩
  filter_upwards [hM, hd.eventually (eventually_ge_atTop 0)] with i hi hdist
  have hle : Real.exp (-μ * distance i) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hdist)
  apply (norm_le_norm_sub_add (A i) (fderiv ℝ F p)).trans
  refine add_le_add (hi.trans ?_) le_rfl
  exact (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_right (abs_nonneg _) hle)

theorem AtMark.bounded {A : ℤ → V →L[ℝ] V} {L R : Space J ≃L[ℝ] V}
    (hl : AtMark A L atBot μ) (hr : AtMark A R atTop μ) (hμ : 0 < μ) :
    ∃ C : ℝ, ∀ i, ‖A i‖ ≤ C := by
  obtain ⟨a,ha⟩ := hl.eventually_bounded hμ distance_left
  obtain ⟨b,hb⟩ := hr.eventually_bounded hμ distance_right
  obtain ⟨l,hl⟩ := eventually_atBot.mp ha
  obtain ⟨r,hr⟩ := eventually_atTop.mp hb
  obtain ⟨c,hc⟩ := ((finite_Icc l r).image (fun i => ‖A i‖)).bddAbove
  refine ⟨max a (max b c), fun i => ?_⟩
  rcases le_total i l with hi|hi
  · exact (hl _ hi).trans (le_max_left ..)
  rcases le_total r i with hi'|hi'
  · exact (hr _ hi').trans ((le_max_left ..).trans (le_max_right ..))
  exact (show ‖A i‖ ≤ c from hc ⟨i, ⟨hi,hi'⟩, rfl⟩).trans
    ((le_max_right ..).trans (le_max_right ..))

/-- A single derivative constant for every physical step on every profile. -/
theorem derivative_bound {K : Type*} [Finite K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {W : K → Type*} [∀ k, NormedAddCommGroup (W k)] [∀ k, NormedSpace ℝ (W k)]
    {A : ∀ k, ℤ → W k →L[ℝ] W k}
    {L R : ∀ k, Space (S k) ≃L[ℝ] W k}
    (hμ : 0 < μ) (hl : ∀ k, AtMark (A k) (L k) atBot μ)
    (hr : ∀ k, AtMark (A k) (R k) atTop μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k i, ‖A k i‖ ≤ C := by
  choose B hB using fun k => (hl k).bounded (hr k) hμ
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..),
    fun k i => (hB k i).trans ((hC (mem_range_self k)).trans (le_max_right ..))⟩

end Kirchhoff.Cascade.UniformInverse.Profile
