module

public import Weights.ClusterOscillator
public import Weights.ClusterProfile

@[expose] public section

/-!
# Estimates in the scaled time of a Kirchhoff arc

The two scalar coefficients need be compared only at equal times up
to the shorter of the two durations. A time Lipschitz estimate on
each arc handles the discrepancy in the stopping times. All required
bounds on the coefficients are stated before normalization.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Real Finset

variable {a R μ B C : ℝ} {W ρ D F Δ : ℕ → ℝ}
  {c d : ℕ → ℝ → ℝ} {start N i : ℕ}

theorem scaled_compare {D F G : ℝ} {c d : ℝ → ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hc : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, |c s - c t| ≤ B * |s-t|)
    (hd : ∀ s ∈ Icc 0 F, ∀ t ∈ Icc 0 F, |d s - d t| ≤ B * |s-t|)
    (hcomp : ∀ s ∈ Icc 0 (min D F), |D-F| + |c s - d s| ≤ G)
    (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    |D-F| + |c (D*t) - d (F*t)| ≤ (1+B) * G := by
  have hu := scaled_mem hD (Ico_subset_Icc_self ht)
  have hv := scaled_mem hF (Ico_subset_Icc_self ht)
  have ht' : |D*t - F*t| ≤ G := by
    rw [← sub_mul, abs_mul, abs_of_nonneg ht.1]
    refine (mul_le_of_le_one_right (abs_nonneg _) ht.2.le).trans ?_
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (hcomp 0 ⟨le_rfl, le_min hD hF⟩)
  have hmul := mul_le_mul_of_nonneg_left ht' hB
  rcases le_total (D*t) (F*t) with h|h
  · have h' := h.trans hv.2
    have h1 := hcomp (D*t) ⟨hu.1, le_min hu.2 h'⟩
    have h2 := hd _ ⟨hu.1,h'⟩ _ hv
    linarith [abs_sub_le (c (D*t)) (d (D*t)) (d (F*t))]
  · have h' := h.trans hu.2
    have h1 := hcomp (F*t) ⟨hv.1, le_min h' hv.2⟩
    have h2 := hc _ hu _ ⟨hv.1,h'⟩
    linarith [abs_sub_le (c (D*t)) (c (F*t)) (d (F*t))]

/-- Bounds on scalar arcs through the chosen finite horizon. Only
continuity and nonnegative durations are used beyond the horizon,
where one may extend both sequences by zero. -/
structure Physical (B : ℝ) (N : ℕ) (D : ℕ → ℝ) (c : ℕ → ℝ → ℝ) : Prop where
  duration : ∀ i, 0 ≤ D i
  cont : ∀ i, ContinuousOn (c i) (Icc 0 (D i))
  length : ∀ i < N, D i ≤ B
  bound : ∀ i < N, ∀ s ∈ Icc 0 (D i), |c i s| ≤ B
  time : ∀ i < N, ∀ s ∈ Icc 0 (D i), ∀ t ∈ Icc 0 (D i), |c i s - c i t| ≤ B * |s-t|

theorem Physical.regular (h : Physical B N D c) (ρ : ℕ → ℝ) :
    Regular (packed ρ D c) :=
  packed_regular ρ h.duration h.cont

theorem Physical.controls (h : Physical B N D c) (hB : 1 ≤ B)
    (hBC : 4 * B^2 * (1+B) ≤ C) (hρ : ∀ i < N, 0 ≤ ρ i) :
    Controls N (packed ρ D c) (fun i => C * ρ i) := by
  have hle : 2 * B^2 ≤ C := by
    refine le_trans ?_ hBC
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (sq_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (zero_le_one.trans hB)))
  intro i hi t ht
  exact (packed_controls hB hρ (fun j hj => ⟨h.duration j, h.length j hj⟩) h.bound i hi t ht).trans
    (mul_le_mul_of_nonneg_right hle (hρ i hi))

theorem Physical.local_sub {δ : ℝ} (h : Physical B N D c) (h' : Physical B N F d)
    (hB : 1 ≤ B) (hBC : 4 * B^2 * (1+B) ≤ C) (hi : i < N) (hρ : 0 ≤ ρ i)
    (hδ : 0 ≤ δ) (hcomp : ∀ s ∈ Icc 0 (min (D i) (F i)),
      |D i - F i| + |c i s - d i s| ≤ B * δ) :
    ∀ t ∈ Ico (0:ℝ) 1, ‖(packed ρ D c - packed ρ F d) i t‖ ≤ C * ρ i * δ := by
  intro t ht
  have hd := scaled_compare (zero_le_one.trans hB) (h.duration i) (h'.duration i)
    (h.time i hi) (h'.time i hi) hcomp
  refine (packed_local (ρ := ρ) (c := c) (d := d) (D := D) (F := F)
    hB hρ ⟨h.duration i,h.length i hi⟩ (h'.duration i) (h'.bound i hi) hd t ht).trans ?_
  calc
    _ = 4 * B^2 * (1+B) * ρ i * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hρ) hδ

theorem packed_hdiff {σ : Param} {r : ℝ} {z w : Pair}
    (hB : 1 ≤ B) (hBC : 4 * B^2 * (1+B) ≤ C) (hC : 1 ≤ C)
    (hρ : ∀ i < N, 0 ≤ ρ i) (hT : cost N (fun i => C * ρ i) ≤ 1)
    (h : Physical B N D c) (h' : Physical B N F d) (hΔ : ∀ i < N, 0 ≤ Δ i)
    (hcomp : ∀ i < N, ∀ s ∈ Icc 0 (min (D i) (F i)),
      |D i - F i| + |c i s - d i s| ≤ B * Δ i)
    (hr : 14*C ≤ r) (hσ : ‖σ‖ + 2 ≤ C * r) (hw : ‖w‖ ≤ C) :
    ‖deviations (h.regular ρ) σ r z N - deviations (h'.regular ρ) σ r w N‖ ≤
      tolerance r * (‖z-w‖ + ∑ i ∈ range N, ρ i * Δ i) :=
  hdiff_sup (h.regular _) (h'.regular _) (h.controls hB hBC hρ)
    (h'.controls hB hBC hρ) ρ Δ
    (fun i hi => h.local_sub h' hB hBC hi (hρ i hi) (hΔ i hi) (hcomp i hi))
    hρ hΔ hT hC hr hσ hw

/-- Equation hbox for physical oscillator histories. The local
comparison has the profile of a single flight between two waits.
At a node it is needed only under the unenhanced mass bound. -/
theorem packed_hbox {ι : Type*} [Fintype ι] {S : Finset (ℕ × ι)}
    {σ : ℕ × ι → Param} {u : ℕ × ι → ℝ} {z w : ℕ × ι → Pair}
    {retained : ℕ → ℕ × ι → Bool}
    (cut : ℕ) (hc : Budget a C ρ W start N)
    (hB : 1 ≤ B) (hBC : 4 * B^2 * (1+B) ≤ C)
    (hμ : 0 < μ) (hμC : 2 * (1 - exp (-μ))⁻¹ ≤ C)
    (hC : 1 ≤ C) (hR : 14*C ≤ R)
    (hsmall : boxFactor a C (Fintype.card ι) R ≤ 1)
    (h : Physical B N D c) (h' : Physical B N F d)
    (hu : ∀ j ∈ S, 0 ≤ u j ∧ u j ≤ (scale R a j.1)^2)
    (hσ : ∀ j ∈ S, ‖σ j‖ + 2 ≤ C * scale R a j.1)
    (hkept : ∀ i ≤ N, ∀ j ∈ S, retained i j = true →
      ‖w j‖ ≤ C ∧ ‖z j - w j‖ ≤ C * W 0)
    (homit : ∀ i ≤ N, ∀ j ∈ S, retained i j = false →
      exp (-((scale R a j.1)^2)/4) ≤ W i ∧ ‖z j‖ ≤ C)
    (hstep : ∀ i < N, mass (h.regular ρ) (h'.regular ρ)
      S σ u z w (retained i) a R i ≤ W i →
      ∀ s ∈ Icc 0 (min (D i) (F i)), |D i - F i| + |c i s - d i s| ≤
        B * (W i + profile μ start cut i)) :
    ∀ s ≤ N, mass (h.regular ρ) (h'.regular ρ) S σ u z w (retained s) a R s ≤
      boxFactor a C (Fintype.card ι) R * W s := by
  refine hbox_induction (e := profile μ start cut) hc hC hR hsmall
    (fun _ _ => profile_nonneg ..) (fun _ _ hi => profile_before μ hi)
    ((profile_cost_uniform hμ _ _ _).trans hμC)
    (h.regular _) (h'.regular _) (h.controls hB hBC hc.size) (h'.controls hB hBC hc.size)
    hu hσ hkept homit ?_
  intro i hi hm t ht
  have hw := (hc.pos _ hi.le).le
  refine (h.local_sub h' hB hBC hi (hc.size i hi) (add_nonneg hw (profile_nonneg ..))
    (hstep i hi hm) t ht).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (le_mul_of_one_le_left hw hC) _)
    (mul_nonneg (zero_le_one.trans hC) (hc.size i hi))

end Kirchhoff.Weights.Cluster
