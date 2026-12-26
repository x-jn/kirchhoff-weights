module

public import Damping.GluePaste
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Countable gluing on a half-open or unbounded interval

The exceptional set is chosen using only countably many trajectories.
The closed pieces can be unordered. At each time one piece extends strictly
to its right, which suffices for the derivative and graph-continuity clauses.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {b : ℕ → ℝ}

private theorem cover_near (hJ : J ⊆ Ici 0) {t B : ℝ} (ht : t < B) :
    Icc 0 B ∈ 𝓝[J] t :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio B, Iio_mem_nhds ht, fun _ h => ⟨hJ h.2, le_of_lt h.1⟩⟩

theorem IsSolution.of_countable_cover (hJ : J ⊆ Ici 0) (h₀ : 0 ∈ J)
    (hcover : ∀ t ∈ J, ∃ n : ℕ, t < b n)
    (h : ∀ n, IsSolution ν ω g m (Icc 0 (b n)) 0 u₀ v₀ u v) :
    IsSolution ν ω g m J 0 u₀ v₀ u v := by
  refine ⟨h₀, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨n, hn⟩ := hcover t ht
    exact (h n).domain t ⟨hJ ht, hn.le⟩
  · intro t ht
    obtain ⟨n, hn⟩ := hcover t ht
    exact ((h n).cont t ⟨hJ ht, hn.le⟩).mono_left
      (nhdsWithin_le_of_mem (cover_near hJ hn))
  · filter_upwards [ae_all_iff.mpr fun n => (h n).modes] with y hy
    refine ⟨(hy 0).initialU, (hy 0).initialV, ?_, ?_⟩
    · intro t ht
      obtain ⟨n, hn⟩ := hcover t ht
      exact ((hy n).du t ⟨hJ ht, hn.le⟩).mono_of_mem_nhdsWithin (cover_near hJ hn)
    · intro t ht
      obtain ⟨n, hn⟩ := hcover t ht
      exact ((hy n).dv t ⟨hJ ht, hn.le⟩).mono_of_mem_nhdsWithin (cover_near hJ hn)

/-- Pairwise compatibility on the overlaps of a countable family of closed solutions. -/
theorem UniqueClosed.compatible (hu : UniqueClosed ν ω g m u₀ v₀)
    {U V : ℕ → ℝ → Y → E}
    (h : ∀ n, IsSolution ν ω g m (Icc 0 (b n)) 0 u₀ v₀ (U n) (V n)) :
    ∀ᵐ y ∂ν, ∀ i j, ∀ t ∈ Icc 0 (min (b i) (b j)),
      U i t y = U j t y ∧ V i t y = V j t y := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  have h0 : (0 : ℝ) ∈ Icc 0 (min (b i) (b j)) :=
    ⟨le_rfl, le_min (h i).start.2 (h j).start.2⟩
  exact hu _ _ _ _ _ ((h i).restrictTo (Icc_subset_Icc le_rfl (min_le_left _ _)) h0)
    ((h j).restrictTo (Icc_subset_Icc le_rfl (min_le_right _ _)) h0)

/-- Glue a countable cofinal collection of closed solutions. Agreement is
proved outside one fixed null set before any time-dependent selection is made. -/
theorem UniqueClosed.glue_cover (hu : UniqueClosed ν ω g m u₀ v₀)
    (hJ : J ⊆ Ici 0) (h₀ : 0 ∈ J)
    (hsub : ∀ n, Icc 0 (b n) ⊆ J) (hcover : ∀ t ∈ J, ∃ n : ℕ, t < b n)
    (h : ∀ n, ∃ u v, IsSolution ν ω g m (Icc 0 (b n)) 0 u₀ v₀ u v) :
    ∃ u v, IsSolution ν ω g m J 0 u₀ v₀ u v := by
  classical
  choose U V hsol using h
  let N : ℝ → ℕ := fun t => if ht : t ∈ J then (hcover t ht).choose else 0
  have hN : ∀ t ∈ J, t < b (N t) := by
    intro t ht
    simpa only [N, dite_eq_left ht] using (hcover t ht).choose_spec
  refine ⟨fun t => U (N t) t, fun t => V (N t) t,
    IsSolution.of_countable_cover hJ h₀ hcover ?_⟩
  intro i
  apply (hsol i).congr_modes
  filter_upwards [hu.compatible hsol] with y hy t ht
  exact hy i (N t) t ⟨ht.1, le_min ht.2 (hN t (hsub i ht)).le⟩

/-- Closed solutions up to every finite horizon yield a global solution. -/
theorem UniqueClosed.glue_Ici (hu : UniqueClosed ν ω g m u₀ v₀)
    (h : ∀ b : ℝ, 0 ≤ b → ∃ u v, IsSolution ν ω g m (Icc 0 b) 0 u₀ v₀ u v) :
    ∃ u v, IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v := by
  exact hu.glue_cover (b := fun n => n) Subset.rfl (mem_Ici.mpr le_rfl)
    (fun _ => Icc_subset_Ici_self) (fun t _ => exists_nat_gt t)
    (fun n => h n (Nat.cast_nonneg _))

/-- A positive finite lifetime is exhausted by a countable family of
closed initial intervals. Their common null set remains negligible. -/
theorem UniqueClosed.glue_Ico (hu : UniqueClosed ν ω g m u₀ v₀)
    {T : ℝ} (hT : 0 < T)
    (h : ∀ b ∈ Ico 0 T, ∃ u v, IsSolution ν ω g m (Icc 0 b) 0 u₀ v₀ u v) :
    ∃ u v, IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v := by
  let seq := fun n : ℕ => max 0 (T - 1 / ((n : ℝ) + 1))
  have hseq (n : ℕ) : seq n ∈ Ico 0 T :=
    ⟨le_max_left _ _, max_lt hT (sub_lt_self _ (by positivity))⟩
  apply hu.glue_cover (b := seq) Ico_subset_Ici_self ⟨le_rfl, hT⟩
    (fun n => Icc_subset_Ico_right (hseq n).2) _ (fun n => h _ (hseq n))
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht.2)
  exact ⟨n, lt_of_lt_of_le (by linarith only [hn]) (le_max_right _ _)⟩

end Damping.Local
