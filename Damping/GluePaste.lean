module

public import Damping.GlueDefs

@[expose] public section

/-!
# Restriction and joining of spectral solutions

All changes of representative use one exceptional set for the whole interval.
In particular the restarted trajectory need only attain its initial data almost
everywhere, even at the common endpoint of two time intervals.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J K : Set ℝ} {a b d : ℝ} {u₀ v₀ : Y → E} {u v U V : ℝ → Y → E}

/-- Restrict a solution to a smaller time set containing its starting time. -/
theorem IsSolution.restrictTo (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hK : K ⊆ J) (ha : a ∈ K) : IsSolution ν ω g m K a u₀ v₀ u v := by
  refine ⟨ha, fun t ht => h.domain t (hK ht),
    fun t ht => (h.cont t (hK ht)).mono_left (nhdsWithin_mono _ hK), ?_⟩
  filter_upwards [h.modes] with y hy
  exact ⟨hy.initialU, hy.initialV, fun t ht => (hy.du t (hK ht)).mono hK,
    fun t ht => (hy.dv t (hK ht)).mono hK⟩

/-- Change a solution on a single spectral null set. -/
theorem IsSolution.congr_modes (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (heq : ∀ᵐ y ∂ν, ∀ t ∈ J, u t y = U t y ∧ v t y = V t y) :
    IsSolution ν ω g m J a u₀ v₀ U V := by
  have hS : ∀ t ∈ J, strain ν ω (u t) = strain ν ω (U t) := by
    intro t ht
    apply integral_congr_ae
    filter_upwards [heq] with y hy
    rw [(hy t ht).1]
  refine ⟨h.start, ?_, ?_, ?_⟩
  · intro t ht
    have hD := h.domain t ht
    refine ⟨hD.measU.congr (heq.mono fun _ hy => (hy t ht).1),
      hD.measV.congr (heq.mono fun _ hy => (hy t ht).2),
      hD.disp.congr ?_, hD.weighted.congr ?_⟩
    · filter_upwards [heq] with y hy
      rw [(hy t ht).1]
    · filter_upwards [heq] with y hy
      rw [(hy t ht).1, (hy t ht).2]
  · intro t ht
    apply (h.cont t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply integral_congr_ae
    filter_upwards [heq] with y hy
    rw [(hy t ht).1, (hy t ht).2, (hy s hs).1, (hy s hs).2]
  · filter_upwards [h.modes, heq] with y hy hxy
    refine ⟨(hxy a h.start).1.symm.trans hy.initialU, (hxy a h.start).2.symm.trans hy.initialV,
      ?_, ?_⟩
    · intro t ht
      rw [← (hxy t ht).2]
      exact (hy.du t ht).congr_of_mem (fun s hs => (hxy s hs).1.symm) ht
    · intro t ht
      rw [← (hxy t ht).1, ← (hxy t ht).2, ← hS t ht]
      exact (hy.dv t ht).congr_of_mem (fun s hs => (hxy s hs).2.symm) ht

private theorem left_near {t : ℝ} (ht : t < d) : Icc a d ∈ 𝓝[Icc a b] t :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio d, Iio_mem_nhds ht, fun _ h => ⟨h.2.1, le_of_lt h.1⟩⟩

private theorem right_near {t : ℝ} (ht : d < t) : Icc d b ∈ 𝓝[Icc a b] t :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Ioi d, Ioi_mem_nhds ht, fun _ h => ⟨le_of_lt h.1, h.2.2⟩⟩

private theorem deriv_join {f f' : ℝ → E} (had : a ≤ d) (hdb : d ≤ b)
    (hl : ∀ t ∈ Icc a d, HasDerivWithinAt f (f' t) (Icc a d) t)
    (hr : ∀ t ∈ Icc d b, HasDerivWithinAt f (f' t) (Icc d b) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t := by
  intro t ht
  rcases lt_trichotomy t d with h | rfl | h
  · exact (hl t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin (left_near h)
  · rw [← Icc_union_Icc_eq_Icc had hdb]
    exact (hl t ⟨had, le_rfl⟩).union (hr t ⟨le_rfl, hdb⟩)
  · exact (hr t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin (right_near h)

/-- Joining a common representative on two closed intervals. -/
theorem IsSolution.join_closed (h : IsSolution ν ω g m (Icc a d) a u₀ v₀ u v)
    (k : IsSolution ν ω g m (Icc d b) d (u d) (v d) u v) :
    IsSolution ν ω g m (Icc a b) a u₀ v₀ u v := by
  have had := h.start.2
  have hdb := k.start.2
  refine ⟨⟨le_rfl, had.trans hdb⟩, ?_, ?_, ?_⟩
  · intro t ht
    rcases le_total t d with htd | hdt
    · exact h.domain t ⟨ht.1, htd⟩
    · exact k.domain t ⟨hdt, ht.2⟩
  · intro t ht
    rcases lt_trichotomy t d with htd | rfl | hdt
    · exact (h.cont t ⟨ht.1, htd.le⟩).mono_left (nhdsWithin_le_of_mem (left_near htd))
    · rw [← Icc_union_Icc_eq_Icc had hdb, nhdsWithin_union]
      exact (h.cont t ⟨had, le_rfl⟩).sup (k.cont t ⟨le_rfl, hdb⟩)
    · exact (k.cont t ⟨hdt.le, ht.2⟩).mono_left (nhdsWithin_le_of_mem (right_near hdt))
  · filter_upwards [h.modes, k.modes] with y hy ky
    refine ⟨hy.initialU, hy.initialV, deriv_join had hdb hy.du ky.du, ?_⟩
    exact deriv_join (f' := fun t => (-(ω y * m (strain ν ω (u t)))) •
      (ω y • u t y) - (2 * g y) • v t y) had hdb hy.dv ky.dv

/-- Restart a Cauchy solution exactly at its terminal time, without needing
pointwise equality of the two representatives at the junction. -/
theorem IsSolution.paste (h : IsSolution ν ω g m (Icc a d) a u₀ v₀ u v)
    (k : IsSolution ν ω g m (Icc d b) d (u d) (v d) U V) :
    IsSolution ν ω g m (Icc a b) a u₀ v₀ (fun t => if t ≤ d then u t else U t)
      (fun t => if t ≤ d then v t else V t) := by
  apply IsSolution.join_closed (d := d)
  · apply h.congr_modes
    filter_upwards with y t ht
    simp [ite_eq_left ht.2]
  · simp only [ite_eq_left le_rfl]
    apply k.congr_modes
    filter_upwards [k.modes] with y hy t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [ite_eq_left le_rfl]
      exact ⟨hy.initialU, hy.initialV⟩
    · simp [ite_eq_right hlt.not_ge]

end Damping.Local
