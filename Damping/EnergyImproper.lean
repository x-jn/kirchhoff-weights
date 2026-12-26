module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# From compact time bounds to an integrable dissipation on the lifespan

A uniform bound for the nonnegative integrals on all initial segments of
an interval implies integrability on its whole forward part, whether the
right endpoint is finite or infinite.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Energy

theorem integrableOn_forward {J : Set ℝ} {a B : ℝ} {D : ℝ → ℝ}
    (hJ : J.OrdConnected) (ha : a ∈ J) (hD : ∀ r, 0 ≤ D r)
    (hb : ∀ t ∈ J, a ≤ t → IntervalIntegrable D volume a t ∧ (∫ r in a..t, D r) ≤ B) :
    IntegrableOn D (J ∩ Ici a) := by
  let S := J ∩ Ici a
  have hnorm : (fun r => ‖D r‖) = D := funext fun r => Real.norm_of_nonneg (hD r)
  have hi (t : ℝ) (ht : t ∈ S) : IntegrableOn D (Ioc a t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mp (hb t ht.1 ht.2).1
  by_cases h : BddAbove S
  · have hn : S.Nonempty := ⟨a, ha, mem_Ici.mpr le_rfl⟩
    obtain ⟨b, -, -, hb', hmem⟩ := (isLUB_csSup hn h).exists_seq_monotone_tendsto hn
    have hI : IntegrableOn D (Ioc a (sSup S)) := by
      refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := B)
        (fun n => hi _ (hmem n)) hb' (Eventually.of_forall fun n => ?_)
      have han : a ≤ b n := (hmem n).2
      rw [hnorm, ← intervalIntegral.integral_of_le han]
      exact (hb (b n) (hmem n).1 han).2
    have hI' : IntegrableOn D (Icc a (sSup S)) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).2 hI
    exact hI'.mono_set fun t ht => ⟨ht.2, le_csSup h ht⟩
  · have hmem (n : ℕ) : (n : ℝ) + a ∈ S := by
      have hn : a ≤ (n : ℝ) + a := le_add_of_nonneg_left (by positivity)
      obtain ⟨z, hz, hz'⟩ := not_bddAbove_iff.mp h ((n : ℝ) + a)
      exact ⟨hJ.out ha hz.1 ⟨hn, hz'.le⟩, hn⟩
    have hI : IntegrableOn D (Ioi a) := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B a
        (fun n => hi _ (hmem n))
        (tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop)
        (Eventually.of_forall fun n => ?_)
      rw [hnorm]
      exact (hb _ (hmem n).1 (hmem n).2).2
    have hI' : IntegrableOn D (Ici a) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 hI
    exact hI'.mono_set inter_subset_right


/-- Exhaust any forward lifespan by its own compact initial segments.
This also covers a finite terminal time which is included in the interval. -/
theorem tendsto_integral_forward {J : Set ℝ} {a : ℝ} {D : ℝ → ℝ}
    (hJ : J.OrdConnected) (ha : a ∈ J) (hi : IntegrableOn D (J ∩ Ici a)) :
    Tendsto (fun t : ↥(J ∩ Ici a) => ∫ r in a..(t : ℝ), D r)
      atTop (𝓝 (∫ r in J ∩ Ici a, D r)) := by
  have : (J ∩ Ici a).OrdConnected := hJ.inter ordConnected_Ici
  let S := fun t : ↥(J ∩ Ici a) => Icc a (t : ℝ)
  have hS : Monotone S := fun _ _ h => Icc_subset_Icc le_rfl h
  have he : (⋃ t, S t) = J ∩ Ici a := by
    ext r
    constructor
    · intro hr
      obtain ⟨t, ht⟩ := mem_iUnion.mp hr
      exact ⟨hJ.out ha t.2.1 ht, ht.1⟩
    · intro hr
      exact mem_iUnion.mpr ⟨⟨r, hr⟩, hr.2, le_rfl⟩
  have hu : IntegrableOn D (⋃ t, S t) := by rwa [he]
  have hlim := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hS hu
  rw [he] at hlim
  apply hlim.congr'
  exact Eventually.of_forall fun t => by
    change (∫ r in Icc a (t : ℝ), D r) = ∫ r in a..(t : ℝ), D r
    rw [intervalIntegral.integral_of_le t.2.2]
    exact integral_Icc_eq_integral_Ioc

/-- A compact-segment bound passes to the entire interval without any
factor depending on its length. Both finiteness and the bound are stated. -/
theorem integral_forward_le {J : Set ℝ} {a B : ℝ} {D : ℝ → ℝ}
    (hJ : J.OrdConnected) (ha : a ∈ J) (hD : ∀ r, 0 ≤ D r)
    (hb : ∀ t ∈ J, a ≤ t → IntervalIntegrable D volume a t ∧ (∫ r in a..t, D r) ≤ B) :
    IntegrableOn D (J ∩ Ici a) ∧ (∫ r in J ∩ Ici a, D r) ≤ B := by
  have : Nonempty ↥(J ∩ Ici a) := ⟨⟨a, ha, mem_Ici.mpr le_rfl⟩⟩
  have hi := integrableOn_forward hJ ha hD hb
  exact ⟨hi, le_of_tendsto (tendsto_integral_forward hJ ha hi)
    (Eventually.of_forall fun t => (hb _ t.2.1 t.2.2).2)⟩

end Damping.Energy
