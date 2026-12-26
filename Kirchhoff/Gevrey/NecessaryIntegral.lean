module

public import Kirchhoff.Gevrey.NecessaryDefs

@[expose] public section

/-!
# Cumulative second spectral moment

On each compact subinterval the cumulative moment is differentiable,
including from the right at the initial time. The energy is strictly
positive whenever the second spectral moment is unbounded.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter MeasureTheory
open scoped Topology

variable {X : Flow} {T t : ℝ}

theorem Valid.integrable (h : X.Valid T) (ht : t ∈ Ico 0 T) :
    IntervalIntegrable X.M2 volume 0 t :=
  (h.cont.mono (show Icc 0 t ⊆ Ico 0 T from
    fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩)).intervalIntegrable_of_Icc ht.1

theorem Valid.F_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt X.F (X.M2 t) (Ici 0) t := by
  obtain ⟨r, htr, hrT⟩ := exists_between ht.2
  have hc := h.cont.mono (show Icc 0 r ⊆ Ico 0 T from
    fun _ hx => ⟨hx.1, hx.2.trans_lt hrT⟩)
  have hmem : t ∈ Icc 0 r := ⟨ht.1, htr.le⟩
  have := Fact.mk hmem
  have hd : HasDerivWithinAt X.F (X.M2 t) (Icc 0 r) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (h.integrable ht)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t hmem)
  apply hd.mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htr))

theorem Valid.F_mono (h : X.Valid T) : MonotoneOn X.F (Ico 0 T) := by
  intro a ha b hb hab
  have hp : 0 ≤ ∫ v in a..b, X.M2 v :=
    intervalIntegral.integral_nonneg hab fun _ hv =>
      h.nonneg ⟨ha.1.trans hv.1, hv.2.trans_lt hb.2⟩
  unfold F
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.integrable ha)
    ((h.integrable ha).symm.trans (h.integrable hb))]
  exact le_add_of_nonneg_right hp

theorem Valid.F_zero (_h : X.Valid T) : X.F 0 = 0 := by
  simp [F]

theorem Valid.F_nonneg (h : X.Valid T) (ht : t ∈ Ico 0 T) : 0 ≤ X.F t :=
  h.F_zero.ge.trans (h.F_mono h.zero ht ht.1)

theorem Valid.M_cont (h : X.Valid T) : ContinuousOn X.M (Ico 0 T) :=
  Real.continuous_sqrt.comp_continuousOn h.cont

theorem Valid.E_pos (h : X.Valid T) (hu : X.Unbounded T) : 0 < X.E := by
  obtain ⟨t, ht, hp⟩ := hu 0
  by_contra! hn
  have he := h.energy _ ht
  have hz (n : ℕ) : X.e n t = 0 := by
    have hl := he.summable.le_tsum n (fun j _ => X.e_nonneg j t)
    rw [he.tsum_eq] at hl
    exact le_antisymm (by linarith [sq_nonneg (X.c t - 1)]) (X.e_nonneg n t)
  have hm := (h.mass _ ht).tsum_eq
  simp [hz] at hm
  rw [M, ← hm, Real.sqrt_zero] at hp
  exact lt_irrefl _ hp

#print axioms Valid.F_deriv
#print axioms Valid.F_mono
#print axioms Valid.F_zero
#print axioms Valid.F_nonneg
#print axioms Valid.M_cont
#print axioms Valid.E_pos

end Kirchhoff.Necessary.Flow
