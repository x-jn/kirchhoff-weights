module

public import Damping.GrowthConsequences
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-!
# Physical times of the limiting cascade

Each generation has finitely many returns and flights. Their rescaled
durations are divided by the frequency, even when damping is nonzero.
The last lemma transfers a uniform lower bound on *whole* time intervals to
a statement on the full left filter.
-/

noncomputable section
namespace Damping.Terminal
open Set Filter Waits
open scoped Topology

variable {R a C L T t : ℝ} {N : ℕ → ℕ} {D : ℕ → ℕ → ℝ} {H U : ℕ → ℝ}

/-- Physical length of a generation with N j consecutive arcs. -/
def duration (R a : ℝ) (N : ℕ → ℕ) (D : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N j), D j i / freq R a j

theorem duration_pos (hR : 0 < R) (ha : 1 < a)
    (hN : ∀ j, 0 < N j) (hD : ∀ j i, i < N j → 0 < D j i) (j : ℕ) :
    0 < duration R a N D j := by
  exact Finset.sum_pos
    (fun i hi => div_pos (hD j i (Finset.mem_range.mp hi))
      (freq_pos hR (zero_lt_one.trans ha) j))
    (Finset.nonempty_range_iff.mpr (hN j).ne')

theorem duration_le (hR : 0 < R) (ha : 1 < a) (hC : 0 ≤ C)
    (hN : ∀ j, (N j : ℝ) ≤ L * H (j + 1))
    (hD : ∀ j i, i < N j → D j i ≤ C) (j : ℕ) :
    duration R a N D j ≤ L * C * (H (j + 1) / freq R a j) := by
  have hfreq := freq_pos hR (zero_lt_one.trans ha) j
  calc
    _ ≤ ∑ _i ∈ Finset.range (N j), C / freq R a j :=
      Finset.sum_le_sum (fun i hi =>
        div_le_div_of_nonneg_right (hD j i (Finset.mem_range.mp hi)) hfreq.le)
    _ = (N j : ℝ) * (C / freq R a j) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ L * H (j + 1) * (C / freq R a j) :=
      mul_le_mul_of_nonneg_right (hN j) (div_nonneg hC hfreq.le)
    _ = _ := by ring

/-- H3 controls the total physical length without any comparison between
neighbouring long waits. -/
theorem finite_duration (hR : 0 < R) (ha : 1 < a)
    (hU : ∀ j, 1 ≤ U j) (hmono : Monotone U) (hH : ∀ j, 0 ≤ H j)
    (hs : Summable (fun j => H j * U j / freq R a j))
    (hC : 0 ≤ C) (hN : ∀ j, 0 < N j)
    (hN' : ∀ j, (N j : ℝ) ≤ L * H (j + 1))
    (hD : ∀ j i, i < N j → 0 < D j i)
    (hD' : ∀ j i, i < N j → D j i ≤ C) :
    Summable (duration R a N D) ∧
    0 < ∑' j, duration R a N D j ∧
    (∑' j, duration R a N D j) ≤ L * C * ∑' j, H (j + 1) / freq R a j := by
  have hp := duration_pos hR ha hN hD
  have hup := duration_le hR ha hC hN' hD'
  have htime := (shifted_time hR ha hU hmono hH hs 1).1
  have hscaled := htime.mul_left (L * C)
  have hsum := Summable.of_nonneg_of_le (fun j => (hp j).le) hup hscaled
  refine ⟨hsum, (hp 0).trans_le (hsum.le_tsum 0 (fun i _ => (hp i).le)), ?_⟩
  rw [← htime.tsum_mul_left]
  exact hsum.tsum_le_tsum hup hscaled

/-- The left endpoint of interval j. -/
def time (d : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, d i

@[simp] theorem time_zero (d : ℕ → ℝ) : time d 0 = 0 := by simp [time]

theorem time_succ (d : ℕ → ℝ) (j : ℕ) : time d (j + 1) = time d j + d j :=
  Finset.sum_range_succ _ _

variable {d τ : ℕ → ℝ}

theorem time_strictMono (hd : ∀ j, 0 < d j) : StrictMono (time d) :=
  strictMono_nat_of_lt_succ (fun i => by rw [time_succ]; exact lt_add_of_pos_right _ (hd i))

theorem time_tendsto (hd : Summable d) : Tendsto (time d) atTop (𝓝 (∑' j, d j)) :=
  hd.hasSum.tendsto_sum_nat

theorem time_lt (hp : ∀ j, 0 < d j) (hd : Summable d) (i : ℕ) :
    time d i < ∑' j, d j := (time_strictMono hp).gt_of_tendsto (time_tendsto hd) i

/-- For any fixed lower index, each later time belongs to a later interval. -/
theorem cover_after (hm : StrictMono τ) (hlim : Tendsto τ atTop (𝓝 T))
    {k : ℕ} (ht : τ k ≤ t) (htT : t < T) :
    ∃ j ≥ k, t ∈ Ico (τ j) (τ (j + 1)) := by
  obtain ⟨j, hj⟩ := (hlim.eventually (lt_mem_nhds htT)).exists
  change t < τ j at hj
  have hkj : k < j := hm.lt_iff_lt.mp (ht.trans_lt hj)
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero k hkj)
  | succ j ih =>
    rcases lt_or_ge t (τ j) with h | h
    · exact ih h (hm.lt_iff_lt.mp (ht.trans_lt h))
    · exact ⟨j, Nat.le_of_lt_succ hkj, h, hj⟩

theorem eventually_covered (hm : StrictMono τ) (hlim : Tendsto τ atTop (𝓝 T))
    (k : ℕ) :
    ∀ᶠ r in 𝓝[<] T, ∃ j ≥ k, r ∈ Ico (τ j) (τ (j + 1)) := by
  filter_upwards [Ioo_mem_nhdsLT (hm.gt_of_tendsto hlim k)] with r hr
  exact cover_after hm hlim hr.1.le hr.2

/-- The chronological half-open intervals fill the entire lifespan. -/
theorem time_cover (hp : ∀ j, 0 < d j) (hd : Summable d)
    (ht : t ∈ Ico 0 (∑' j, d j)) :
    ∃ j, t ∈ Ico (time d j) (time d (j + 1)) := by
  obtain ⟨j, _, hj⟩ := cover_after (time_strictMono hp) (time_tendsto hd)
    (k := 0) (by simpa using ht.1) ht.2
  exact ⟨j, hj⟩

/-- Transfer interval lower bounds to a full left limit, including times
inside a wait or flight. -/
theorem tendsto_atTop_of_intervals (hm : StrictMono τ) (hlim : Tendsto τ atTop (𝓝 T))
    {B : ℕ → ℝ} {f : ℝ → ℝ} (hB : Tendsto B atTop atTop)
    (hf : ∀ j, ∀ r ∈ Ico (τ j) (τ (j + 1)), B j ≤ f r) :
    Tendsto f (𝓝[<] T) atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hB.eventually (eventually_ge_atTop b))
  filter_upwards [eventually_covered hm hlim k] with r hr
  obtain ⟨j, hj, ht⟩ := hr
  exact (hk j hj).trans (hf j r ht)

end Damping.Terminal
