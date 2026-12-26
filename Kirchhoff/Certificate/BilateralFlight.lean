module

public import Kirchhoff.Certificate.Symbolic
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

/-!
# A single physical orbit for a bilateral section itinerary

We lift all marked hits by their cumulative signs. Their clock increments have a
uniform positive lower bound independent of the word code, so these are precisely
all low-velocity zeros, exhausting both directions of physical time. The marker
detects the B words even in the presence of reflections and overlapping rectangles.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Kirchhoff.Certificate.BilateralFlight

open Kirchhoff.Itinerary (Node Word labels)
open Symbolic Physical

/-- Elapsed physical time relative to the zeroth hit, in either direction. -/
def clock (a : ℤ → Point) (n : ℤ) : ℝ :=
  (∑ i ∈ Finset.range n.toNat, time (a i)) -
  (∑ i ∈ Finset.range (-n).toNat, time (a (-(i : ℤ) - 1)))

/-- Products in the backward direction use the same involutive signs. -/
def orientation (l : ℤ → Node) (n : ℤ) : Fin 2 → ℝ :=
  (∏ i ∈ Finset.range n.toNat, signs (l i)) *
  (∏ i ∈ Finset.range (-n).toNat, signs (l (-(i : ℤ) - 1)))

@[simp] theorem clock_zero (a : ℤ → Point) : clock a 0 = 0 := by simp [clock]

@[simp] theorem orientation_zero (l : ℤ → Node) : orientation l 0 = 1 := by simp [orientation]

theorem clock_succ (a : ℤ → Point) (n : ℤ) :
    clock a (n + 1) = clock a n + time (a n) := by
  unfold clock
  by_cases hn : 0 ≤ n
  · rw [show (n + 1).toNat = n.toNat + 1 by omega, Finset.sum_range_succ,
        show (-(n + 1)).toNat = (-n).toNat by omega, show (n.toNat : ℤ) = n by omega]
    ring
  · rw [show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Finset.sum_range_succ,
        show (n + 1).toNat = n.toNat by omega,
        show -((-(n + 1)).toNat : ℤ) - 1 = n by omega]
    ring

theorem orientation_succ (l : ℤ → Node) (n : ℤ) :
    orientation l (n + 1) = orientation l n * signs (l n) := by
  unfold orientation
  by_cases hn : 0 ≤ n
  · rw [show (n + 1).toNat = n.toNat + 1 by omega, Finset.prod_range_succ,
        show (-(n + 1)).toNat = (-n).toNat by omega, show (n.toNat : ℤ) = n by omega]
    ac_rfl
  · rw [show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Finset.prod_range_succ,
        show (n + 1).toNat = n.toNat by omega,
        show -((-(n + 1)).toNat : ℤ) - 1 = n by omega]
    have he : signs (l n) * signs (l n) = 1 := funext fun k => by
      rw [Pi.mul_apply, ← sq, signs_sq, Pi.one_apply]
    rw [mul_assoc, mul_assoc, he, mul_one]

theorem orientation_sq (l : ℤ → Node) (n : ℤ) (k : Fin 2) : orientation l n k ^ 2 = 1 := by
  simp [orientation, Finset.prod_apply, mul_pow, ← Finset.prod_pow, signs_sq]

variable {l : ℤ → Node} {a : ℤ → Point}

/-- The spacing result is independent of the Taylor window. -/
theorem spacing (ha : SectionOrbit returnMap l a) (n : ℤ) : 21 / 10 < time (a n) := by
  have hz := ha.inBox n
  obtain ⟨hT, hpT, hxT, _⟩ := time_spec hz
  by_contra! h
  have hs := FirstReturn.short_stops (x := fun t => x (a n, t))
    (p := fun t => p (a n, t)) (c := fun t => c (a n, t))
    (dx (a n)) (dp (a n)) (c_bounds hz) hT (by rwa [sub_zero]) (p_zero (a n)) hpT
  exact hxT.ne hs.2

theorem clock_gap (ha : SectionOrbit returnMap l a) {m n : ℤ} (h : m ≤ n) :
    (n : ℝ) - m ≤ clock a n - clock a m := by
  have hg : Monotone (fun k : ℤ => clock a k - (k : ℝ)) := by
    apply monotone_int_of_le_succ
    intro k
    rw [clock_succ, Int.cast_add, Int.cast_one]
    linarith only [spacing ha k]
  linarith only [show clock a m - (m : ℝ) ≤ clock a n - (n : ℝ) from hg h]

theorem clock_strictMono (ha : SectionOrbit returnMap l a) : StrictMono (clock a) := by
  intro m n h
  have h' : (m : ℝ) < n := by exact_mod_cast h
  linarith only [clock_gap ha h.le, h']

theorem clock_atTop (ha : SectionOrbit returnMap l a) : Tendsto (clock a) atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨n, hn⟩ := exists_int_gt t
  filter_upwards [eventually_ge_atTop (max 0 n)] with m hm
  have hmn : (n : ℝ) ≤ m := by exact_mod_cast (le_max_right 0 n).trans hm
  have h := clock_gap ha ((le_max_left 0 n).trans hm)
  rw [clock_zero, Int.cast_zero] at h
  linarith

theorem clock_atBot (ha : SectionOrbit returnMap l a) : Tendsto (clock a) atBot atBot := by
  refine tendsto_atBot.2 fun t => ?_
  obtain ⟨n, hn⟩ := exists_int_lt t
  filter_upwards [eventually_le_atBot (min 0 n)] with m hm
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm.trans (min_le_right 0 n)
  have h := clock_gap ha (hm.trans (min_le_left 0 n))
  rw [clock_zero, Int.cast_zero] at h
  linarith

/-- Each instant lies in exactly one half-open flight. -/
theorem containing (ha : SectionOrbit returnMap l a) (t : ℝ) :
    ∃! n : ℤ, clock a n ≤ t ∧ t < clock a (n + 1) := by
  obtain ⟨u, hu⟩ := ((clock_atTop ha).eventually (eventually_gt_atTop t)).exists
  obtain ⟨d, hd⟩ := ((clock_atBot ha).eventually (eventually_le_atBot t)).exists
  have hb : ∃ b, ∀ n, clock a n ≤ t → n ≤ b :=
    ⟨u, fun _ hn => ((clock_strictMono ha).lt_iff_lt.mp (hn.trans_lt hu)).le⟩
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n => clock a n ≤ t) hb ⟨d, hd⟩
  refine ⟨n, ⟨hn, lt_of_not_ge fun h => ?_⟩, ?_⟩
  · have := hmax (n + 1) h
    omega
  · rintro m ⟨hm, hm'⟩
    have := hmax m hm
    have := (clock_strictMono ha).lt_iff_lt.mp (hn.trans_lt hm')
    omega

/-- Lifting the coordinates at any one hit and undoing its cumulative signs gives
the same global solution, with the same physical time variable. -/
theorem lift_path (ha : SectionOrbit returnMap l a) (n : ℤ) (t : ℝ) :
    path (a 0) t = Modal.reflectPairs (orientation l n) (path (a n) (t - clock a n)) := by
  let F := fun m => Modal.reflectPairs (orientation l m) (path (a m) (t - clock a m))
  have hstep (m : ℤ) : F (m + 1) = F m := by
    dsimp only [F]
    rw [orientation_succ, Modal.reflect_mul, clock_succ, ha.2 m,
      ← path_continue (ha.inBox m), show time (a m) + (t - (clock a m + time (a m))) =
        t - clock a m by ring]
  have h : F n = F 0 := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ j ih => exact (hstep _).trans ih
    | pred j ih =>
      have hs := hstep (-(j : ℤ) - 1)
      rw [sub_add_cancel] at hs
      exact hs.symm.trans ih
  change _ = F n
  rw [h]
  ext k <;> simp [F, Modal.reflectPairs]

theorem lift_hit (ha : SectionOrbit returnMap l a) (n : ℤ) :
    path (a 0) (clock a n) = Modal.reflectPairs (orientation l n) (initial (a n)) := by
  rw [lift_path ha n, sub_self, path_zero]

theorem low_velocity (ha : SectionOrbit returnMap l a) (n : ℤ) (t : ℝ) :
    p (a 0, t) = orientation l n 0 * p (a n, t - clock a n) := by
  change (path (a 0) t).2 0 = _
  rw [lift_path ha n]
  rfl

theorem velocity_at_hit (ha : SectionOrbit returnMap l a) (n : ℤ) :
    p (a 0, clock a n) = 0 := by
  rw [low_velocity ha n, sub_self, p_zero, mul_zero]

/-- There are no unrecorded low-velocity zeros. -/
theorem all_hits (ha : SectionOrbit returnMap l a) (t : ℝ) :
    p (a 0, t) = 0 ↔ ∃! n : ℤ, clock a n = t := by
  constructor
  · intro hp
    obtain ⟨n, ⟨h₀, h₁⟩, _⟩ := containing ha t
    have h : clock a n = t := by
      by_contra hne
      have ht : t - clock a n ∈ Ioo 0 (time (a n)) := by
        rw [clock_succ] at h₁
        exact ⟨sub_pos.mpr (h₀.lt_of_ne hne), by linarith⟩
      have hneg := (time_spec (ha.inBox n)).2.2.2 _ ht
      have hsign : orientation l n 0 ≠ 0 := by
        intro hz
        have := orientation_sq l n 0
        rw [hz] at this
        norm_num at this
      rw [low_velocity ha n] at hp
      exact mul_ne_zero hsign hneg.ne hp
    exact ⟨n, h, fun m hm => (clock_strictMono ha).injective (hm.trans h.symm)⟩
  · rintro ⟨n, rfl, _⟩
    exact velocity_at_hit ha n

theorem marker_at_hit (ha : SectionOrbit returnMap l a) (n : ℤ) :
    |y (a 0, clock a n)| < 1 / 10 ↔ (l n).val = 46 := by
  have hsg : |orientation l n 1| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, orientation_sq, Real.sqrt_one]
  change |(path (a 0) (clock a n)).1 1| < 1 / 10 ↔ _
  rw [lift_hit ha n]
  change |orientation l n 1 * (a n).1| < 1 / 10 ↔ _
  rw [abs_mul, hsg, one_mul, ha.marker]

section Recognition

private theorem step_le {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ n, ∃ m, g m = f n) {n : ℤ} (he : f n = g n) :
    g (n + 1) ≤ f (n + 1) ∧ f (n - 1) ≤ g (n - 1) := by
  obtain ⟨j, hj⟩ := h (n + 1)
  obtain ⟨k, hk⟩ := h (n - 1)
  have hn : g n < g j := by rw [hj, ← he]; exact hf (by omega)
  have hp : g k < g n := by rw [hk, ← he]; exact hf (by omega)
  have hj' := hg.lt_iff_lt.mp hn
  have hk' := hg.lt_iff_lt.mp hp
  rw [← hj, ← hk]
  exact ⟨hg.monotone (by omega), hg.monotone (by omega)⟩

variable {l' : ℤ → Node} {b : ℤ → Point}

/-- Equal sets of low-velocity zeros fix the relative numbering, since both
orbits have a hit at time zero and no unrecorded intermediate zero. -/
theorem clock_eq (ha : SectionOrbit returnMap l a) (hb : SectionOrbit returnMap l' b)
    (h : ∀ t, p (a 0, t) = 0 ↔ p (b 0, t) = 0) : clock a = clock b := by
  have hab (n : ℤ) : ∃ m, clock b m = clock a n :=
    ((all_hits hb _).mp ((h _).mp (velocity_at_hit ha n))).exists
  have hba (n : ℤ) : ∃ m, clock a m = clock b n :=
    ((all_hits ha _).mp ((h _).mpr (velocity_at_hit hb n))).exists
  funext n
  induction n using Int.induction_on with
  | zero => simp
  | succ j ih =>
    exact le_antisymm (step_le (clock_strictMono hb) (clock_strictMono ha) hba ih.symm).1
      (step_le (clock_strictMono ha) (clock_strictMono hb) hab ih).1
  | pred j ih =>
    exact le_antisymm (step_le (clock_strictMono ha) (clock_strictMono hb) hab ih).2
      (step_le (clock_strictMono hb) (clock_strictMono ha) hba ih.symm).2

private def highFlip : Fin 2 → ℝ := ![1, -1]

private theorem flip_path (z : Point) (t : ℝ) :
    path (-z) t = Modal.reflectPairs highFlip (path z t) := by
  have hsign (k : Fin 2) : highFlip k ^ 2 = 1 := by fin_cases k <;> norm_num [highFlip]
  have hinit : initial (-z) = Modal.reflectPairs highFlip (initial z) := by
    ext k <;> fin_cases k <;>
      simp [initial, Section.phase, Section.x, Section.c, Modal.reflectPairs, highFlip]
  rw [path, hinit, Modal.flow_reflect hsign]
  rfl

/-- The full physical solution from one marked pair determines every marker.
Negation of that pair does not change the observations. -/
theorem equal_markers (ha : SectionOrbit returnMap l a) (hb : SectionOrbit returnMap l' b)
    (h : a 0 = b 0 ∨ a 0 = -b 0) :
    ∀ n, (l n).val = 46 ↔ (l' n).val = 46 := by
  have he (t : ℝ) : p (a 0, t) = p (b 0, t) ∧ |y (a 0, t)| = |y (b 0, t)| := by
    rcases h with h | h
    · rw [h]
      exact ⟨rfl, rfl⟩
    · rw [h]
      simp [p, y, G, flip_path, Modal.reflectPairs, highFlip]
  have hc := clock_eq ha hb (fun t => by rw [(he t).1])
  intro n
  rw [← marker_at_hit ha n, ← marker_at_hit hb n, hc, (he _).2]

theorem path_injective (ha : SectionOrbit returnMap l a) (hb : SectionOrbit returnMap l' b)
    (hl : Itinerary.Path l) (hl' : Itinerary.Path l') (h : a 0 = b 0 ∨ a 0 = -b 0) : l = l' :=
  Itinerary.path_eq_of_markers hl hl' (equal_markers ha hb h)

theorem word_injective {σ τ : ℤ → Word}
    (ha : SectionOrbit returnMap (labels σ) a) (hb : SectionOrbit returnMap (labels τ) b)
    (h : a 0 = b 0 ∨ a 0 = -b 0) : σ = τ :=
  Itinerary.word_eq_of_markers σ τ (equal_markers ha hb h)

end Recognition

section Periods

/-- A repeat of a represented section point gives a physical period after at
most two copies. This applies to arbitrary concatenations of the two words. -/
theorem doubled_period (ha : SectionOrbit returnMap l a) {k : ℤ} (hk : 0 < k)
    (hr : a k = a 0) :
    0 < 2 * clock a k ∧ Function.Periodic (path (a 0)) (2 * clock a k) := by
  have hpos := clock_strictMono ha hk
  rw [clock_zero] at hpos
  have hit := lift_hit ha k
  rw [hr] at hit
  exact ⟨mul_pos (by norm_num) hpos, Modal.periodic_of_signed (orientation_sq l k) hit⟩

/-- Every physical period is an elapsed hit time and preserves the label code. -/
theorem period_is_label_period (ha : SectionOrbit returnMap l a) (hl : Itinerary.Path l)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic (path (a 0)) T) :
    ∃ k : ℤ, 0 < k ∧ clock a k = T ∧ Function.Periodic l k := by
  have ht := hper 0
  rw [zero_add, path_zero] at ht
  have hpt : p (a 0, T) = 0 := by
    change (path (a 0) T).2 0 = 0
    rw [ht]
    rfl
  obtain ⟨k, hk, _⟩ := (all_hits ha T).mp hpt
  have hk0 : 0 < k := (clock_strictMono ha).lt_iff_lt.mp (by rw [clock_zero, hk]; exact hT)
  refine ⟨k, hk0, hk, ?_⟩
  have hit := lift_hit ha k
  rw [hk, ht] at hit
  have he : a 0 = orientation l k 1 • a k := by
    have hh := congrArg Modal.highPair hit
    exact hh
  have hs : a 0 = a (0 + k) ∨ a 0 = -a (0 + k) := by
    rw [zero_add]
    rcases sq_eq_one_iff.mp (orientation_sq l k 1) with h | h
    · exact Or.inl (by simpa only [h, one_smul] using he)
    · exact Or.inr (by simpa only [h, neg_one_smul] using he)
  have hshift : Itinerary.Path (fun n => l (n + k)) := by
    intro n
    change Itinerary.Follows (l (n + k)) (l (n + 1 + k))
    rw [show n + 1 + k = n + k + 1 by omega]
    exact hl (n + k)
  exact fun n => congrFun (path_injective ha (ha.shift k) hl hshift hs).symm n

end Periods

/-- A positive hit-shift period of an expanded word code is exactly a shift by a
positive number of complete words. -/
theorem label_period {σ : ℤ → Word} {k : ℤ} (hk : 0 < k)
    (hp : Function.Periodic (labels σ) k) :
    ∃ j : ℤ, 0 < j ∧ Itinerary.start σ j = k ∧ Function.Periodic σ j := by
  have hstart := Itinerary.labels_start σ 0
  rw [Itinerary.start_zero, ← hp 0, zero_add] at hstart
  obtain ⟨j, ⟨hlo, hhi⟩, _⟩ := Itinerary.existsUnique_word σ k
  have hj : Itinerary.start σ j = k := by
    rw [Itinerary.labels_val hlo hhi] at hstart
    rw [Itinerary.start_succ] at hhi
    cases he : σ j <;> simp [he] at hstart hhi <;> omega
  have hj0 : 0 < j := (Itinerary.start_strictMono σ).lt_iff_lt.mp
    (by rw [Itinerary.start_zero, hj]; exact hk)
  refine ⟨j, hj0, hj, ?_⟩
  have he : ∀ n : ℤ, (labels σ (Itinerary.start σ j + n)).val = 46 ↔
      (labels σ (Itinerary.start σ 0 + n)).val = 46 := by
    intro n
    rw [hj, Itinerary.start_zero, zero_add, add_comm k n, hp n]
  intro n
  simpa only [zero_add, add_comm j n] using Itinerary.words_eq_of_shifted_markers σ σ j 0 he n

section Realization

/-- Recorded clocks and markers for the orbit selected by the finite checks. -/
theorem realized_hits (h : AllRows) (σ : ℤ → Word) (t : ℝ) :
    p (h.orbit σ 0, t) = 0 ↔ ∃! n : ℤ, clock (h.orbit σ) n = t :=
  all_hits (h.orbit_spec σ) t

theorem realized_word_marker (h : AllRows) (σ : ℤ → Word) (n : ℤ) :
    |y (h.orbit σ 0, clock (h.orbit σ) n)| < 1 / 10 ↔
      ∃ k, σ k = .b ∧ n = Itinerary.start σ k + 45 :=
  (marker_at_hit (h.orbit_spec σ) n).trans (Itinerary.marker_iff σ n)

/-- Distinct marked codes cannot represent the same physical pair, even up to sign. -/
theorem realized_injective (h : AllRows) {σ τ : ℤ → Word}
    (he : h.orbit σ 0 = h.orbit τ 0 ∨ h.orbit σ 0 = -h.orbit τ 0) : σ = τ :=
  word_injective (h.orbit_spec σ) (h.orbit_spec τ) he

theorem realized_period (h : AllRows) {σ : ℤ → Word} {j : ℤ} (hj : 0 < j)
    (hper : Function.Periodic σ j) :
    0 < 2 * clock (h.orbit σ) (Itinerary.start σ j) ∧
    Function.Periodic (path (h.orbit σ 0)) (2 * clock (h.orbit σ) (Itinerary.start σ j)) := by
  have hk := Itinerary.start_strictMono σ hj
  rw [Itinerary.start_zero] at hk
  have hp := (h.orbit_spec σ).periodic (valid h.raw_bounds) (Itinerary.path_labels _)
    (Itinerary.periodic_labels hper)
  exact doubled_period (h.orbit_spec σ) hk (by simpa only [zero_add] using hp 0)

/-- A genuinely nonperiodic code therefore gives a nonperiodic unforced trajectory. -/
theorem periodic_iff_word (h : AllRows) (σ : ℤ → Word) :
    (∃ T : ℝ, 0 < T ∧ Function.Periodic (path (h.orbit σ 0)) T) ↔
      ∃ j : ℤ, 0 < j ∧ Function.Periodic σ j := by
  constructor
  · rintro ⟨T, hT, hp⟩
    obtain ⟨k, hk, _, hper⟩ :=
      period_is_label_period (h.orbit_spec σ) (Itinerary.path_labels _) hT hp
    obtain ⟨j, hj, _, hσ⟩ := label_period hk hper
    exact ⟨j, hj, hσ⟩
  · rintro ⟨j, hj, hp⟩
    exact ⟨_, realized_period h hj hp⟩

end Realization

end Kirchhoff.Certificate.BilateralFlight
