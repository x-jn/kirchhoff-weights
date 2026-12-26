module

public import Kirchhoff.Certificate.BilateralFlight
public import Kirchhoff.Certificate.ArcBounds
public import Kirchhoff.Dynamics.Planar
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Physical flights with variable frequencies and their asymptotic phases

A long common tail in section coordinates gives a summable difference of
successive flight times. The limiting discrepancy gives the phase shift in
physical time. All estimates hold uniformly over itineraries.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Certificate.FlightTails

open Kirchhoff.Itinerary (Node Word labels)
open Symbolic Nearby
open BilateralFlight (orientation orientation_zero orientation_succ orientation_sq)

/-- Two-mode solution based at a positive low turning point. -/
def path (h : Freq) (z : Point) (t : ℝ) := G ((h, z), t)

@[simp] theorem path_zero (h : Freq) (z : Point) : path h z 0 = Physical.initial z :=
  G_zero (h, z)

@[simp] theorem path_nominal : path Physical.frequencies = Physical.path := rfl

/-- The cumulative physical clock, using the exact first returns. -/
def clock (h : Freq) (a : ℤ → Point) (n : ℤ) : ℝ :=
  (∑ i ∈ Finset.range n.toNat, time h (a i)) -
  (∑ i ∈ Finset.range (-n).toNat, time h (a (-(i : ℤ) - 1)))

@[simp] theorem clock_nominal : clock Physical.frequencies = BilateralFlight.clock := rfl

@[simp] theorem clock_zero (h : Freq) (a : ℤ → Point) : clock h a 0 = 0 := by simp [clock]

theorem clock_succ (h : Freq) (a : ℤ → Point) (n : ℤ) :
    clock h a (n + 1) = clock h a n + time h (a n) := by
  unfold clock
  by_cases hn : 0 ≤ n
  · rw [show (n + 1).toNat = n.toNat + 1 by omega, Finset.sum_range_succ,
        show (-(n + 1)).toNat = (-n).toNat by omega, show (n.toNat : ℤ) = n by omega]
    ring
  · rw [show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Finset.sum_range_succ,
        show (n + 1).toNat = n.toNat by omega,
        show -((-(n + 1)).toNat : ℤ) - 1 = n by omega]
    ring

theorem clock_nat (h : Freq) (a : ℤ → Point) (k : ℕ) :
    clock h a (k : ℤ) = ∑ n ∈ Finset.range k, time h (a n) := by
  simp [clock]

variable {l q : ℤ → Node} {a b : ℤ → Point} {h : Freq} {i : Node} {z : Point}
  {full : Bool}

theorem path_continue (hh : 0 < h 0) (hz : Section.InBox i full z.1 z.2) (s : ℝ) :
    path h z (time h z + s) =
      Modal.reflectPairs (Physical.signs i) (path h (returnMap h i z) s) := by
  have hf := Modal.flow_add (1 / 2000) h (Physical.initial z) (time h z) s
  change path h z (time h z + s) = Modal.flow (1 / 2000) h (G ((h, z), time h z)) s at hf
  rw [hf, path_time hh hz, Modal.flow_reflect (Physical.signs_sq i)]
  rfl

/-- Lifting the coordinates at any one hit and undoing its cumulative signs gives
the same global solution, with the same physical time variable. -/
theorem lift_path (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a) (n : ℤ) (t : ℝ) :
    path h (a 0) t = Modal.reflectPairs (orientation l n) (path h (a n) (t - clock h a n)) := by
  let F := fun m => Modal.reflectPairs (orientation l m) (path h (a m) (t - clock h a m))
  have hstep (m : ℤ) : F (m + 1) = F m := by
    dsimp only [F]
    rw [orientation_succ, Modal.reflect_mul, clock_succ, ha.2 m,
      ← path_continue hh (ha.inBox m), show time h (a m) + (t - (clock h a m + time h (a m))) =
        t - clock h a m by ring]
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

theorem lift_hit (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a) (n : ℤ) :
    path h (a 0) (clock h a n) = Modal.reflectPairs (orientation l n) (Physical.initial (a n)) := by
  rw [lift_path hh ha n, sub_self, path_zero]


theorem clock_strictMono (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a) :
    StrictMono (clock h a) := by
  apply strictMono_int_of_lt_succ
  intro n
  rw [clock_succ]
  exact lt_add_of_pos_right _ (time_spec hh (ha.inBox n)).1

/-- A repeated section point gives an exact physical period after doubling. -/
theorem doubled_period (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a)
    {k : ℤ} (hk : 0 < k) (hr : a k = a 0) :
    0 < 2 * clock h a k ∧ Function.Periodic (path h (a 0)) (2 * clock h a k) := by
  have hpos := clock_strictMono hh ha hk
  rw [clock_zero] at hpos
  have hit := lift_hit hh ha k
  rw [hr] at hit
  exact ⟨mul_pos (by norm_num) hpos, Modal.periodic_of_signed (orientation_sq l k) hit⟩

theorem periodic (hh : 0 < h 0) (ht : Planar.Tested (returnMap h))
    (hl : Itinerary.Path l) (ha : SectionOrbit (returnMap h) l a)
    {k : ℤ} (hk : 0 < k) (hr : Function.Periodic l k) :
    0 < 2 * clock h a k ∧ Function.Periodic (path h (a 0)) (2 * clock h a k) := by
  exact doubled_period hh ha hk (by simpa only [zero_add] using ht.periodic hl ha hr 0)

/-- Compact union of all certified input rectangles. -/
def boxes : Set Point := ⋃ i, Physical.inputBox i

theorem compact_boxes : IsCompact boxes :=
  isCompact_iUnion Physical.compact_inputBox

theorem mem_boxes {F : SectionMap} (ha : SectionOrbit F l a) (n : ℤ) : a n ∈ boxes :=
  mem_iUnion.mpr ⟨l n, ha.inBox n⟩

section Uniform

variable {H : Set Freq}

/-- A nondegenerate time window, uniform over all rectangles and all frequencies
in a compact set with positive first frequency. -/
theorem time_window (hH : IsCompact H) (hp : ∀ h ∈ H, 0 < h 0) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ h ∈ H, ∀ z ∈ boxes,
      m ≤ time h z ∧ time h z ≤ M := by
  let f := fun w : Freq × Point => time w.1 w.2
  have hc : ContinuousOn f (H ×ˢ boxes) := by
    rintro ⟨h,z⟩ ⟨hh, hz⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact (time_smooth (z := z) (i := i) (full := true) (hp h hh) hi).1.continuousAt.continuousWithinAt
  have hpos : ∀ w ∈ H ×ˢ boxes, 0 < f w := by
    rintro ⟨h,z⟩ ⟨hh, hz⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact (time_spec (z := z) (i := i) (full := true) (hp h hh) hi).1
  obtain ⟨m, hm, hmin⟩ := (hH.prod compact_boxes).exists_forall_le' hc hpos
  obtain ⟨M, hmax⟩ := (hH.prod compact_boxes).exists_bound_of_continuousOn hc
  refine ⟨m, max 1 M, hm, lt_max_of_lt_left one_pos, fun h hh z hz => ?_⟩
  refine ⟨hmin (h,z) ⟨hh,hz⟩, (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hmax (h,z) ⟨hh,hz⟩).trans (le_max_right _ _)

/-- Uniform Lipschitz constant for first-return times. -/
theorem time_lipschitz (hH : IsCompact H) (hp : ∀ h ∈ H, 0 < h 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h ∈ H, ∀ z ∈ boxes, ∀ w ∈ boxes,
      dist (time h z) (time h w) ≤ L * dist z w := by
  have hc : LocallyLipschitzOn (H ×ˢ boxes) (Event.firstTime p) := by
    rintro ⟨h,z⟩ ⟨hh, hz⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hf := (time_smooth (z := z) (i := i) (full := true) (hp h hh) hi).1
    obtain ⟨L, t, ht, hl⟩ := (hf.of_le (show (1 : WithTop ENat) ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩
  obtain ⟨L, hl⟩ := hc.exists_lipschitzOnWith_of_compact (hH.prod compact_boxes)
  refine ⟨L, L.coe_nonneg, fun h hh z hz w hw => ?_⟩
  have he := hl.dist_le_mul (x := (h,z)) (y := (h,w)) ⟨hh,hz⟩ ⟨hh,hw⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at he
  exact he

/-- Uniform Lipschitz control on any bounded time slab, including the extra
time needed to account for a limiting phase adjustment. -/
theorem path_lipschitz (hH : IsCompact H) (T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h ∈ H, ∀ z ∈ boxes, ∀ w ∈ boxes, ∀ s t : ℝ, |s| ≤ T → |t| ≤ T →
      dist (path h z s) (path h w t) ≤ L * max (dist z w) (dist s t) := by
  have hc : LocallyLipschitzOn ((H ×ˢ boxes) ×ˢ Icc (-T) T) G := by
    rintro ⟨⟨h,z⟩,s⟩ ⟨⟨hh, hz⟩,_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hf := G_smooth (z := z) (i := i) (full := true) h hi s
    obtain ⟨L, t, ht, hl⟩ := (hf.of_le (show (1 : WithTop ENat) ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩
  obtain ⟨L, hl⟩ := hc.exists_lipschitzOnWith_of_compact ((hH.prod compact_boxes).prod isCompact_Icc)
  refine ⟨L, L.coe_nonneg, fun h hh z hz w hw s t hs ht => ?_⟩
  have he := hl.dist_le_mul (x := ((h,z),s)) (y := ((h,w),t))
    ⟨⟨hh,hz⟩, abs_le.mp hs⟩ ⟨⟨hh,hw⟩, abs_le.mp ht⟩
  have hd : dist ((h,z),s) ((h,w),t) = max (dist z w) (dist s t) := by
    rw [Prod.dist_eq]
    change max (dist (h,z) (h,w)) (dist s t) = _
    rw [Prod.dist_eq]
    exact congrArg (fun d => max d (dist s t))
      (by change max (dist h h) (dist z w) = _; rw [dist_self, max_eq_right dist_nonneg])
  rw [hd] at he
  exact he

end Uniform
/-- The common portion starts at the zeroth hit in the future and ends just
before that hit in the past. -/
def Agrees (future : Bool) (l q : ℤ → Node) : Prop :=
  ∀ n : ℤ, (if future then 0 ≤ n else n < 0) → l n = q n

def slot (future : Bool) (k : ℕ) : ℤ :=
  if future then k else -(k : ℤ) - 1

def directed (future : Bool) (t : ℝ) : ℝ := if future then t else -t

/-- The elapsed unsigned time up to a number of steps in one direction. -/
def boundary (h : Freq) (a : ℤ → Point) (future : Bool) (k : ℕ) : ℝ :=
  if future then clock h a k else -clock h a (-(k : ℤ))

variable {future : Bool}

@[simp] theorem boundary_zero (h : Freq) (a : ℤ → Point) (future : Bool) :
    boundary h a future 0 = 0 := by simp [boundary]

theorem boundary_succ (h : Freq) (a : ℤ → Point) (future : Bool) (k : ℕ) :
    boundary h a future (k+1) = boundary h a future k + time h (a (slot future k)) := by
  cases future
  · have hs := clock_succ h a (-(k : ℤ) - 1)
    rw [sub_add_cancel] at hs
    simp only [boundary, slot, Bool.false_eq_true, ↓reduceIte, Nat.cast_add_one, neg_add]
    rw [← sub_eq_add_neg, hs]
    ring
  · simp [boundary, slot, clock_succ]

theorem same_orientation (hag : Agrees future l q) (k : ℕ) :
    orientation l (slot future k) = orientation q (slot future k) := by
  cases future
  · have hs (j : ℕ) : l (-(j : ℤ) - 1) = q (-(j : ℤ) - 1) :=
      hag _ (by simp; omega)
    have hneg : (-(k : ℤ) - 1).toNat = 0 := by omega
    simp only [slot, Bool.false_eq_true, ↓reduceIte, orientation, hneg, Finset.range_zero,
      Finset.prod_empty, one_mul, hs]
  · have hs (j : ℕ) : l (j : ℤ) = q (j : ℤ) := hag _ (by simp)
    simp [slot, orientation, hs]

/-- The uniform time window controls both signs of time. -/
theorem boundary_bounds {m M : ℝ} (hw : ∀ n, m ≤ time h (a n) ∧ time h (a n) ≤ M)
    (future : Bool) (k : ℕ) :
    (k : ℝ) * m ≤ boundary h a future k ∧ boundary h a future k ≤ k * M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [boundary_succ, Nat.cast_add_one, add_mul, one_mul, add_mul, one_mul]
    exact ⟨add_le_add ih.1 (hw _).1, add_le_add ih.2 (hw _).2⟩

theorem covering {m M : ℝ} (hm : 0 < m) (hw : ∀ n, m ≤ time h (a n) ∧ time h (a n) ≤ M)
    (future : Bool) {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, |directed future t - clock h a (slot future k)| ≤ M ∧
      t ≤ ((k : ℝ) + 1) * M := by
  classical
  have hex : ∃ k : ℕ, t ≤ boundary h a future (k+1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / m)
    refine ⟨n, le_trans ?_ (boundary_bounds hw future _).1⟩
    rw [Nat.cast_add_one, add_mul, one_mul]
    linarith only [(div_lt_iff₀ hm).mp hn, hm]
  let k := Nat.find hex
  have hhi : t ≤ boundary h a future (k+1) := Nat.find_spec hex
  have hlo : boundary h a future k ≤ t := by
    by_cases hzero : k = 0
    · simpa [hzero] using ht
    · have hn : ¬ t ≤ boundary h a future (k-1+1) :=
        Nat.find_min hex (show k-1 < k by omega)
      rw [Nat.sub_add_cancel (by omega)] at hn
      exact (lt_of_not_ge hn).le
  refine ⟨k, ?_, ?_⟩
  · have hs := (hw (slot future k)).2
    have he := boundary_succ h a future k
    cases future
    · change |-t - clock h a (-(k : ℤ) - 1)| ≤ M
      have hneg : boundary h a false (k+1) = -clock h a (-(k : ℤ)-1) := by
        simp [boundary, sub_eq_add_neg, add_comm]
      rw [abs_le]
      constructor <;> linarith only [hneg, hhi, hlo, he, hs]
    · change |t - clock h a (k : ℤ)| ≤ M
      have hpos : boundary h a true k = clock h a (k : ℤ) := rfl
      rw [abs_le]
      constructor <;> linarith only [hpos, hhi, hlo, he, hs]
  · simpa only [Nat.cast_add_one] using hhi.trans (boundary_bounds hw future (k+1)).2

/-- Cost of comparing two section points in a common rectangle. -/
def sectionCost : ℝ := Planar.frameCost * (2 * Section.radius)

theorem sectionCost_nonneg : 0 ≤ sectionCost :=
  mul_nonneg Planar.frameCost_nonneg (mul_nonneg (by norm_num) Section.radius_pos.le)

theorem rate_pos : 0 < Table.rate := by norm_num [Table.rate]

theorem rate_lt_one : Table.rate < 1 := by norm_num [Table.rate]

theorem section_dist (ht : Planar.Tested (returnMap h)) (hl : Itinerary.Path l)
    (ha : SectionOrbit (returnMap h) l a) (hb : SectionOrbit (returnMap h) q b)
    (hag : Agrees future l q) (k : ℕ) :
    dist (a (slot future k)) (b (slot future k)) ≤ sectionCost * Table.rate ^ k := by
  rw [sectionCost, mul_assoc]
  apply ht.locality hl ha hb (slot future k) k
  intro j hj hj'
  apply hag
  cases future <;> simp [slot] at hj hj' ⊢ <;> omega

/-- A common reflection preserves distances on phase space. -/
theorem reflect_dist_le (l : ℤ → Node) (n : ℤ) (z w : Modal.State (Fin 2)) :
    dist (Modal.reflectPairs (orientation l n) z) (Modal.reflectPairs (orientation l n) w) ≤
    dist z w := by
  have aux (u v : Fin 2 → ℝ) :
      dist (fun k => orientation l n k * u k) (fun k => orientation l n k * v k) ≤
      dist u v := by
    apply (dist_pi_le_iff dist_nonneg).2
    intro k
    rcases sq_eq_one_iff.mp (orientation_sq l n k) with hk | hk
    · simpa only [hk, one_mul] using dist_le_pi_dist u v k
    · simpa only [hk, neg_one_mul, dist_neg_neg] using dist_le_pi_dist u v k
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le_max (aux z.1 w.1) (aux z.2 w.2)

def discrepancy (h : Freq) (a b : ℤ → Point) (future : Bool) (k : ℕ) : ℝ :=
  clock h b (slot future k) - clock h a (slot future k)

/-- Geometric decay of duration differences gives a geometric bound for
the error in replacing any clock discrepancy by its limiting value. -/
theorem phase_limit {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ k, dist (time h (a (slot future k))) (time h (b (slot future k))) ≤
      C * Table.rate ^ k) :
    ∃ δ : ℝ, Tendsto (discrepancy h a b future) atTop (𝓝 δ) ∧
      ∀ k, dist (discrepancy h a b future k) δ ≤ C / (1 - Table.rate) * Table.rate ^ k := by
  have hu (k : ℕ) : dist (discrepancy h a b future k) (discrepancy h a b future (k+1)) ≤
      C * Table.rate ^ k := by
    cases future
    · have hstep (u : ℤ → Point) :
          clock h u (slot false k) =
            clock h u (slot false (k+1)) + time h (u (slot false (k+1))) := by
        rw [← clock_succ, show slot false (k+1) + 1 = slot false k by simp [slot]; omega]
      rw [discrepancy, discrepancy, hstep a, hstep b, Real.dist_eq,
        show ∀ x y z w : ℝ, x + y - (z + w) - (x - z) = y - w by intros; ring,
        ← Real.dist_eq, dist_comm]
      refine (hd (k+1)).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg rate_pos.le _) rate_lt_one.le
    · rw [discrepancy, discrepancy, show slot true (k+1) = slot true k + 1 by simp [slot],
        clock_succ, clock_succ, Real.dist_eq,
        show ∀ x y z w : ℝ, x - z - (x + y - (z + w)) = w - y by intros; ring,
        ← Real.dist_eq]
      exact hd k
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric Table.rate C rate_lt_one hu)
  refine ⟨δ, hδ, fun k => ?_⟩
  rw [div_mul_eq_mul_div]
  exact dist_le_of_le_geometric_of_tendsto Table.rate C rate_lt_one hu hδ k

/-- A bound in step count converts to exponential decay in continuous time. -/
def decay (M : ℝ) : ℝ := -Real.log Table.rate / M

theorem decay_pos {M : ℝ} (hM : 0 < M) : 0 < decay M :=
  div_pos (neg_pos.mpr (Real.log_neg rate_pos rate_lt_one)) hM

theorem decay_bound {M t : ℝ} {k : ℕ} (hM : 0 < M) (ht : t ≤ ((k : ℝ) + 1) * M) :
    Table.rate ^ k ≤ Real.exp (-(decay M) * t) / Table.rate := by
  apply (le_div_iff₀ rate_pos).2
  have hneg := Real.log_neg rate_pos rate_lt_one
  have hs : ((k : ℝ) + 1) * Real.log Table.rate ≤ -(decay M) * t := by
    calc
      _ ≤ t / M * Real.log Table.rate :=
        mul_le_mul_of_nonpos_right ((div_le_iff₀ hM).mpr ht) hneg.le
      _ = _ := by unfold decay; ring
  have he := Real.exp_le_exp.mpr hs
  rw [← Nat.cast_add_one, Real.exp_natCast_mul, Real.exp_log rate_pos, pow_succ] at he
  exact he

/-- A comparison in a single physical flight with two different elapsed times. -/
theorem flight_dist (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) l a)
    (hb : SectionOrbit (returnMap h) q b) (hag : Agrees future l q)
    {K T : ℝ}
    (hLip : ∀ z ∈ boxes, ∀ w ∈ boxes, ∀ s t : ℝ, |s| ≤ T → |t| ≤ T →
      dist (path h z s) (path h w t) ≤ K * max (dist z w) (dist s t))
    {t δ : ℝ} {k : ℕ} (hs : |t - clock h a (slot future k)| ≤ T)
    (hs' : |t + δ - clock h b (slot future k)| ≤ T) :
    dist (path h (a 0) t) (path h (b 0) (t + δ)) ≤
      K * max (dist (a (slot future k)) (b (slot future k)))
        (dist (discrepancy h a b future k) δ) := by
  rw [lift_path hh ha (slot future k), lift_path hh hb (slot future k), same_orientation hag k]
  refine (reflect_dist_le _ _ _ _).trans ?_
  have he : dist (discrepancy h a b future k) δ =
      dist (t - clock h a (slot future k)) (t + δ - clock h b (slot future k)) := by
    rw [Real.dist_eq, Real.dist_eq, discrepancy]
    congr 1
    ring
  rw [he]
  exact hLip _ (mem_boxes ha _) _ (mem_boxes hb _) _ _ hs hs'

/-- Exponential comparison after translating one trajectory in time. -/
def Shadows (h : Freq) (future : Bool) (u w : Point) (δ K ν : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    dist (path h u (directed future t)) (path h w (directed future t + δ)) ≤
      K * Real.exp (-ν * t)

/-- A single set of phase and exponential estimates works on a compact
frequency set and for every pair of itineraries with a common half-line. -/
theorem uniform_asymptotic {H : Set Freq} (hH : IsCompact H) (hp : ∀ h ∈ H, 0 < h 0) :
    ∃ K ν : ℝ, 0 ≤ K ∧ 0 < ν ∧ ∀ h ∈ H, Planar.Tested (returnMap h) →
      ∀ {l q : ℤ → Node} {a b : ℤ → Point} {future : Bool}, Itinerary.Path l →
        SectionOrbit (returnMap h) l a → SectionOrbit (returnMap h) q b →
        Agrees future l q → ∃ δ : ℝ, |δ| ≤ K ∧
          Tendsto (discrepancy h a b future) atTop (𝓝 δ) ∧
          (∀ k, dist (discrepancy h a b future k) δ ≤ K * Table.rate ^ k) ∧
          Shadows h future (a 0) (b 0) δ K ν := by
  obtain ⟨m, M, hm, hM, hw⟩ := time_window hH hp
  obtain ⟨L, hL, htime⟩ := time_lipschitz hH hp
  let A := L * sectionCost / (1 - Table.rate)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hL sectionCost_nonneg) (sub_nonneg.mpr rate_lt_one.le)
  obtain ⟨P, hP, hpath⟩ := path_lipschitz hH (M + A)
  let B := P * max sectionCost A
  have hB : 0 ≤ B := mul_nonneg hP (le_max_of_le_right hA)
  let K := max (M + A) (B / Table.rate)
  have hK : M + A ≤ K := le_max_left _ _
  have hAK : A ≤ K := (le_add_of_nonneg_left hM.le).trans hK
  refine ⟨K, decay M, hA.trans hAK, decay_pos hM, ?_⟩
  intro h hh ht l q a b future hl ha hb hag
  have hsec := section_dist ht hl ha hb hag
  have hstep (k : ℕ) :
      dist (time h (a (slot future k))) (time h (b (slot future k))) ≤
        L * sectionCost * Table.rate ^ k := by
    rw [mul_assoc]
    exact (htime h hh _ (mem_boxes ha _) _ (mem_boxes hb _)).trans
      (mul_le_mul_of_nonneg_left (hsec k) hL)
  obtain ⟨δ, hδ, hd⟩ := phase_limit (mul_nonneg hL sectionCost_nonneg) hstep
  have hd' (k : ℕ) : dist (discrepancy h a b future k) δ ≤ A :=
    (hd k).trans (mul_le_of_le_one_right hA (pow_le_one₀ rate_pos.le rate_lt_one.le))
  refine ⟨δ, ?_, hδ, fun k => (hd k).trans
    (mul_le_mul_of_nonneg_right hAK (pow_nonneg rate_pos.le _)), ?_⟩
  · have h0 := hd' 0
    have hd0 : |discrepancy h a b future 0| ≤ M := by
      cases future
      · have hc (u : ℤ → Point) : clock h u (-1) + time h (u (-1)) = 0 := by
          rw [← clock_succ, neg_add_cancel, clock_zero]
        change |clock h b (-1) - clock h a (-1)| ≤ M
        rw [abs_le]
        have hwa := hw h hh _ (mem_boxes ha (-1))
        have hwb := hw h hh _ (mem_boxes hb (-1))
        constructor <;> linarith only [hc a, hc b, hm, hwa.1, hwa.2, hwb.1, hwb.2]
      · simpa [discrepancy, slot] using hM.le
    rw [Real.dist_eq] at h0
    rw [abs_le] at hd0 h0
    exact le_trans (abs_le.mpr (by constructor <;>
      linarith only [hd0.1, hd0.2, h0.1, h0.2])) hK
  · intro t htn
    obtain ⟨k, hs, hgt⟩ := covering (a := a) (h := h) hm
      (fun n => hw h hh _ (mem_boxes ha n)) future htn
    have hs' : |directed future t + δ - clock h b (slot future k)| ≤ M + A := by
      have he := hd' k
      rw [Real.dist_eq, discrepancy, abs_le] at he
      rw [abs_le] at hs ⊢
      constructor <;> linarith only [he.1, he.2, hs.1, hs.2]
    refine (flight_dist (hp h hh) ha hb hag (hpath h hh)
      (hs.trans (le_add_of_nonneg_right hA)) hs').trans ?_
    calc
      _ ≤ P * max (sectionCost * Table.rate ^ k) (A * Table.rate ^ k) :=
        mul_le_mul_of_nonneg_left (max_le_max (hsec k) (hd k)) hP
      _ = B * Table.rate ^ k := by
        rw [← max_mul_of_nonneg _ _ (pow_nonneg rate_pos.le _), ← mul_assoc]
      _ ≤ B * (Real.exp (-(decay M) * t) / Table.rate) :=
        mul_le_mul_of_nonneg_left (decay_bound hM hgt) hB
      _ = B / Table.rate * Real.exp (-(decay M) * t) := by ring
      _ ≤ K * Real.exp (-(decay M) * t) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Limiting phase and exponential physical tracking at fixed frequencies. -/
theorem asymptotic (hh : 0 < h 0) (ht : Planar.Tested (returnMap h))
    (hl : Itinerary.Path l) (ha : SectionOrbit (returnMap h) l a)
    (hb : SectionOrbit (returnMap h) q b) (hag : Agrees future l q) :
    ∃ δ K ν : ℝ, 0 ≤ K ∧ 0 < ν ∧ |δ| ≤ K ∧
      Tendsto (discrepancy h a b future) atTop (𝓝 δ) ∧
      (∀ k, dist (discrepancy h a b future k) δ ≤ K * Table.rate ^ k) ∧
      Shadows h future (a 0) (b 0) δ K ν := by
  obtain ⟨K, ν, hK, hν, he⟩ := uniform_asymptotic (H := {h}) isCompact_singleton
    (by simpa using hh)
  obtain ⟨δ, hδ⟩ := he h (mem_singleton _) ht hl ha hb hag
  exact ⟨δ, K, ν, hK, hν, hδ⟩

theorem Shadows.tendsto {u w : Point} {δ K ν : ℝ} (hs : Shadows h future u w δ K ν)
    (hν : 0 < ν) :
    Tendsto (fun t => dist (path h u (directed future t))
      (path h w (directed future t + δ))) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => K * Real.exp (-ν * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hν))).const_mul K
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop 0).mono hs) he

theorem same_past (σ τ : ℤ → Word) :
    Agrees false (Itinerary.splice (labels σ) (labels τ)) (labels σ) := by
  intro n hn
  exact ite_eq_left hn

theorem same_future (σ τ : ℤ → Word) :
    Agrees true (Itinerary.splice (labels σ) (labels τ)) (labels τ) := by
  intro n hn
  exact ite_eq_right (not_lt.mpr hn)

/-- Both asymptotic tracks use the same physical solution through the splice.
The phases can differ because the flight times on the two tails need not match. -/
theorem asymptotic_splice (hh : 0 < h 0) (ht : Planar.Tested (returnMap h))
    {σ τ : ℤ → Word} {z : ℤ → Point}
    (ha : SectionOrbit (returnMap h) (labels σ) a)
    (hb : SectionOrbit (returnMap h) (labels τ) b)
    (hz : SectionOrbit (returnMap h) (Itinerary.splice (labels σ) (labels τ)) z) :
    ∃ δ₁ δ₂ K ν : ℝ, 0 ≤ K ∧ 0 < ν ∧ |δ₁| ≤ K ∧ |δ₂| ≤ K ∧
      Shadows h false (z 0) (a 0) δ₁ K ν ∧ Shadows h true (z 0) (b 0) δ₂ K ν := by
  obtain ⟨K, ν, hK, hν, he⟩ := uniform_asymptotic (H := {h}) isCompact_singleton
    (by simpa using hh)
  have hp := Itinerary.path_splice σ τ
  obtain ⟨d, hd, _, _, hs⟩ := he h (mem_singleton _) ht hp hz ha (same_past σ τ)
  obtain ⟨e, he', _, _, hs'⟩ := he h (mem_singleton _) ht hp hz hb (same_future σ τ)
  exact ⟨d, e, K, ν, hK, hν, hd, he', hs, hs'⟩

end Kirchhoff.Certificate.FlightTails
