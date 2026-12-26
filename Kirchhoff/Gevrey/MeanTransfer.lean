module

public import Kirchhoff.Gevrey.Averaging
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Stability and total variation of the actual return means

The estimate compares the coefficients only on their common time interval.
The longer return is allowed to continue to its own stopping time. A moving
reference may change discontinuously between two half-stays. Within each
half-stay only the sum of its local displacements enters the variation bound.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MeanTransfer

open Real Set Finset Averaging

/-- An observed coefficient and the duration of the observation. -/
structure Segment where
  c : ℝ → ℝ
  T : ℝ

namespace Segment

def mean (u : Segment) := if u.T = 0 then u.c 0 else (∫ t in 0..u.T, u.c t) / u.T

def retime (u : Segment) (r : ℝ) : Segment := ⟨fun t => u.c (r*t), u.T/r⟩

/-- The mean is unchanged under a change of generation time units. -/
theorem mean_retime (u : Segment) {r : ℝ} (hr : 0 < r) :
    (u.retime r).mean = u.mean := by
  by_cases ht : u.T = 0
  · simp [mean, retime, ht]
  unfold mean retime
  dsimp
  rw [ite_eq_right (div_ne_zero ht hr.ne'), ite_eq_right ht,
    intervalIntegral.integral_comp_mul_left u.c hr.ne', mul_zero, mul_div_cancel₀ _ hr.ne',
    smul_eq_mul]
  field_simp

theorem duration_mul_mean (u : Segment) : u.T * u.mean = ∫ t in 0..u.T, u.c t := by
  by_cases ht : u.T = 0
  · simp [ht]
  rw [mean, ite_eq_right ht, mul_div_cancel₀ _ ht]

structure Bounded (M : ℝ) (u : Segment) : Prop where
  time : 0 ≤ u.T
  continuous : Continuous u.c
  bound : ∀ t ∈ Icc 0 u.T, |u.c t| ≤ M

/-- A joint error bound for time and coefficient. -/
structure Close (u v : Segment) (e : ℝ) : Prop where
  duration : |u.T - v.T| ≤ e
  coeff : ∀ t ∈ Icc 0 (min u.T v.T), |u.c t - v.c t| ≤ e

variable {M d e : ℝ} {u v : Segment}

theorem Bounded.M_nonneg (h : Bounded M u) : 0 ≤ M :=
  (abs_nonneg _).trans (h.bound 0 (left_mem_Icc.mpr h.time))

theorem Bounded.restrict (h : Bounded M u) {T : ℝ} (ht : 0 ≤ T) (hu : T ≤ u.T) :
    Bounded M ⟨u.c,T⟩ :=
  ⟨ht, h.continuous, fun t h' => h.bound t ⟨h'.1,h'.2.trans hu⟩⟩

theorem integral_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, |f t| ≤ M) : |∫ t in a..b, f t| ≤ M * (b-a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := f) (C := M) (by
      intro t ht
      rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      exact hf t (Ioc_subset_Icc_self ht))
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h

theorem Bounded.mean_le (h : Bounded M u) : |u.mean| ≤ M := by
  rcases h.time.eq_or_lt with ht | ht
  · rw [mean, ite_eq_left ht.symm]
    exact h.bound 0 (left_mem_Icc.mpr h.time)
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [← abs_of_pos ht, ← abs_mul, duration_mul_mean, abs_of_pos ht, mul_comm]
  simpa only [sub_zero] using integral_bound h.time h.bound

theorem same_duration {f g : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T)
    (hf : Continuous f) (hg : Continuous g) (he : ∀ t ∈ Icc 0 T, |f t - g t| ≤ e) :
    |(Segment.mk f T).mean - (Segment.mk g T).mean| ≤ e := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    simpa only [mean, ite_true] using he 0 (left_mem_Icc.mpr ht)
  apply (mul_le_mul_iff_right₀ h).mp
  rw [← abs_of_pos h, ← abs_mul, abs_of_pos h, mul_sub]
  rw [show T * (Segment.mk f T).mean = _ from duration_mul_mean ⟨f,T⟩,
    show T * (Segment.mk g T).mean = _ from duration_mul_mean ⟨g,T⟩]
  dsimp
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    mul_comm T]
  simpa only [sub_zero] using integral_bound (f := fun t => f t - g t) ht he

/-- Stopping a continuous bounded coefficient early changes its mean by
at most twice the supremum times the relative lost time. -/
theorem Bounded.time_change (h : Bounded M u) {T : ℝ} (ht : 0 ≤ T)
    (hu : T ≤ u.T) (hd : 0 < d) (hd' : d ≤ u.T) :
    |(Segment.mk u.c T).mean - u.mean| ≤ 2 * M / d * |T - u.T| := by
  let v : Segment := ⟨u.c,T⟩
  have hv : Bounded M v := h.restrict ht hu
  have he : u.T * (v.mean - u.mean) = (u.T-T) * v.mean - ∫ t in T..u.T, u.c t := by
    have hint := intervalIntegral.integral_add_adjacent_intervals
      (h.continuous.intervalIntegrable 0 T (μ := MeasureTheory.volume))
      (h.continuous.intervalIntegrable T u.T)
    have hv' : T * v.mean = ∫ t in 0..T, u.c t := v.duration_mul_mean
    rw [mul_sub, u.duration_mul_mean, ← hint, ← hv']
    ring
  have hi := integral_bound (f := u.c) (M := M) hu
    (fun t ht' => h.bound t ⟨ht.trans ht'.1, ht'.2⟩)
  change |v.mean - u.mean| ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm _ d, abs_sub_comm T u.T,
    abs_of_nonneg (sub_nonneg.mpr hu)]
  calc
    _ ≤ u.T * |v.mean - u.mean| := mul_le_mul_of_nonneg_right hd' (abs_nonneg _)
    _ = |(u.T-T) * v.mean - ∫ t in T..u.T, u.c t| := by
      rw [← he, abs_mul, abs_of_nonneg h.time]
    _ ≤ |(u.T-T) * v.mean| + |∫ t in T..u.T, u.c t| := abs_sub _ _
    _ ≤ (u.T-T) * M + M * (u.T-T) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
      exact add_le_add (mul_le_mul_of_nonneg_left hv.mean_le (sub_nonneg.mpr hu)) hi
    _ = _ := by ring

/-- No lower bound on the shorter duration is necessary. -/
theorem Bounded.mean_sub_le (hu : Bounded M u) (hv : Bounded M v)
    (hd : 0 < d) (hmax : d ≤ max u.T v.T)
    (he : ∀ t ∈ Icc 0 (min u.T v.T), |u.c t - v.c t| ≤ e) :
    |u.mean - v.mean| ≤ e + 2 * M / d * |u.T - v.T| := by
  rcases le_total u.T v.T with h | h
  · rw [min_eq_left h] at he
    rw [max_eq_right h] at hmax
    exact (abs_sub_le _ (Segment.mk v.c u.T).mean _).trans
      (add_le_add (same_duration hu.time hu.continuous hv.continuous he)
        (hv.time_change hu.time h hd hmax))
  · rw [min_eq_right h] at he
    rw [max_eq_left h] at hmax
    rw [add_comm, abs_sub_comm u.T]
    apply (abs_sub_le _ (Segment.mk u.c v.T).mean _).trans
    rw [abs_sub_comm u.mean]
    exact add_le_add (hu.time_change hv.time h hd hmax)
      (same_duration hv.time hu.continuous hv.continuous he)

def factor (M d : ℝ) := 1 + 2 * M / d

theorem Close.mean_le (h : Close u v e) (hu : Bounded M u) (hv : Bounded M v)
    (hd : 0 < d) (hmax : d ≤ max u.T v.T) :
    |u.mean - v.mean| ≤ factor M d * e := by
  have hm := hu.M_nonneg
  apply (hu.mean_sub_le hv hd hmax h.coeff).trans
  rw [factor, add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.duration (by positivity))

end Segment

def observe (u : Arc) : Segment := ⟨u.c, u.T⟩

@[simp] theorem mean_observe (u : Arc) : (observe u).mean = u.mean := rfl

theorem observe_bounded {u : Arc} {M : ℝ} (h : Arc.Valid M u) :
    Segment.Bounded M (observe u) := by
  refine ⟨h.time, h.continuous, ?_⟩
  intro t ht
  have hb := h.bound t ht
  rw [show (observe u).c t = u.c t from rfl, abs_of_pos (hb.pos h.one)]
  exact hb.2


/-- Tags identify successive half-stays. A central flight may be assigned
to the half-stay ending there, at depth zero. -/
structure Layout where
  tag : ℕ → ℕ
  depth : ℕ → ℕ

structure Layout.Valid (r : Layout) (m n : ℕ) : Prop where
  bounded : ∀ i ≤ n, r.tag i < m
  ordered : ∀ i < n, r.tag i ≤ r.tag (i+1)
  unique : ∀ i ≤ n, ∀ j ≤ n, r.tag i = r.tag j → r.depth i = r.depth j → i = j

/-- Uniform constants shared by every generation, including the total
tube error and the total motion of the slow parameters. -/
structure Parameters where
  M : ℝ
  d : ℝ
  μ : ℝ
  C : ℝ
  L : ℝ
  tube : ℝ
  travel : ℝ
  pieces : ℕ
  positive : 1 ≤ M
  margin : 0 < d
  exponent : 0 < μ
  comparison : 0 ≤ C
  dependence : 0 ≤ L
  tube_nonneg : 0 ≤ tube
  travel_nonneg : 0 ≤ travel

/-- Reference coefficients and durations may vary from one return to the next. -/
structure Guide where
  reference : ℕ → Segment
  drift : ℕ → ℝ
  δ : ℝ

def decay (μ : ℝ) (k : ℕ) := Real.exp (-μ * k)

def geometric (μ : ℝ) := (1 - Real.exp (-μ))⁻¹

/-- Sufficient estimates on a trial table, before any matching. -/
structure Follows (p : Parameters) (r : Layout) (g : Guide) (u : ℕ → Segment) (n : ℕ) : Prop where
  bounded : ∀ i ≤ n, Segment.Bounded p.M (g.reference i)
  margin : ∀ i ≤ n, p.d ≤ (g.reference i).T
  tracking : ∀ i ≤ n, Segment.Close (u i) (g.reference i)
    (p.C * (decay p.μ (r.depth i) + g.δ))
  motion : ∀ i < n, r.tag i = r.tag (i+1) →
    Segment.Close (g.reference (i+1)) (g.reference i) (p.L * g.drift i)
  drift_nonneg : ∀ i < n, 0 ≤ g.drift i
  drift_sum : (∑ i ∈ range n, g.drift i) ≤ p.travel
  width : 0 ≤ g.δ
  tube_sum : ↑(n+1) * g.δ ≤ p.tube

namespace Parameters

theorem Mpos (p : Parameters) : 0 < p.M := zero_lt_one.trans_le p.positive

theorem factor_nonneg (p : Parameters) : 0 ≤ Segment.factor p.M p.d := by
  have hm := p.Mpos
  have hd := p.margin
  unfold Segment.factor
  positivity

def mismatchCost (p : Parameters) :=
  Segment.factor p.M p.d * p.C * (p.pieces * geometric p.μ + p.tube)

def referenceCost (p : Parameters) :=
  2 * p.M * p.pieces + Segment.factor p.M p.d * p.L * p.travel

def variationCost (p : Parameters) := p.referenceCost + 2 * p.mismatchCost

theorem variationCost_nonneg (p : Parameters) : 0 ≤ p.variationCost := by
  have hm := p.Mpos
  have hf := p.factor_nonneg
  have hc := p.comparison
  have hl := p.dependence
  have hw := p.tube_nonneg
  have ht := p.travel_nonneg
  have hg : 0 < geometric p.μ :=
    inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos p.exponent)))
  unfold variationCost referenceCost mismatchCost
  positivity

end Parameters

variable {p : Parameters} {g : Guide} {r : Layout} {m n : ℕ} {u : ℕ → Segment}

theorem Layout.Valid.sum_decay (h : r.Valid m n) {μ : ℝ} (hμ : 0 < μ) :
    (∑ i ∈ range (n+1), decay μ (r.depth i)) ≤ m * geometric μ := by
  have hmap : ∀ i ∈ range (n+1), r.tag i ∈ range m :=
    fun i hi => mem_range.mpr (h.bounded i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have he := (Real.exp_pos (-μ)).le
  have hl := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _k ∈ range m, geometric μ := by
      apply sum_le_sum
      intro k _
      let s := (range (n+1)).filter (fun i => r.tag i = k)
      have hinj : Set.InjOn r.depth (s : Set ℕ) := by
        intro i hi j hj heq
        obtain ⟨hi', hti⟩ := mem_filter.mp (show i ∈ s from hi)
        obtain ⟨hj', htj⟩ := mem_filter.mp (show j ∈ s from hj)
        exact h.unique i (Nat.le_of_lt_succ (mem_range.mp hi')) j
          (Nat.le_of_lt_succ (mem_range.mp hj')) (hti.trans htj.symm) heq
      have hsum := (summable_geometric_of_lt_one he hl).sum_le_tsum (s.image r.depth)
        (fun _ _ => by positivity)
      rw [sum_image hinj, tsum_geometric_of_lt_one he hl] at hsum
      apply le_trans _ hsum
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      rw [decay, mul_comm, Real.exp_natCast_mul]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The discrepancy of two lists costs at most twice its sum in the
variation of the first list. No monotonicity of the errors is assumed. -/
theorem variation_compare (f b : ℕ → ℝ) (n : ℕ) :
    variation f n ≤ variation b n + 2 * ∑ i ∈ range (n+1), |f i - b i| := by
  have h₁ : (∑ i ∈ range n, |f (i+1) - b (i+1)|) ≤
      ∑ i ∈ range (n+1), |f i - b i| := by
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : (∑ i ∈ range n, |f i - b i|) ≤ ∑ i ∈ range (n+1), |f i - b i| := by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (abs_nonneg _)
  calc
    _ ≤ ∑ i ∈ range n, (|b (i+1) - b i| + |f (i+1) - b (i+1)| + |f i - b i|) := by
      apply sum_le_sum
      intro i _
      have hx := abs_sub_le (f (i+1)) (b (i+1)) (f i)
      have hy := abs_sub_le (b (i+1)) (b i) (f i)
      rw [abs_sub_comm (b i)] at hy
      linarith only [hx,hy]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, variation]
      linarith only [h₁,h₂]

namespace Follows

theorem sum_error (h : Follows p r g u n) (hr : r.Valid p.pieces n)
    (hu : ∀ i ≤ n, Segment.Bounded p.M (u i)) :
    (∑ i ∈ range (n+1), |(u i).mean - (g.reference i).mean|) ≤ p.mismatchCost := by
  have hf := p.factor_nonneg
  have hc := p.comparison
  calc
    _ ≤ ∑ i ∈ range (n+1), Segment.factor p.M p.d * p.C * (decay p.μ (r.depth i) + g.δ) := by
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [mul_assoc]
      exact (h.tracking i hi').mean_le (hu i hi') (h.bounded i hi') p.margin
        ((h.margin i hi').trans (le_max_right ..))
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hr.sum_decay p.exponent) h.tube_sum) (mul_nonneg hf hc)

theorem reference_variation (h : Follows p r g u n) (hr : r.Valid p.pieces n) :
    variation (fun i => (g.reference i).mean) n ≤ p.referenceCost := by
  have hm := p.Mpos
  have hf := p.factor_nonneg
  have hl := p.dependence
  have step : ∀ i < n, |(g.reference (i+1)).mean - (g.reference i).mean| ≤
      2 * p.M * ((r.tag (i+1) : ℝ) - r.tag i) + Segment.factor p.M p.d * p.L * g.drift i := by
    intro i hi
    rcases (hr.ordered i hi).eq_or_lt with he | he
    · rw [he, sub_self, mul_zero, zero_add, mul_assoc]
      exact (h.motion i hi he).mean_le (h.bounded _ hi) (h.bounded i hi.le) p.margin
        ((h.margin i hi.le).trans (le_max_right ..))
    · have h₁ : (1 : ℝ) ≤ (r.tag (i+1) : ℝ) - r.tag i := by
        have ht : (r.tag i : ℝ) + 1 ≤ r.tag (i+1) := by exact_mod_cast he
        linarith
      have h₂ := h.drift_nonneg i hi
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_trans _ (le_mul_of_one_le_right (by positivity) h₁)
      apply (abs_sub _ _).trans
      rw [two_mul]
      exact add_le_add (h.bounded _ hi).mean_le (h.bounded _ hi.le).mean_le
  have ht : (∑ i ∈ range n, ((r.tag (i+1) : ℝ) - r.tag i)) ≤ p.pieces := by
    rw [sum_range_sub (fun i => (r.tag i : ℝ))]
    apply le_trans (sub_le_self _ (by positivity))
    exact_mod_cast (hr.bounded n le_rfl).le
  apply (sum_le_sum (s := range n) (fun i hi => step i (mem_range.mp hi))).trans
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
    (mul_le_mul_of_nonneg_left h.drift_sum (by positivity))

theorem mean_variation (h : Follows p r g u n) (hr : r.Valid p.pieces n)
    (hu : ∀ i ≤ n, Segment.Bounded p.M (u i)) :
    variation (fun i => (u i).mean) n ≤ p.variationCost :=
  (variation_compare _ (fun i => (g.reference i).mean) n).trans
    (add_le_add (h.reference_variation hr)
      (mul_le_mul_of_nonneg_left (h.sum_error hr hu) (by norm_num : (0:ℝ) ≤ 2)))

/-- In the actual-mean norm every generation now has a fixed variation
cost, independent of its length. -/
theorem generation {U : ℕ → Arc} {ρ H : ℝ}
    (h : Follows p r g (fun i => observe (U i)) n) (hr : r.Valid p.pieces n)
    (ha : Chain p.M U n) (hf : ∀ i ≤ n, (U i).ρ ≤ ρ) (hc : ↑(n+1) ≤ H) :
    Distortion ((2 * p.M^2 + 2*p.M + p.M * p.variationCost) * min 1 (ρ * H) +
      8 * p.M^5 * ρ^2 * H) ((U 0).S 0) ((U n).S (U n).T) :=
  ha.byMeans hf hc (h.mean_variation hr (fun i hi => observe_bounded (ha.valid i hi)))

end Follows


/-- Use an intermediate ideal arc on a common interval containing both stops.
It need not have the same stopping time as either of the two compared arcs. -/
theorem Segment.Close.via {a b : Segment} {f : ℝ → ℝ} {T A B e : ℝ}
    (ha : |a.T - T| ≤ A) (hb : |T - b.T| ≤ B)
    (hf : ∀ t ∈ Icc 0 (min a.T b.T), |a.c t - f t| ≤ A)
    (hg : ∀ t ∈ Icc 0 (min a.T b.T), |f t - b.c t| ≤ B) (he : A + B ≤ e) :
    a.Close b e :=
  ⟨(abs_sub_le _ T _).trans ((add_le_add ha hb).trans he),
    fun t ht => (abs_sub_le _ (f t) _).trans ((add_le_add (hf t ht) (hg t ht)).trans he)⟩

/-- A central flight at depth zero can be charged at a fixed cost. -/
theorem Segment.Close.coarse {a b : Segment} {M e : ℝ}
    (ha : a.Bounded M) (hb : b.Bounded M) (hta : a.T ≤ M) (htb : b.T ≤ M)
    (he : 2*M ≤ e) : a.Close b e := by
  rw [two_mul] at he
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg ha.time, abs_of_nonneg hb.time]
    exact (add_le_add hta htb).trans he
  · intro t ht
    exact (abs_sub _ _).trans ((add_le_add (ha.bound _ ⟨ht.1, (le_min_iff.mp ht.2).1⟩)
      (hb.bound _ ⟨ht.1, (le_min_iff.mp ht.2).2⟩)).trans he)

def Layout.shift (r : Layout) (k : ℕ) : Layout :=
  ⟨fun i => r.tag (k+i), fun i => r.depth (k+i)⟩

def Guide.shift (g : Guide) (k : ℕ) : Guide :=
  ⟨fun i => g.reference (k+i), fun i => g.drift (k+i), g.δ⟩

theorem Layout.Valid.subchain (h : r.Valid m n) {k t : ℕ} (hk : k + t ≤ n) :
    (r.shift k).Valid m t := by
  refine ⟨fun i hi => h.bounded (k+i) (by omega),
    fun i hi => h.ordered (k+i) (by omega), ?_⟩
  intro i hi j hj he hd
  exact Nat.add_left_cancel (h.unique (k+i) (by omega) (k+j) (by omega) he hd)

/-- Every partial return list inherits the same bounds, even if it starts
or ends inside a half-stay. -/
theorem Follows.subchain (h : Follows p r g u n) {k t : ℕ} (hk : k + t ≤ n) :
    Follows p (r.shift k) (g.shift k) (fun i => u (k+i)) t := by
  refine ⟨fun i hi => h.bounded (k+i) (by omega), fun i hi => h.margin (k+i) (by omega),
    fun i hi => h.tracking (k+i) (by omega), fun i hi he => h.motion (k+i) (by omega) he,
    fun i hi => h.drift_nonneg (k+i) (by omega), ?_, h.width, ?_⟩
  · have hsub : Finset.Ico k (k+t) ⊆ range n :=
      fun i hi => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 hk)
    apply le_trans _ h.drift_sum
    have he := sum_le_sum_of_subset_of_nonneg (f := g.drift) hsub
      (fun i hi _ => h.drift_nonneg i (mem_range.mp hi))
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at he
    exact he
  · apply le_trans _ h.tube_sum
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) h.width

end Kirchhoff.Gevrey.MeanTransfer

#print axioms Kirchhoff.Gevrey.MeanTransfer.Segment.mean_retime
#print axioms Kirchhoff.Gevrey.MeanTransfer.Segment.Bounded.mean_sub_le
#print axioms Kirchhoff.Gevrey.MeanTransfer.Follows.mean_variation
#print axioms Kirchhoff.Gevrey.MeanTransfer.Follows.generation
#print axioms Kirchhoff.Gevrey.MeanTransfer.Follows.subchain
