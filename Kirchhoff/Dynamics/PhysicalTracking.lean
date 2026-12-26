module

public import Kirchhoff.Slow.TripleFlight

@[expose] public section

/-!
# Exponential tracking of physical three-mode trajectories

Compare two hit sequences with a fixed integer displacement on a common
tail. The orientation at the first common hit determines the constant
reflection of the endpoint. Taking the limit of the clock difference
fixes the phase. A bounded-time estimate for the physical flow converts
exponential tracking in hit number to exponential tracking in real time.
-/

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Kirchhoff.Slow.TripleFlight

open Certificate.FlightTails (directed slot Agrees)
open Itinerary (Node)
open PhysicalLift

/-- The direction in which the tail is traversed. -/
def tail (future : Bool) : Filter ℤ := if future then atTop else atBot

variable {future : Bool} {m M C r μ : ℝ} {τ υ : ℤ → ℝ} {d : ℤ}

theorem slot_tendsto (future : Bool) (d : ℤ) :
    Tendsto (fun k => d + slot future k) atTop (tail future) := by
  cases future
  · apply tendsto_atBot.mpr
    intro a
    filter_upwards [eventually_ge_atTop (d-a).toNat] with k hk
    simp only [slot, Bool.false_eq_true, ↓reduceIte]
    omega
  · apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (a-d).toNat] with k hk
    simp only [slot, ↓reduceIte]
    omega

private def elapsed (τ : ℤ → ℝ) (future : Bool) (k : ℕ) : ℝ :=
  if future then clock τ k else -clock τ (-(k : ℤ))

private theorem elapsed_zero : elapsed τ future 0 = 0 := by simp [elapsed]

theorem clock_translate (τ : ℤ → ℝ) (d n : ℤ) :
    clock τ (d+n) = clock τ d + clock (fun i => τ (d+i)) n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, clock_succ, ih, clock_succ, add_assoc]
  | pred i ih =>
    have ha := clock_succ τ (d + (-(i : ℤ) - 1))
    have hb := clock_succ (fun j => τ (d+j)) (-(i : ℤ) - 1)
    rw [add_assoc, sub_add_cancel] at ha
    rw [sub_add_cancel] at hb
    linarith

private theorem elapsed_succ (τ : ℤ → ℝ) (future : Bool) (k : ℕ) :
    elapsed τ future (k+1) = elapsed τ future k + τ (slot future k) := by
  cases future
  · have hs := clock_succ τ (-(k : ℤ) - 1)
    rw [sub_add_cancel] at hs
    simp only [elapsed, slot, Bool.false_eq_true, ↓reduceIte, Nat.cast_add_one, neg_add]
    rw [← sub_eq_add_neg, hs]
    ring
  · simp [elapsed, slot, clock_succ]

private theorem elapsed_bounds (hw : ∀ n, m ≤ τ n ∧ τ n ≤ M)
    (future : Bool) (k : ℕ) :
    (k : ℝ) * m ≤ elapsed τ future k ∧ elapsed τ future k ≤ k * M := by
  induction k with
  | zero => simp [elapsed_zero]
  | succ k ih =>
    rw [elapsed_succ, Nat.cast_add_one, add_mul, one_mul, add_mul, one_mul]
    exact ⟨add_le_add ih.1 (hw _).1, add_le_add ih.2 (hw _).2⟩

/-- A hit in the common half-line is at bounded time distance, and its
index grows at least linearly with elapsed time. -/
theorem cover_slot (hm : 0 < m) (hw : ∀ n, m ≤ τ n ∧ τ n ≤ M)
    (future : Bool) {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, |directed future t - clock τ (slot future k)| ≤ M ∧
      t ≤ ((k : ℝ) + 1) * M := by
  classical
  have hx : ∃ k : ℕ, t ≤ elapsed τ future (k+1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / m)
    refine ⟨n, le_trans ?_ (elapsed_bounds hw future _).1⟩
    rw [Nat.cast_add_one, add_mul, one_mul]
    linarith only [(div_lt_iff₀ hm).mp hn, hm]
  let k := Nat.find hx
  have hi : t ≤ elapsed τ future (k+1) := Nat.find_spec hx
  have lo : elapsed τ future k ≤ t := by
    by_cases hzero : k = 0
    · simpa [hzero, elapsed_zero] using ht
    · have hn : ¬ t ≤ elapsed τ future (k-1+1) :=
        Nat.find_min hx (show k-1 < k by omega)
      rw [Nat.sub_add_cancel (by omega)] at hn
      exact (lt_of_not_ge hn).le
  refine ⟨k, ?_, ?_⟩
  · have hs := (hw (slot future k)).2
    have he := elapsed_succ τ future k
    cases future
    · change |-t - clock τ (-(k : ℤ) - 1)| ≤ M
      have hj : elapsed τ false (k+1) = -clock τ (-(k : ℤ)-1) := by
        simp [elapsed, sub_eq_add_neg, add_comm]
      rw [abs_le]
      constructor <;> linarith only [hj, hi, lo, he, hs]
    · change |t - clock τ (k : ℤ)| ≤ M
      have hj : elapsed τ true k = clock τ (k : ℤ) := rfl
      rw [abs_le]
      constructor <;> linarith only [hj, hi, lo, he, hs]
  · simpa only [Nat.cast_add_one] using hi.trans (elapsed_bounds hw future (k+1)).2

/-- Signed displacement of the two clocks, sampled at the selected
outgoing hit of each flight. -/
def phaseDifference (τ υ : ℤ → ℝ) (future : Bool) (k : ℕ) : ℝ :=
  clock υ (slot future k) - clock τ (slot future k)

theorem phase_converges (hr : 0 < r) (hr' : r < 1) (hC : 0 ≤ C)
    (hd : ∀ k, dist (τ (slot future k)) (υ (slot future k)) ≤ C * r ^ k) :
    ∃ δ : ℝ, Tendsto (phaseDifference τ υ future) atTop (𝓝 δ) ∧
      ∀ k, dist (phaseDifference τ υ future k) δ ≤ C / (1 - r) * r ^ k := by
  have hu (k : ℕ) :
      dist (phaseDifference τ υ future k) (phaseDifference τ υ future (k+1)) ≤
        C * r ^ k := by
    cases future
    · have hstep (v : ℤ → ℝ) :
          clock v (slot false k) =
            clock v (slot false (k+1)) + v (slot false (k+1)) := by
        rw [← clock_succ, show slot false (k+1) + 1 = slot false k by simp [slot]; omega]
      rw [phaseDifference, phaseDifference, hstep τ, hstep υ, Real.dist_eq,
        show ∀ x y z w : ℝ, x + y - (z + w) - (x - z) = y - w by intros; ring,
        ← Real.dist_eq, dist_comm]
      refine (hd (k+1)).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr.le _) hr'.le
    · rw [phaseDifference, phaseDifference,
        show slot true (k+1) = slot true k + 1 by simp [slot],
        clock_succ, clock_succ, Real.dist_eq,
        show ∀ x y z w : ℝ, x - z - (x + y - (z + w)) = w - y by intros; ring,
        ← Real.dist_eq]
      exact hd k
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C hr' hu)
  refine ⟨δ, hδ, fun k => ?_⟩
  rw [div_mul_eq_mul_div]
  exact dist_le_of_le_geometric_of_tendsto r C hr' hu hδ k

/-- Finitely many early hits can be included without changing the
geometric rate, even when the common segment starts away from zero. -/
theorem geometric_slots (d : ℤ) {g : ℤ → ℝ} (hμ : 0 < μ) (hC : 0 ≤ C)
    (hg : ∀ᶠ n in tail future, g n ≤ C * Real.exp (-μ * |(n : ℝ)|)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, g (d + slot future k) ≤ B * Real.exp (-μ) ^ k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((slot_tendsto future d).eventually hg)
  let R (k : ℕ) := g (d + slot future k) / Real.exp (-μ) ^ k
  obtain ⟨A, hA⟩ := ((Set.finite_Iio N).image R).bddAbove
  refine ⟨max A (C * Real.exp (μ * |(d : ℝ)|)), le_max_of_le_right (by positivity), ?_⟩
  intro k
  by_cases hk : k < N
  · rw [← div_le_iff₀ (by positivity : 0 < Real.exp (-μ) ^ k)]
    exact (hA (mem_image_of_mem R hk)).trans (le_max_left ..)
  refine (hN k (le_of_not_gt hk)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
  rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have hs : (k : ℝ) ≤ |(↑(slot future k) : ℝ)| := by
    cases future
    · simp only [slot, Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_neg,
        Int.cast_natCast, Int.cast_one]
      exact le_trans (by linarith : (k : ℝ) ≤ -(-(k : ℝ)-1)) (neg_le_abs _)
    · simp [slot]
  have ht : (k : ℝ) ≤ |(↑(d + slot future k) : ℝ)| + |(d : ℝ)| := by
    refine le_trans ?_ (abs_sub _ _)
    simpa using hs
  linarith only [mul_le_mul_of_nonneg_left ht hμ.le]

private theorem rate_bound {k : ℕ} {t : ℝ} (hM : 0 < M) (hr : 0 < r) (hr' : r < 1)
    (ht : t ≤ ((k : ℝ) + 1) * M) :
    r ^ k ≤ Real.exp (-(-Real.log r / M) * t) / r := by
  apply (le_div_iff₀ hr).2
  have hs : ((k : ℝ) + 1) * Real.log r ≤ -(-Real.log r / M) * t := by
    calc
      _ ≤ t / M * Real.log r :=
        mul_le_mul_of_nonpos_right ((div_le_iff₀ hM).mpr ht) (Real.log_neg hr hr').le
      _ = _ := by ring
  have he := Real.exp_le_exp.mpr hs
  rw [← Nat.cast_add_one, Real.exp_natCast_mul, Real.exp_log hr, pow_succ] at he
  exact he

section Flow

open Modal

variable {ι : Type*} [Fintype ι] {β : ℝ} {f : ι → ℝ} {u v : State ι}

private theorem flow_window (β : ℝ) (f : ι → ℝ) (u v : State ι) (T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b s t : ℝ, |s-a| ≤ T → |t-b| ≤ T →
      dist (flow β f u s) (flow β f v t) ≤
        L * max (dist (flow β f u a) (flow β f v b)) (dist (s-a) (t-b)) := by
  let R (x : State ι) := energy β x + β ^ 2 + (β - 1) ^ 2 + 1
  let K := Metric.closedBall (0 : State ι) (max (R u) (R v))
  have hm (x : State ι) (t : ℝ) (hx : R x ≤ max (R u) (R v)) : flow β f x t ∈ K := by
    unfold K
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_energy_bound β _).trans (by rw [energy_flow]; exact hx)
  have hc : IsCompact (K ×ˢ Icc (-T) T) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hs : LocallyLipschitz (fun z : State ι × ℝ => flow β f z.1 z.2) :=
    ((contDiff_flow_state_time β f).of_le (show (1 : WithTop ENat) ≤ ∞ by simp)).locallyLipschitz
  obtain ⟨L, hL⟩ := hs.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  refine ⟨L, L.coe_nonneg, fun a b s t hs' ht' => ?_⟩
  have he := hL.dist_le_mul (x := (flow β f u a, s-a)) (y := (flow β f v b, t-b))
    ⟨hm u a (le_max_left ..), abs_le.mp hs'⟩ ⟨hm v b (le_max_right ..), abs_le.mp ht'⟩
  simpa only [Prod.dist_eq, ← flow_add, add_sub_cancel] using he

/-- The two origins of time may differ. The offset is included in the
limiting phase, and also in the compact interval for the comparison flow. -/
theorem track_hits {a : ℝ} (hm : 0 < m) (hw : ∀ n, m ≤ τ n ∧ τ n ≤ M)
    (hr : 0 < r) (hr' : r < 1) (hC : 0 ≤ C)
    (hd : ∀ k : ℕ,
      dist (flow β f u (a + clock τ (slot future k)))
        (flow β f v (clock υ (slot future k))) ≤ C * r ^ k ∧
      dist (τ (slot future k)) (υ (slot future k)) ≤ C * r ^ k) :
    ∃ δ K ν : ℝ, 0 ≤ K ∧ 0 < ν ∧ ∀ t : ℝ, 0 ≤ t →
      dist (flow β f u (directed future t)) (flow β f v (directed future t + δ)) ≤
        K * Real.exp (-ν * t) := by
  obtain ⟨δ, _, hδ⟩ := phase_converges hr hr' hC (fun k => (hd k).2)
  let A := C / (1-r)
  have hA : 0 ≤ A := div_nonneg hC (sub_nonneg.mpr hr'.le)
  have hM := (hm.trans_le (hw 0).1).trans_le (hw 0).2
  obtain ⟨L, hL, hLip⟩ := flow_window β f u v (M + |a| + A)
  let B := L * max C A
  have hB : 0 ≤ B := mul_nonneg hL (le_max_of_le_left hC)
  refine ⟨δ-a, B/r, -Real.log r/M, div_nonneg hB hr.le,
    div_pos (neg_pos.mpr (Real.log_neg hr hr')) hM, ?_⟩
  intro t ht
  obtain ⟨k, hs, htk⟩ := cover_slot hm hw future ht
  let i := slot future k
  let s := directed future t
  have h₁ : |s - (a + clock τ i)| ≤ M + |a| := by
    rw [show s - (a + clock τ i) = s - clock τ i - a by ring]
    exact (abs_sub _ _).trans (add_le_add_left hs _)
  have h₂ : dist (s - (a + clock τ i)) (s + (δ-a) - clock υ i) ≤ A * r ^ k := by
    rw [Real.dist_eq, show s - (a + clock τ i) - (s + (δ-a) - clock υ i) =
      phaseDifference τ υ future k - δ by unfold phaseDifference i; ring, ← Real.dist_eq]
    exact hδ k
  have h₃ : |s + (δ-a) - clock υ i| ≤ M + |a| + A := by
    have he := h₂.trans (mul_le_of_le_one_right hA (pow_le_one₀ hr.le hr'.le))
    rw [Real.dist_eq, abs_le] at he
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, he.1, he.2]
  refine (hLip _ _ _ _ (h₁.trans (le_add_of_nonneg_right hA)) h₃).trans ?_
  calc
    _ ≤ L * max (C * r ^ k) (A * r ^ k) :=
      mul_le_mul_of_nonneg_left (max_le_max (hd k).1 h₂) hL
    _ = B * r ^ k := by rw [← max_mul_of_nonneg _ _ (pow_nonneg hr.le _), ← mul_assoc]
    _ ≤ B * (Real.exp (-(-Real.log r/M)*t) / r) :=
      mul_le_mul_of_nonneg_left (rate_bound hM hr hr' htk) hB
    _ = _ := by ring

end Flow

section Sign

variable {σ : Order} {s : Section.Side} {l q : ℤ → Node}
  {β : ℝ} {f : Fin 3 → ℝ} {x y : ℤ → Triple}

/-- Translation of the code carries the cumulative reflection at the
origin of the shifted tail. -/
theorem orientation_translate (σ : Order) (s : Section.Side) (l : ℤ → Node) (d n : ℤ) :
    orientation σ s l (d+n) =
      orientation σ s l d * orientation σ s (fun i => l (d+i)) n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, orientation_succ, ih, orientation_succ, mul_assoc]
  | pred k ih =>
    let i := -(k : ℤ) - 1
    have hj : i + 1 = -(k : ℤ) := sub_add_cancel _ _
    have hs := orientation_succ σ s l (d+i)
    have ht := orientation_succ σ s (fun j => l (d+j)) i
    rw [add_assoc, hj, ih] at hs
    rw [hj] at ht
    rw [ht, ← mul_assoc] at hs
    funext j
    exact mul_right_cancel₀ (show signs σ s (l (d+i)) j ≠ 0 by
      intro hzero
      have hsq := signs_sq σ s (l (d+i)) j
      simp [hzero] at hsq)
      (congrFun hs.symm j)

private theorem reflect_bound {e : Fin 3 → ℝ} (he : ∀ j, e j ^ 2 = 1)
    (z w : Triple) : dist (Modal.reflectPairs e z) (Modal.reflectPairs e w) ≤ dist z w := by
  have aux (u v : Fin 3 → ℝ) :
      dist (fun j => e j * u j) (fun j => e j * v j) ≤ dist u v := by
    apply (dist_pi_le_iff dist_nonneg).2
    intro j
    rcases sq_eq_one_iff.mp (he j) with hj | hj
    · simpa only [hj, one_mul] using dist_le_pi_dist u v j
    · simpa only [hj, neg_one_mul, dist_neg_neg] using dist_le_pi_dist u v j
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le_max (aux z.1 w.1) (aux z.2 w.2)

theorem orientation_agrees (σ : Order) (s : Section.Side)
    (hag : Agrees future (fun n => l (d+n)) q) (k : ℕ) :
    orientation σ s l (d + slot future k) =
      orientation σ s l d * orientation σ s q (slot future k) := by
  rw [orientation_translate]
  exact congrArg (fun e : Fin 2 → ℝ => orientation σ s l d * (e ∘ source σ s))
    (Certificate.FlightTails.same_orientation hag k)

/-- Synchronization with the signed endpoint at displacement d. Only
eventual exponential bounds are used. The comparison holds from time
zero onward on the requested half-line. -/
theorem Signed.tracking (ha : Signed σ s l β f x τ) (hb : Signed σ s q β f y υ)
    (hag : Agrees future (fun n => l (d+n)) q)
    (hm : 0 < m) (hw : ∀ n, m ≤ τ n ∧ τ n ≤ M) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hd : ∀ᶠ n in tail future,
      dist (x n) (y (n-d)) ≤ C * Real.exp (-μ * |(n : ℝ)|) ∧
      dist (τ n) (υ (n-d)) ≤ C * Real.exp (-μ * |(n : ℝ)|)) :
    ∃ δ K ν : ℝ, 0 ≤ K ∧ 0 < ν ∧ ∀ t : ℝ, 0 ≤ t →
      dist (Modal.flow β f (x 0) (directed future t))
        (Modal.flow β f (Modal.reflectPairs (orientation σ s l d) (y 0))
          (directed future t + δ)) ≤ K * Real.exp (-ν * t) := by
  let g (n : ℤ) := max (dist (x n) (y (n-d))) (dist (τ n) (υ (n-d)))
  obtain ⟨B, hB, hbound⟩ := geometric_slots d (g := g) hμ hC
    (future := future) (hd.mono fun _ hnd => max_le hnd.1 hnd.2)
  refine track_hits (a := clock τ d) (τ := fun n => τ (d+n)) (υ := υ) hm
    (fun n => hw (d+n)) (Real.exp_pos (-μ)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ))
    hB ?_
  intro k
  have h := hbound k
  dsimp only [g] at h
  rw [add_sub_cancel_left] at h
  refine ⟨?_, (le_max_right _ _).trans h⟩
  rw [← clock_translate, ha.lift_hit,
    Modal.flow_reflect (orientation_sq _ _ _ _), hb.lift_hit, ← Modal.reflect_mul,
    ← orientation_agrees σ s hag k]
  exact (reflect_bound (orientation_sq _ _ _ _) _ _).trans ((le_max_left _ _).trans h)

end Sign

end Kirchhoff.Slow.TripleFlight
