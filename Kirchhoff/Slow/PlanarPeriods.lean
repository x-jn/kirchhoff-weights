module

public import Kirchhoff.Slow.PlanarMarks
public import Kirchhoff.Slow.TailCuts
public import Kirchhoff.Dynamics.SampledInverse
public import Kirchhoff.Dynamics.SignedProfiles
public import Kirchhoff.Certificate.ArcBounds

@[expose] public section

/-!
# Grouping planar links by full physical periods

Sampled indices are multiples of the doubled periods in elementary
hits. The signs cancel separately on each side of the splice.
-/

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Kirchhoff.Slow.Chain.PlanarPeriods

set_option maxRecDepth 4096

open Certificate Certificate.Symbolic Itinerary Planar
open Nearby (wordMap wordSigns wordDuration returnMap)
open BilateralFlight (orientation orientation_succ)
open FlightTails (clock clock_succ)
open TailCuts

variable {h : Nearby.Freq} {p q : ℤ → Node} {a b z : ℤ → Plane} {m n : ℕ}

def atHit (p : ℤ → Node) (d : ℤ) (j : ℤ) := p (d + j)

theorem orbit_atHit (hz : SectionOrbit (returnMap h) p z) (d : ℤ) :
    SectionOrbit (returnMap h) (atHit p d) (fun j => z (d+j)) := by
  change SectionOrbit (returnMap h) (fun j => p (d+j)) (fun j => z (d+j))
  simpa only [add_comm d] using hz.shift d

theorem signs_atHit (p : ℤ → Node) (d : ℤ) (k : ℕ) :
    orientation p (d+k) = orientation p d * wordSigns (atHit p d) k := by
  induction k with
  | zero => simp [wordSigns]
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, orientation_succ, ih,
      Nearby.wordSigns_succ, mul_assoc]
    rfl

theorem signs_congr (he : ∀ i : ℕ, i < m → p i = q i) :
    wordSigns p m = wordSigns q m := by
  unfold wordSigns
  exact Finset.prod_congr rfl fun j hj => congrArg _ (he j (Finset.mem_range.mp hj))


theorem word_congr (h : Nearby.Freq) (he : ∀ i : ℕ, i < m → p i = q i) :
    wordMap h p m = wordMap h q m ∧ wordDuration h p m = wordDuration h q m := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨hm, ht⟩ := ih (fun i hi => he i (by omega))
    simp only [wordMap, wordDuration, hm, ht, he m (by omega), and_self]

theorem two_signs (hp : Function.Periodic p (m : ℤ)) :
    wordSigns p (2*m) = 1 := by
  have hh (r : ℕ) : wordSigns p (m+r) = wordSigns p m * wordSigns p r := by
    induction r with
    | zero => simp [wordSigns]
    | succ r ih =>
      rw [← add_assoc, Nearby.wordSigns_succ, Nearby.wordSigns_succ, ih, Nat.cast_add,
        show p ((m : ℤ) + r) = p r by rw [add_comm, hp r], mul_assoc]
  rw [two_mul, hh]
  ext i
  rw [Pi.mul_apply, ← sq, Nearby.wordSigns_sq, Pi.one_apply]

theorem two_duration (ha : Shadow (returnMap h) p a m) :
    wordDuration h p (2*m) (a 0) = fullTime h a m := by
  rw [Nearby.wordDuration_eq_sum ha.orbit, fullTime, FlightTails.clock_nat, two_mul,
    Finset.sum_range_add, two_mul]
  simp only [Nat.cast_add, add_comm (m : ℤ), show ∀ j, a (j + (m : ℤ)) = a j from ha.periodic]

theorem duration_atHit (hz : SectionOrbit (returnMap h) p z) (d : ℤ) (k : ℕ) :
    wordDuration h (atHit p d) k (z d) = clock h z (d+k) - clock h z d := by
  have hw (j : ℕ) : wordMap h (atHit p d) j (z d) = z (d+j) := by
    simpa only [add_zero] using Nearby.wordMap_eq (orbit_atHit hz d) j
  induction k with
  | zero => simp [wordDuration]
  | succ k ih =>
    simp only [wordDuration, hw, ih, Nat.cast_succ, ← add_assoc, clock_succ]
    ring


/-- Hit at the marked phase of copy number k, in either direction. -/
def index (m : ℕ) (k : ℤ) := k * ((2*m : ℕ) : ℤ)

@[simp] theorem index_zero (m : ℕ) : index m 0 = 0 := zero_mul _

theorem index_step (m : ℕ) (k : ℤ) :
    index m (k+1) = index m k + ((2*m : ℕ) : ℤ) := by
  simp [index, add_mul]

theorem index_mono (hm : 0 < m) : StrictMono (index m) :=
  fun _ _ h => mul_lt_mul_of_pos_right h (by positivity)

theorem index_period {α : Type*} {f : ℤ → α} (hp : Function.Periodic f (m : ℤ))
    (k j : ℤ) : f (index m k + j) = f j := by
  rw [add_comm, index, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  simpa only [Int.cast_id] using hp.int_mul (k*2) j

theorem index_left (hp : Function.Periodic p (m : ℤ)) {k : ℤ} (hk : k < 0)
    (q : ℤ → Node) (i : ℕ) (hi : i < 2*m) :
    atHit (splice p q) (index m k) i = p i := by
  have hm : 0 < m := by omega
  have hle := (index_mono hm).monotone (show k+1 ≤ 0 by omega)
  rw [index_step, index_zero] at hle
  rw [atHit, splice, ite_eq_left (by omega), index_period hp]

theorem index_right (hq : Function.Periodic q (n : ℤ)) {k : ℤ} (hk : 0 ≤ k)
    (p : ℤ → Node) (i : ℕ) (_hi : i < 2*n) :
    atHit (splice p q) (index n k) i = q i := by
  have hge : 0 ≤ index n k := mul_nonneg hk (by positivity)
  rw [atHit, splice, ite_eq_right (by omega), index_period hq]


theorem orientation_left (hp : Function.Periodic p (m : ℤ)) (q : ℤ → Node)
    (k : ℤ) (hk : k ≤ 0) :
    orientation (splice p q) (index m k) = 1 := by
  have aux (j : ℕ) : orientation (splice p q) (index m (-(j : ℤ))) = 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := signs_atHit (splice p q) (index m (-((j+1 : ℕ) : ℤ))) (2*m)
      rw [← index_step, show -((j+1 : ℕ) : ℤ) + 1 = -(j : ℤ) by omega, ih,
        signs_congr (index_left hp (k := -((j+1 : ℕ) : ℤ)) (by omega) q),
        two_signs hp, mul_one] at hs
      exact hs.symm
  simpa only [show -((-k).toNat : ℤ) = k by omega] using aux (-k).toNat

theorem orientation_right (hq : Function.Periodic q (n : ℤ)) (p : ℤ → Node)
    (k : ℤ) (hk : 0 ≤ k) :
    orientation (splice p q) (index n k) = 1 := by
  have aux (j : ℕ) : orientation (splice p q) (index n j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, index_step, signs_atHit, ih,
        signs_congr (index_right hq (k := j) (by omega) p), two_signs hq, one_mul]
  simpa only [Int.toNat_of_nonneg hk] using aux k.toNat


/-- The two periods may have widely different lengths. -/
def grid (hm : 0 < m) (hn : 0 < n) : Grid where
  left := index m
  right := index n
  l := 2*m
  r := 2*n
  hl := by omega
  hr := by omega
  left_step := index_step m
  right_step := index_step n

theorem left_limit (ha : Shadow (returnMap h) p a m)
    (hz : Tendsto (fun i => z i - a i) atBot (𝓝 0)) :
    Tendsto (fun i => z (index m i)) atBot (𝓝 (a 0)) := by
  have hl : Tendsto (index m) atBot atBot := (grid ha.pos ha.pos).left_limit
  have he (i : ℤ) : a (index m i) = a 0 := by
    simpa only [add_zero] using index_period ha.periodic i 0
  simpa only [Function.comp_apply, he, sub_add_cancel, zero_add] using
    (hz.comp hl).add_const (a 0)

theorem right_limit (hb : Shadow (returnMap h) q b n)
    (hz : Tendsto (fun i => z i - b i) atTop (𝓝 0)) :
    Tendsto (fun i => z (index n i)) atTop (𝓝 (b 0)) := by
  have hr : Tendsto (index n) atTop atTop := (grid hb.pos hb.pos).right_limit
  have he (i : ℤ) : b (index n i) = b 0 := by
    simpa only [add_zero] using index_period hb.periodic i 0
  simpa only [Function.comp_apply, he, sub_add_cancel, zero_add] using
    (hz.comp hr).add_const (b 0)


theorem elapsed_eq (hz : SectionOrbit (returnMap h) p z) (d : ℤ) (k : ℕ) :
    elapsed (fun i => Nearby.time h (z i)) d k = wordDuration h (atHit p d) k (z d) := by
  simpa only [elapsed, add_zero] using (Nearby.wordDuration_eq_sum (orbit_atHit hz d) k).symm

theorem left_period (hh : 0 < h 0) (ha : Shadow (returnMap h) p a m)
    (hz : SectionOrbit (returnMap h) (splice p q) z)
    (hl : Tendsto (fun i => z (index m i)) atBot (𝓝 (a 0))) :
    Tendsto (fun i => elapsed (fun j => Nearby.time h (z j)) (index m i) (2*m))
      atBot (𝓝 (fullTime h a m)) := by
  have hc := ((Nearby.word_fixed_smooth hh ha.orbit (2*m)).2.continuousAt.tendsto).comp hl
  rw [two_duration ha] at hc
  apply hc.congr'
  filter_upwards [eventually_lt_atBot (0 : ℤ)] with i hi
  rw [elapsed_eq hz, (word_congr h (index_left ha.code hi q)).2]
  rfl


theorem right_period (hh : 0 < h 0) (hb : Shadow (returnMap h) q b n)
    (hz : SectionOrbit (returnMap h) (splice p q) z)
    (hr : Tendsto (fun i => z (index n i)) atTop (𝓝 (b 0))) :
    Tendsto (fun i => elapsed (fun j => Nearby.time h (z j)) (index n i) (2*n))
      atTop (𝓝 (fullTime h b n)) := by
  have hc := ((Nearby.word_fixed_smooth hh hb.orbit (2*n)).2.continuousAt.tendsto).comp hr
  rw [two_duration hb] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with i hi
  rw [elapsed_eq hz, (word_congr h (index_right hb.code hi p)).2]
  rfl

variable {e : Fin 2 → ℝ}

/-- A single initial sign convention on the physical connection. -/
def embedding (e : Fin 2 → ℝ) (w : Plane) : Modal.State (Fin 2) :=
  Modal.reflectPairs e (Physical.initial w)

/-- The accumulated signs in a non-sampled elementary chart. -/
def charts (e : Fin 2 → ℝ) (p : ℤ → Node) (i : ℤ) :=
  embedding (e * orientation p i)

theorem charts_left (e : Fin 2 → ℝ) (hp : Function.Periodic p (m : ℤ)) (q : ℤ → Node) :
    ∀ᶠ i in atBot, charts e (splice p q) (index m i) = embedding e := by
  filter_upwards [eventually_le_atBot (0 : ℤ)] with i hi
  rw [charts, orientation_left hp q i hi, mul_one]

theorem charts_right (e : Fin 2 → ℝ) (hq : Function.Periodic q (n : ℤ)) (p : ℤ → Node) :
    ∀ᶠ i in atTop, charts e (splice p q) (index n i) = embedding e := by
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with i hi
  rw [charts, orientation_right hq p i hi, mul_one]


theorem signed_hits (he : ∀ i, e i ^ 2 = 1) (hh : 0 < h 0)
    (ht : Tested (returnMap h)) (hp : Itinerary.Path p) (hz : SectionOrbit (returnMap h) p z) :
    Modal.HitGerms (1 / 2000) h (fun i => returnMap h (p i)) z
      (charts e p) (fun _ => Nearby.time h) := by
  refine ⟨hz.2, fun i => (ht.differentiableAt hp hz i).continuousAt,
    fun i => (Nearby.time_fixed_smooth hh (hz.inBox i)).1.continuousAt, fun i => ?_⟩
  have hb : z i ∈ Physical.domain := (hz.inBox i).x_pos
  have hs (j : Fin 2) : (e * orientation p i) j ^ 2 = 1 := by
    rw [Pi.mul_apply, mul_pow, he, BilateralFlight.orientation_sq, one_mul]
  filter_upwards [Physical.domain_open.eventually_mem hb] with w hw
  rw [charts, embedding, Modal.flow_reflect hs]
  change Modal.reflectPairs _ (Nearby.G ((h,w), Nearby.time h w)) = _
  rw [(Nearby.first_return_valid hh (p i) hw).1, ← Modal.reflect_mul, mul_assoc,
    charts, embedding, orientation_succ]

theorem derivative_bound (hh : 0 < h 0) :
    ∃ R : ℝ, ∀ i : Node, ∀ y ∈ Physical.inputBox i, ‖fderiv ℝ (returnMap h i) y‖ ≤ R := by
  have hb (i : Node) : ContinuousOn (fderiv ℝ (returnMap h i)) (Physical.inputBox i) := by
    intro y hy
    have hc : ContDiffAt ℝ ∞ (returnMap h i) y :=
      (Nearby.returnMap_smooth (h := h) (z := y) (i := i) (full := true) hh hy).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (hc.continuousAt_fderiv (by simp)).continuousWithinAt
  choose R hR using fun i => (Physical.compact_inputBox i).exists_bound_of_continuousOn (hb i)
  obtain ⟨C, hC⟩ := (Set.finite_range R).bddAbove
  exact ⟨C, fun i y hy => (hR i y hy).trans (hC (Set.mem_range_self _))⟩

end Kirchhoff.Slow.Chain.PlanarPeriods
