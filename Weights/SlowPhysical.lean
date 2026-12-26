module

public import Weights.SlowCocycle
public import Weights.SlowWords

@[expose] public section

/-!
# Matrix products at lift times

The reflection at an elementary hit changes both frames by the same
sign. Thus the product for the list of independently certified arcs equals
the transfer in the single physical frame, even at cuts.
-/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Modal Hyperbolic Slow
open Itinerary hiding Point
open Slow.Section (Side)
open Slow.PhysicalLift (Order)
open Slow.Coordinates (Point)
open Slow.TripleFlight (initial freq Orbit times clock clock_succ clock_zero orientation_sq)
open Certificate.Symbolic (AllRows)

def track (σ : Order) (s : Side) (r ε : ℝ) (x : ℤ → Point) (m n : ℤ) :=
  segment Flight.β (freq σ s r ε) (initial σ s ε (x 0)) (kept σ) (detune s ε)
    (clock (times s r ε x) m) (clock (times s r ε x) n)

variable {σ : Order} {s : Side} {r B ε : ℝ} {x : ℤ → Point} {c : ℤ → Word}
  (h : Inside c B x) (ho : Orbit s r ε (labels c) x)

include h ho

theorem track_area (σ : Order) (m n : ℤ) : Area (track σ s r ε x m n) :=
  segment_area _ _ _ (h.mode_ne ho σ 0) _ _

theorem track_mul (σ : Order) (m n k : ℤ) :
    track σ s r ε x n k ∘ track σ s r ε x m n = track σ s r ε x m k :=
  segment_mul _ _ _ (h.mode_ne ho σ 0) _ _ _

theorem track_step (σ : Order) (n : ℤ) :
    act (detune s ε) (entries σ s r ε (x n)) = track σ s r ε x n (n+1) := by
  have hh := (ho.signed σ).lift_hit n
  simp only [Function.comp_apply] at hh
  rw [entries, act_arcEntries (h.mode_ne ho σ n), track, segment, clock_succ,
    add_sub_cancel_left, hh]
  exact (asMatrix_reflect _ _ _ (orientation_sq σ s (labels c) n) _ _ _).symm

theorem track_block (σ : Order) (m : ℤ) (n : ℕ) :
    act (detune s ε) (block σ s r ε x m n) = track σ s r ε x m (m+n) := by
  induction n with
  | zero =>
    rw [block, product, act_unit, Nat.cast_zero, add_zero, track,
      segment_refl _ _ _ (h.mode_ne ho σ 0)]
  | succ n ih =>
    change act (detune s ε) (combine (detune s ε) (entries σ s r ε (x (m+n)))
      (block σ s r ε x m n)) = _
    rw [act_combine, ih, track_step h ho, track_mul h ho, Nat.cast_succ, add_assoc]

theorem track_word (σ : Order) (k : ℤ) :
    act (detune s ε) (block σ s r ε x (start c k) (c k).hits) =
      track σ s r ε x (start c k) (start c (k+1)) := by
  rw [start_succ, track_block h ho]

theorem positive_word (hu : Uniform σ s r B ε) (w : AllRows) (he : 0 < detune s ε) (k : ℤ) :
    Positive (track σ s r ε x (start c k) (start c (k+1))) := by
  have ha := track_area h ho σ (start c k) (start c (k+1))
  rw [← track_word h ho] at ha ⊢
  exact (hu.word w h k).positive ha he

theorem elliptic_word (hu : Uniform σ s r B ε) (w : AllRows) (he : detune s ε < 0) :
    0 < tr (track σ s r ε x 0 (start c 1)) ∧ tr (track σ s r ε x 0 (start c 1)) < 2 := by
  have ht := track_word h ho σ 0
  rw [start_zero, zero_add] at ht
  have ha := track_area h ho σ 0 (start c 1)
  rw [← ht] at ha ⊢
  exact (hu.word w h 0).elliptic ha he

theorem positive_many (hu : Uniform σ s r B ε) (w : AllRows) (he : 0 < detune s ε)
    {k : ℕ} (hk : 0 < k) : Positive (track σ s r ε x 0 (start c k)) := by
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    simpa using positive_word h ho hu w he 0
  | succ k _ ih =>
    have ha := (positive_word h ho hu w he k).comp ih
    rw [track_mul h ho] at ha
    simpa only [Nat.cast_succ] using ha


def tested (σ : Order) (s : Side) (r ε : ℝ) : ℝ :=
  (1 + detune s ε) * freq σ s r ε (kept σ)

theorem trace_doubled (σ : Order) {n : ℤ} (hn : x n = x 0) :
    tr (passiveTransfer Flight.β (freq σ s r ε) (initial σ s ε (x 0))
      (tested σ s r ε) (2 * clock (times s r ε x) n)) =
    tr (track σ s r ε x 0 n ∘ track σ s r ε x 0 n) := by
  have hp := (ho.signed σ).lift_hit n
  simp only [Function.comp_apply, hn] at hp
  rw [track, clock_zero]
  exact signed_square _ _ _ (h.mode_ne ho σ 0) (orientation_sq σ s (labels c) n) hp

theorem trace_many (hu : Uniform σ s r B ε) (w : AllRows) (he : 0 < detune s ε)
    {k : ℕ} (hk : 0 < k) {n : ℤ} (hs : start c k = n) (hn : x n = x 0) :
    2 < tr (passiveTransfer Flight.β (freq σ s r ε) (initial σ s ε (x 0))
      (tested σ s r ε) (2 * clock (times s r ε x) n)) := by
  have hm := positive_many h ho hu w he hk
  rw [hs] at hm
  rw [trace_doubled h ho σ hn]
  exact (hm.comp hm).trace_gt

theorem trace_one (hu : Uniform σ s r B ε) (w : AllRows) (he : detune s ε < 0)
    {n : ℤ} (hs : start c 1 = n) (hn : x n = x 0) :
    |tr (passiveTransfer Flight.β (freq σ s r ε) (initial σ s ε (x 0))
      (tested σ s r ε) (2 * clock (times s r ε x) n))| < 2 := by
  have hm := elliptic_word h ho hu w he
  rw [hs] at hm
  rw [trace_doubled h ho σ hn, trace_square (track_area h ho _ _ _)]
  exact abs_lt.mpr ⟨by linarith [sq_pos_of_pos hm.1],
    by nlinarith [sq_lt_sq₀ hm.1.le (by norm_num : (0:ℝ) ≤ 2) |>.mpr hm.2]⟩

omit h ho in
theorem start_atTop (c : ℤ → Word) : Filter.Tendsto (start c) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun n => ?_
  filter_upwards [Filter.eventually_ge_atTop (max n 0)] with k hk
  have he := start_sub_le c ((le_max_right _ _).trans hk)
  rw [start_zero] at he
  omega

omit h ho in
theorem start_atBot (c : ℤ → Word) : Filter.Tendsto (start c) Filter.atBot Filter.atBot := by
  refine Filter.tendsto_atBot.mpr fun n => ?_
  filter_upwards [Filter.eventually_le_atBot (min n 0)] with k hk
  have he := start_sub_le c (hk.trans (min_le_right _ _))
  rw [start_zero] at he
  omega

open Filter
open scoped Topology

theorem no_decay (hu : Uniform σ s r B ε) (w : AllRows) (he : 0 < detune s ε)
    {d : ℝ} (hd : 0 < d) (ht : ∀ i, d ≤ times s r ε x i) (v : Plane)
    (hl : Tendsto (fun t => passiveTransfer Flight.β (freq σ s r ε) (initial σ s ε (x 0))
      (tested σ s r ε) t v) atBot (𝓝 0))
    (hr : Tendsto (fun t => passiveTransfer Flight.β (freq σ s r ε) (initial σ s ε (x 0))
      (tested σ s r ε) t v) atTop (𝓝 0)) :
    v = 0 := by
  by_contra hv
  let t := clock (times s r ε x) ∘ start c
  let q := fun k => mode (kept σ) (flow Flight.β (freq σ s r ε) (initial σ s ε (x 0)) (t k))
  let p := fun k => passiveTransfer Flight.β (freq σ s r ε) (initial σ s ε (x 0))
    (tested σ s r ε) (t k) v
  refine exclude_decay (q := q) (w := p) ?_
    (hl.comp ((TripleFlight.clock_atBot hd ht).comp (start_atBot c)))
    (hr.comp ((TripleFlight.clock_atTop hd ht).comp (start_atTop c)))
  intro k
  have hq : q k ≠ 0 := mode_ne (h.mode_ne ho σ 0) _ _ _
  have hp : p k ≠ 0 := column_ne _ _ hv _ _ _
  have hm := (positive_word h ho hu w he k).increase (read_ne hq hp)
  have hh : track σ s r ε x (start c k) (start c (k+1)) (read (q k) (p k)) =
      read (q (k+1)) (p (k+1)) :=
    segment_apply _ _ _ (h.mode_ne ho σ 0) _ _ _
  rwa [hh] at hm

end Kirchhoff.Weights.WordTransfer
