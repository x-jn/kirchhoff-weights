module

public import Weights.SlowPhysical
public import Weights.SlowMarks
public import Kirchhoff.Slow.PhysicalError

@[expose] public section

/-!
# The same paired trajectories satisfy both uniform sign tests

The cutoff radii are fixed before the detuning is restricted. We retain
the original six error estimates. The selection of cutoffs and the
comparison adapt Jianuo Xu's proof in Kirchhoff.Slow.PhysicalError
(CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Hyperbolic Modal Cascade Filter Slow Slow.Chain Slow.Chain.Pattern
open scoped Topology
open Slow.ArcWord (side)
open Slow.TripleFlight (initial times clock Orbit)
open Slow.Estimate (Route)
open Certificate.Symbolic (AllRows)
open Paired (ordering nodes pastHits futureHits)
open Itinerary (Word labels start)

set_option maxRecDepth 4096

variable {w : AllRows} {ε : ℝ} {D : Paired w ε}

def aperture (c : ContDiffBump (0 : ℝ)) : ℝ :=
  c.rIn + ‖((Real.pi / 2, 0) : Hyperbolic.Plane)‖

def Covered (D : Paired w ε) : Prop :=
  ∀ j, Uniform (ordering j) (side j) (offset j) (aperture (D.cutoff j).c) ε

theorem paired_covered (w : AllRows) :
    ∃ B > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ D : Paired w ε, D.Accurate B ∧ Covered D := by
  obtain ⟨b,_,m,hm,C,J,hP⟩ := WordSolvers.eventually_matched w offset 1
  choose A hA using fun j => ((b j).eligible (offset j)).precision m (J j)
  obtain ⟨R,hR⟩ := (Set.finite_range A).bddAbove
  let B := max (19/20*m) R
  have hG := eventually_all.mpr fun j =>
    WordSolvers.flight_landing_near_eventually w j (b j).c m
  have hU := eventually_all.mpr fun j =>
    eventually_uniform w (ordering j) (side j) (offset j) (aperture (b j).c)
  refine ⟨B,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  filter_upwards [prepare w, hP, (WordSolvers.eventually_fits w m).filter_mono
    nhdsWithin_le_nhds, hG, eventually_all.mpr hA, hU.filter_mono nhdsWithin_le_nhds]
    with ε hε hr hf hg ha hu
  let D : Paired w ε := ⟨hε,b,m,hm,C,J,hf,hr,fun j => hg j (hr j).toPrepared⟩
  refine ⟨D, fun j r i => ⟨?_, ?_⟩, hu⟩
  · exact (D.fast_error j r i).trans
      ((mul_assoc _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  · exact (ha j (D.solution j) r i).trans
      (mul_le_mul_of_nonneg_right ((hR (Set.mem_range_self j)).trans (le_max_right _ _))
        (D.solution j).small.pos.le)

theorem inside (D : Paired w ε) (j : Letter) (r : Route) {c : ℤ → Word}
    (hc : nodes w ε j r = labels c) :
    Inside c (aperture (D.cutoff j).c) (D.value j r) := by
  refine ⟨fun i => ?_, WordSolvers.physical_aperture (D.solution j) r⟩
  rw [← hc]
  have hp := WordSolvers.position_le (D.solution j) D.fits r i
  rw [add_comm] at hp
  unfold Paired.value
  rw [(D.solution j).physical_eq]
  exact Certificate.Symbolic.chart_inBox hp

theorem tested_F (ε : ℝ) :
    tested (ordering .F) (side .F) (offset .F) ε = dilation ε * (18/5) := by
  rw [tested, freq_kept]
  change (1 + ε ^ 2) * (18/5 + ε ^ 2 * 0) = (1 + ε ^ 2) * (18/5)
  ring

theorem tested_G (ε : ℝ) :
    tested (ordering .G) (side .G) (offset .G) ε = 1 := by
  rw [tested, freq_kept]
  change (1 + -(ε ^ 2) / (1 + ε ^ 2)) * (1 + ε ^ 2 * 1) = 1
  have h : 1 + ε ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem detune_F (D : Paired w ε) : 0 < detune (side .F) ε :=
  sq_pos_of_pos D.choices.positive

theorem detune_G (D : Paired w ε) : detune (side .G) ε < 0 := by
  change -(ε ^ 2) / (1 + ε ^ 2) < 0
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos D.choices.positive)) (by positivity)

theorem start_issuer (j : Letter) :
    start (fun _ => low j) 1 = (pastHits j : ℤ) := by
  simpa using Itinerary.start_succ (fun _ => low j) 0

theorem start_receiver (w : AllRows) (ε : ℝ) (j : Letter) :
    start (alternating j (highCount w ε j) (lowCount w ε j))
      ((highCount w ε j + lowCount w ε j : ℕ) : ℤ) = (futureHits w ε j : ℤ) := by
  rw [Nat.cast_add, start_alternating, futureHits, cycle_cast]


theorem Covered.left (hu : Covered D) (M : Marks w ε D.endpoints) :
    2 < |marked M 0 (dilation ε * (18/5))| := by
  let c : ℤ → Word := fun _ => low .F
  have hc : nodes w ε .F .issuer = labels c := Paired.first_code .F
  have hi := inside D .F .issuer hc
  have ho := D.triple_orbit .F .issuer
  rw [hc] at ho
  have hs : start c ((1 : ℕ) : ℤ) = (pastHits .F : ℤ) := by
    rw [Nat.cast_one]
    exact start_issuer .F
  have he := trace_many hi ho (hu .F) w (detune_F D) (by decide : 0 < 1) hs
    (D.issuer_periodic .F).eq
  rw [tested_F] at he
  rw [marked_left D M (ordering .F)]
  exact he.trans_le (le_abs_self _)

theorem Covered.right (hu : Covered D) (M : Marks w ε D.endpoints) :
    2 < |marked M 1 (dilation ε * (18/5))| := by
  let c := alternating .F (highCount w ε .F) (lowCount w ε .F)
  have hc : nodes w ε .F .receiver = labels c := Paired.last_code .F
  have hi := inside D .F .receiver hc
  have ho := D.triple_orbit .F .receiver
  rw [hc] at ho
  have hk := add_pos (D.choices.counts .F).1 (D.choices.counts .F).2
  have he := trace_many hi ho (hu .F) w (detune_F D) hk (start_receiver w ε .F)
    (D.receiver_periodic .F).eq
  rw [tested_F] at he
  rw [marked_right D M (ordering .F)]
  exact he.trans_le (le_abs_self _)

theorem Covered.elliptic (hu : Covered D) (M : Marks w ε D.endpoints) :
    |marked M 2 1| < 2 := by
  let c : ℤ → Word := fun _ => low .G
  have hc : nodes w ε .G .issuer = labels c := Paired.first_code .G
  have hi := inside D .G .issuer hc
  have ho := D.triple_orbit .G .issuer
  rw [hc] at ho
  have he := trace_one hi ho (hu .G) w (detune_G D) (start_issuer .G)
    (D.issuer_periodic .G).eq
  rw [tested_G] at he
  rw [marked_next D M (ordering .G)]
  exact he

theorem Covered.free (hu : Covered D) :
    ∀ v : Hyperbolic.Plane,
      let p := fun t => passiveTransfer Flight.β
        (TripleFlight.freq (ordering .F) (side .F) (offset .F) ε)
        (initial (ordering .F) (side .F) ε (D.value .F .connecting 0))
        (dilation ε * (18/5)) t v
      Tendsto p atBot (𝓝 0) → Tendsto p atTop (𝓝 0) → v = 0 := by
  let c := (WordSolvers.input w .F).σ ε .connecting
  have hc : nodes w ε .F .connecting = labels c := rfl
  have hi := inside D .F .connecting hc
  have ho := D.triple_orbit .F .connecting
  rw [hc] at ho
  obtain ⟨d,_,hd,ht⟩ := D.time_bounds .F
  have he := no_decay hi ho (hu .F) w (detune_F D) hd (fun i => (ht .connecting i).1)
  rw [tested_F] at he
  exact he

end Kirchhoff.Weights.WordTransfer
