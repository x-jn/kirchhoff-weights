module

public import Kirchhoff.Slow.PairedMatching

@[expose] public section

/-!
# Physical errors throughout both replacements

A word in progress is compared with the continuous point at the start of
that word. After the last word of a stay, the comparison uses the full
prescribed duration, including the small time removed by rounding. The
same constants work for both letters, all three routes and all integer
hit indices.
-/

noncomputable section

namespace Kirchhoff.Slow.Estimate.Route.Input

open Kirchhoff.Itinerary Kirchhoff.Certificate.Symbolic
open Matching Increments Discretize
open Filter
open scoped Topology

set_option maxRecDepth 4096

variable {I : Input} {c f : ContDiffBump (0 : ℝ)} {V : FastTable}
  {T : HitTable} {ε m C J M R : ℝ}

/-- Sample of the piecewise continuous limiting solution. The partition,
block origins and durations are fixed by the nominal data and ε. -/
def sample (I : Input) {ε : ℝ} (he : I.Fits ε) (r : Route) (i : ℤ) : Point :=
  let s := partition I.W I.connection.nonempty he r
  prefixPoint I.A I.W ε (I.blockList r (s.block i)) (s.offset i) (I.origin r (s.block i))

namespace Prepared

variable (P : I.Prepared c f V T ε m C J)

/-- The planar error in the original section, with the certified frame bound. -/
theorem fast_error (r : Route) (i : ℤ) :
    ‖(P.physical r i).1 - chart (I.path ε r i) (I.base ε r i)‖ ≤ 19/20 * (m * ε^2) := by
  have hz := ((P.solution r).1.norm_coe_le_norm i).trans (P.box r).1
  have h := dist_chart_le (I.path ε r i) ((P.solution r).1 i + I.base ε r i) (I.base ε r i)
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left hz (by norm_num))

theorem slow_error (r : Route)
    (hR : ∀ k, ‖I.origin r k‖ ≤ R)
    (hM : I.cap (threshold I.A R) ≤ M) (ht : 180 * ε * M ≤ 1)
    (hb : ∀ k, Checks I.A I.W I.γ ε M ((P.system r).pull k) 0
      (I.blockList r k) (I.origin r k)) (i : ℤ) :
    ‖(P.physical r i).2 - unphase (I.sample P.fits r i)‖ ≤
      (prefixBound I.α I.L I.β I.H I.p M I.γ + 2*m*Real.exp (J*I.time)) * ε := by
  let S := P.system r
  let k := S.blocks.block i
  let n := S.blocks.offset i
  have he := P.small.pos
  have hs := P.small.le_one
  have hn : n ≤ Schedule.hits I.W ε (I.blockList r k) := by
    have h : n < S.blocks.length k := S.blocks.offset_lt i
    rw [(I.aligned c f V T P.fits r).length k] at h
    exact h.le
  have hq := script_positive I.connection I.α_pos I.L_pos I.β_pos I.L_lt_H r k
  have hm : threshold I.A R (I.blockList r k) ≤ M :=
    (le_maxThree _ _ _ _ _ _ r k).trans hM
  have H := prefix_error he hs I.γ_nonneg I.γ_lt ht hq hm (hR k) (hb k) hn
  rw [slice_origin] at H
  have href : ‖S.slowAt ε 0 i - I.sample P.fits r i‖ ≤
      prefixBound I.α I.L I.β I.H I.p M I.γ * ε := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_maxThree I.α I.L I.β I.H I.p (prefixCost M I.γ) r k) he.le)
    change ‖S.visit ε 0 k n - _‖ ≤ _
    simp only [Matching.System.visit, Matching.System.advance, Prod.fst_zero, Prod.snd_zero,
      FunLike.coe_zero, Pi.zero_apply, add_zero]
    exact H
  have hbox := (P.bounds r).displacement he.le hs (P.box r) i
  rw [P.physical_eq, unphase, unphase, add_sub_add_right_eq_sub,
    ← map_sub, reflectVelocity_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (S.slowAt ε 0 i) _).trans
    ((add_le_add hbox href).trans_eq (by ring))

end Prepared


/-- A single slow error constant works as the detuning varies and even
when the actual solutions change with the word counts. -/
theorem Eligible.precision (h : I.Eligible c f V T) (m J : ℝ) :
    ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {C} (P : I.Prepared c f V T ε m C J) (r : Route) (i : ℤ),
      ‖(P.physical r i).2 - unphase (I.sample P.fits r i)‖ ≤ B * ε := by
  obtain ⟨R,hR,hr⟩ := h.covers
  obtain ⟨d,hd,D,_,hT⟩ := uniform_cutTable (T := T) (R := I.R) (c := c)
    (fun i a ha => h.smooth i a (ha.trans (h.room.trans f.rIn_lt_rOut).le))
  let M := max (budget I.R D) (I.cap (threshold I.A R))
  have ht : Continuous (fun e : ℝ => 180 * e * M) := by fun_prop
  refine ⟨prefixBound I.α I.L I.β I.H I.p M I.γ + 2*m*Real.exp (J*I.time), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    ht.continuousWithinAt.eventually (gt_mem_nhds (by simp : 180 * (0 : ℝ) * M < 1))]
    with ε hd' ht' C P r i
  exact P.slow_error r (hR r) (le_max_right _ _) (le_of_lt ht')
    (h.checks P.fits hR hr hT (le_of_lt hd') (le_max_left _ _) r) i

end Kirchhoff.Slow.Estimate.Route.Input


namespace Kirchhoff.Slow.Chain.Pattern

open Cascade Itinerary Certificate.Symbolic Increments Filter
open scoped Topology

set_option maxRecDepth 4096

variable {w : AllRows} {ε : ℝ}

theorem Paired.fast_error (D : Paired w ε) (j : Letter) (r : Estimate.Route) (i : ℤ) :
    ‖(D.value j r i).1 - w.orbit ((WordSolvers.input w j).σ ε r) i‖ ≤
      19/20 * (D.m * ε^2) := by
  have h := (D.solution j).fast_error r i
  let σ := (WordSolvers.input w j).σ ε r
  change ‖(D.value j r i).1 - chart (labels σ i) (coords (labels σ i) (w.orbit σ i))‖ ≤ _ at h
  rw [chart_coords] at h
  exact h

/-- Both estimates in physical coordinates, for the same trajectories. -/
def Paired.Accurate (D : Paired w ε) (B : ℝ) : Prop :=
  ∀ (j : Letter) (r : Estimate.Route) (i : ℤ),
    ‖(D.value j r i).1 - w.orbit ((WordSolvers.input w j).σ ε r) i‖ ≤ B * ε^2 ∧
    ‖(D.value j r i).2 - unphase ((WordSolvers.input w j).sample (D.solution j).fits r i)‖ ≤ B * ε

/-- The comparison is uniform over the six two-sided hit sequences.
Both limiting plans are selected before taking ε small. -/
theorem paired_precise (w : AllRows) :
    ∃ B > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ D : Paired w ε, D.Accurate B := by
  obtain ⟨b,_,m,hm,C,J,hP⟩ := WordSolvers.eventually_matched w offset 1
  choose A hA using fun j => ((b j).eligible (offset j)).precision m (J j)
  obtain ⟨R,hR⟩ := (Set.finite_range A).bddAbove
  let B := max (19/20*m) R
  have hG := eventually_all.mpr fun j =>
    WordSolvers.flight_landing_near_eventually w j (b j).c m
  refine ⟨B,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  filter_upwards [prepare w, hP, (WordSolvers.eventually_fits w m).filter_mono
    nhdsWithin_le_nhds, hG, eventually_all.mpr hA] with ε hε hr hf hg ha
  let D : Paired w ε := ⟨hε,b,m,hm,C,J,hf,hr,fun j => hg j (hr j).toPrepared⟩
  refine ⟨D, fun j r i => ⟨?_, ?_⟩⟩
  · exact (D.fast_error j r i).trans
      ((mul_assoc _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  · exact (ha j (D.solution j) r i).trans
      (mul_le_mul_of_nonneg_right ((hR (Set.mem_range_self j)).trans (le_max_right _ _))
        (D.solution j).small.pos.le)

end Kirchhoff.Slow.Chain.Pattern
