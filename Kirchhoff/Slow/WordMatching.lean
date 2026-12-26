module

public import Kirchhoff.Slow.WordInput
public import Kirchhoff.Slow.ArcWord
public import Kirchhoff.Slow.FastFlight
public import Kirchhoff.Slow.FastModel

@[expose] public section

/-!
# Matching on the physical words

The low and high words for each replacement use the prescribed periodic
section points. The fast and slow rows are computed from the very same
first return, in its two endpoint frames. Both apertures can be chosen
before the coefficient of the change in the other frequency.
-/

noncomputable section

namespace Kirchhoff.Slow.WordSolvers

open Kirchhoff.Itinerary Kirchhoff.Cascade
open Certificate.Symbolic Filter Set Metric
open Estimate (Route)
open scoped Topology ContDiff

abbrev fastTable (j : Letter) (δ : ℝ) := FastFlight.T (ArcWord.side j) δ
abbrev slowTable (j : Letter) (δ : ℝ) := ArcWord.table (ArcWord.side j) δ

variable (h : AllRows) (j : Letter)

set_option maxRecDepth 4096 in
/-- Data independent of both detuning and the perturbed itinerary. -/
structure Cutoff where
  c : ContDiffBump (0 : ℝ)
  f : ContDiffBump (0 : ℝ)
  covers : (input h j).Covers c
  room : Certificate.Section.radius < f.rIn
  domain : ∀ i : Node, ∀ w : Point, ‖w‖ ≤ f.rOut →
    chart i w ∈ Certificate.Physical.domain ∧ 0 < Coordinates.sq (chart i w)

set_option maxRecDepth 4096 in
theorem exists_cutoff (A : ℝ) : ∃ b : Cutoff h j, A < b.c.rIn := by
  obtain ⟨c,hc,hA⟩ := (input h j).exists_cover A
  obtain ⟨R,hR,hg⟩ := FastFlight.enlargement
  obtain ⟨f,hf,hf'⟩ := (input h j).exists_fast_cutoff hR
  exact ⟨⟨c,f,hc,hf,fun i w hw => hg i w (hw.trans hf'.le)⟩,hA⟩

variable {h j}

namespace Cutoff

variable (b : Cutoff h j) (δ : ℝ)

set_option maxRecDepth 4096 in
theorem eligible : (input h j).Eligible b.c b.f (fastTable j δ) (slowTable j δ) where
  covers := b.covers
  room := b.room
  smooth := ArcWord.smooth (ArcWord.side j) δ b.domain b.c
  values w n hn y _ := ArcWord.reference h j (select j w) δ n hn (Increments.unphase y)
  lifted := FastFlight.eligible b.c (ArcWord.side j) δ

set_option maxRecDepth 4096 in
theorem prepare_uniform :
    ∃ C ≥ 0, ∃ J ≥ 0, ∀ m > 2 * (bound h * C), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (input h j).Prepared b.c b.f (fastTable j δ) (slowTable j δ) ε m C J :=
  (b.eligible δ).prepare_uniform


set_option maxRecDepth 4096 in
/-- A true first positive hit exists everywhere on the closed product of
the enlarged boxes, for either sign of sufficiently small detuning. -/
theorem good :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ (i : Node) (w y : Point), ‖w‖ ≤ b.f.rIn → ‖y‖ ≤ b.c.rIn →
      Flight.Good (ArcWord.side j) δ (ε, chart i w, Increments.unphase y) := by
  let K := closedBall (0 : Point) b.f.rIn ×ˢ closedBall (0 : Point) b.c.rIn
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine eventually_all.mpr fun i => ?_
  let F := fun p : ℝ × Point × Point => (p.1, chart i p.2.1, Increments.unphase p.2.2)
  have hF : Continuous F := by
    have h := (FastFlight.chart_smooth i).continuous
    unfold F Increments.unphase
    exact continuous_fst.prodMk ((h.comp continuous_snd.fst).prodMk (by fun_prop))
  have hE : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ K,
      Flight.Good (ArcWord.side j) δ (F (ε,p)) := by
    apply hK.eventually_forall_of_forall_eventually
    intro p hp
    have hp' : ‖p.1‖ ≤ b.f.rIn := by simpa [mem_closedBall] using hp.1
    obtain ⟨h₁,h₂⟩ := b.domain i _ (hp'.trans b.f.rIn_lt_rOut.le)
    exact (hF.continuousAt (x := (0,p))).eventually
      (Flight.good_near (ArcWord.side j) δ h₁ h₂ (Increments.unphase p.2))
  exact hE.mono fun _ H w y hw hy => H (w,y)
    ⟨by simpa [mem_closedBall] using hw, by simpa [mem_closedBall] using hy⟩

set_option maxRecDepth 4096 in
/-- The matching and smoothness properties on a single common box. -/
structure Ready (ε m C J : ℝ) : Prop extends
    (input h j).Prepared b.c b.f (fastTable j δ) (slowTable j δ) ε m C J where
  flight : ∀ (i : Node) (w y : Point), ‖w‖ ≤ b.f.rIn → ‖y‖ ≤ b.c.rIn →
    Flight.Good (ArcWord.side j) δ (ε, chart i w, Increments.unphase y)
  smooth : ∀ r (x : Matching.Pair Point Point), Matching.Box ε m x → ∀ i,
    ContDiffAt ℝ 2 ((toPrepared.system r).hit ε i)
      ((toPrepared.system r).point ε x i)


set_option maxRecDepth 4096 in
theorem eventually_ready (m : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ C J,
      (input h j).Prepared b.c b.f (fastTable j δ) (slowTable j δ) ε m C J →
        b.Ready δ ε m C J := by
  obtain ⟨R,hR,d,hd,L,_,hV⟩ := FastFlight.uniform_tube b.c (ArcWord.side j) δ
  obtain ⟨_,_,hB⟩ := Increments.centeredStep_bounds (b.eligible δ).smooth
  have hZ : Continuous (fun e : ℝ => Certificate.Section.radius + m * e ^ 2) := by fun_prop
  filter_upwards [(b.good δ).filter_mono nhdsWithin_le_nhds,
    hB.filter_mono nhdsWithin_le_nhds, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    hZ.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hR : Certificate.Section.radius + m * (0 : ℝ)^2 < R))]
    with ε hg hb he hz C J P
  refine ⟨P,hg,fun r x hx i => ?_⟩
  let I := input h j
  have ha : ‖I.base ε r i‖ ≤ Certificate.Section.radius := (I.orbit (I.σ ε r)).1 i
  have hx' := (x.1.norm_coe_le_norm i).trans hx.1
  exact FastFlight.model_smooth (I := I) rfl P.fits r i (x.1 i)
    ((P.system r).slowAt ε x i) hV (hb _ _ i).1
    (by rw [abs_of_pos P.small.pos]; exact le_of_lt he)
    ((add_le_add ha hx').trans_lt hz)


namespace Ready

variable {b δ} {ε m C J : ℝ} (P : b.Ready δ ε m C J)

set_option maxRecDepth 4096 in
theorem good_at (r : Route) {x : Matching.Pair Point Point} (hx : Matching.Box ε m x)
    (i : ℤ) :
    Flight.Good (ArcWord.side j) δ
      (ε, chart ((input h j).path ε r i) (x.1 i + (input h j).base ε r i),
        Increments.unphase ((P.toPrepared.system r).slowAt ε x i)) := by
  have hu := P.uncut r x hx i
  exact P.flight _ _ _ hu.1.le hu.2.le

set_option maxRecDepth 4096 in
theorem exists_at (r : Route) (i : ℤ) :
    Flight.Exists (ArcWord.side j) δ
      (ε, chart ((input h j).path ε r i)
        ((P.toPrepared.solution r).1 i + (input h j).base ε r i),
        Increments.unphase ((P.toPrepared.system r).slowAt ε (P.toPrepared.solution r) i)) :=
  (P.good_at r (P.toPrepared.box r) i).flight

end Ready

end Cutoff

set_option maxRecDepth 4096 in
/-- The six actual matching problems can be solved with a single choice
of the multiplier of the fast and slow radii. The two changes to the
other frequency need not have the same coefficient. -/
theorem eventually_matched (h : AllRows) (δ : Letter → ℝ) (A : ℝ) :
    ∃ b : ∀ j, Cutoff h j, (∀ j, A < (b j).c.rIn) ∧
      ∃ m > 0, ∃ C J : Letter → ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j,
        (b j).Ready (δ j) ε m (C j) (J j) := by
  choose b hb using fun j => exists_cutoff h j A
  choose C hC J hJ hp using fun j => (b j).prepare_uniform (δ j)
  let d := fun j => 2 * (bound h * C j)
  let m := max (d .F) (d .G) + 1
  have hm (j : Letter) : d j < m := by
    apply lt_of_le_of_lt _ (lt_add_one _)
    cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm' : 0 < m := (mul_nonneg (by norm_num)
    (mul_nonneg (bound_pos h).le (hC .F))).trans_lt (hm .F)
  refine ⟨b,hb,m,hm',C,J, eventually_all.mpr fun j => ?_⟩
  filter_upwards [hp j m (hm j), (b j).eventually_ready (δ j) m] with ε he hr
  exact hr _ _ he

end Kirchhoff.Slow.WordSolvers
