module

public import Kirchhoff.Slow.MatchingSchedule
public import Kirchhoff.Slow.JointBounds
public import Kirchhoff.Slow.FastRemainder
public import Kirchhoff.Slow.Prefix
public import Kirchhoff.Slow.Forced

@[expose] public section

/-!
# Coding the two-sided matching system by elementary returns

The same constants and elementary estimates work for the two repeated
backgrounds and the connecting code. The table of physical returns is
kept separate from the planar data so that the aperture can be fixed
after the limiting schedule, and before the detuning.
-/

noncomputable section

namespace Kirchhoff.Slow.Estimate.Route

open Set Filter Topology Finset
open Kirchhoff.Itinerary
open Discretize Pendulum Schedule Matching Increments

/-- Planar data and the two arc sums before a cutoff or a detuning is chosen. -/
structure Input where
  W : Bool → Word
  α : ℝ
  L : ℝ
  β : ℝ
  H : ℝ
  p : List Point
  α_pos : 0 < α
  L_pos : 0 < L
  β_pos : 0 < β
  L_lt_H : L < H
  connection : Connection α L β H p
  R : ℝ
  γ : ℝ
  G : Node → Node → Point → Point
  s : Node → Node → ℝ
  valid : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)
  a : (ℤ → Word) → ℤ → Point
  orbit : ∀ σ, IsOrbit R (OnPath G (labels σ)) (a σ)
  C : Bool → ℕ → ℝ
  D : Bool → ℕ → ℝ
  shear : ∀ w, ∑ j ∈ range (W w).hits, C w j = -(params α L β H w).1
  action : ∀ w, ∑ j ∈ range (W w).hits, D w j =
    (params α L β H w).1 * (params α L β H w).2 ^ 2
  K : ℝ
  K_pos : 0 < K
  fast : ∀ σ, ∃ U : SolutionOperator
    (fun i => fderiv ℝ (OnPath G (labels σ) i) (a σ i)), ‖U.op‖ ≤ K
  slow : ∀ r, ∃ G : SolutionOperator (derivative α L β H p r), ‖G.op‖ ≤ K


abbrev FastTable := Node × Node → FastRemainder.Datum → Point

namespace Input

variable (I : Input)

abbrev σ (ε : ℝ) (r : Route) := stream I.W I.α I.L I.β I.H I.p ε r
abbrev path (ε : ℝ) (r : Route) := labels (I.σ ε r)
abbrev base (ε : ℝ) (r : Route) := I.a (I.σ ε r)
abbrev blockList (r : Route) := script I.α I.L I.β I.H I.p r
abbrev origin (r : Route) := mark I.α I.L I.β I.H I.p r
abbrev A := params I.α I.L I.β I.H
abbrev cap := maxThree I.α I.L I.β I.H I.p
abbrev time := 90 * total I.α I.L I.β I.H I.p
abbrev Fits := Long I.α I.L I.β I.H I.p 0

theorem H_pos : 0 < I.H := I.L_pos.trans I.L_lt_H

theorem γ_nonneg : 0 ≤ I.γ := (I.valid 0 0 (by decide)).rate_nonneg

theorem γ_lt : I.γ < 1 := (I.valid 0 0 (by decide)).rate_lt

theorem eventually_fits : ∀ᶠ ε in 𝓝[>] (0 : ℝ), I.Fits ε :=
  eventually_long I.α_pos I.L_pos I.β_pos I.H_pos I.connection.positive 0

theorem time_nonneg : 0 ≤ I.time :=
  mul_nonneg (by norm_num) ((duration_nonneg
    (positive_stays I.α_pos I.L_pos I.β_pos I.H_pos I.connection.positive 0)).trans
    (duration_le_total I.α_pos I.L_pos I.β_pos I.H_pos I.connection.positive 0))

/-- The slow table is evaluated in pendulum coordinates. The fast table
uses the two frames at the ends of the directed edge. -/
def model (c f : ContDiffBump (0 : ℝ)) (V : FastTable) (T : HitTable)
    {ε : ℝ} (he : I.Fits ε) (r : Route) : Matching.System Point Point where
  blocks := partition I.W I.connection.nonempty he r
  p := I.origin r
  A i := fderiv ℝ (OnPath I.G (I.path ε r) i) (I.base ε r i)
  D := derivative I.α I.L I.β I.H I.p r
  B := centeredStep c f T (I.σ ε r) (I.base ε r) ε
  Q i := FastRemainder.Q c (V (I.path ε r i, I.path ε r (i+1)))
    (OnPath I.G (I.path ε r) i) ε (I.base ε r i)

theorem aligned (c f : ContDiffBump (0 : ℝ)) (V : FastTable) (T : HitTable)
    {ε : ℝ} (he : I.Fits ε) (r : Route) :
    Aligned r I.W I.α I.L I.β I.H I.p ε (I.model c f V T he r) :=
  ⟨rfl, rfl, rfl⟩


/-- All three problems fit in the same box, and every hit of every orbit
tested in that box stays in the region where both cutoffs are inactive. -/
structure Prepared (c f : ContDiffBump (0 : ℝ)) (V : FastTable) (T : HitTable)
    (ε m C J : ℝ) : Prop where
  fits : I.Fits ε
  bounds : ∀ r, (I.model c f V T fits r).LocalBounds ε m C J J I.time
  small : Small ε (I.K * Matching.System.rowConstant m C J J I.time)
  wide : 2 * (I.K * C) < m
  uncut : ∀ r (x : Pair Point Point), Box ε m x → ∀ i,
    ‖x.1 i + I.base ε r i‖ < f.rIn ∧ ‖(I.model c f V T fits r).slowAt ε x i‖ < c.rIn

variable {I} {c f : ContDiffBump (0 : ℝ)} {V : FastTable} {T : HitTable}
  {ε m C J : ℝ} {x : Pair Point Point}

namespace Prepared

variable (P : I.Prepared c f V T ε m C J)

abbrev system (r : Route) := I.model c f V T P.fits r

theorem solvers (r : Route) :
    ∃ (U : SolutionOperator (P.system r).A) (G : SolutionOperator (P.system r).D),
      ‖U.op‖ ≤ I.K ∧ ‖G.op‖ ≤ I.K := by
  obtain ⟨U,hU⟩ := I.fast (I.σ ε r)
  obtain ⟨G,hG⟩ := I.slow r
  exact ⟨U,G,hU,hG⟩

theorem solve (r : Route) :
    ∃! x, Box ε m x ∧ (P.system r).Solves ε x := by
  obtain ⟨U,G,hU,hG⟩ := P.solvers r
  exact (P.bounds r).solve U G hU hG P.small P.wide

theorem full_inverse (r : Route) (hx : Box ε m x) (hs : (P.system r).Solves ε x) :
    ∃ N : ℝ, Bilateral.HasInverse
      (fun i => fderiv ℝ ((P.system r).hit ε i) ((P.system r).point ε x i)) (fun _ => 1) N := by
  obtain ⟨U,G,hU,hG⟩ := P.solvers r
  exact (P.bounds r).full_inverse U G hU hG P.small P.wide hx hs


/-- A canonical choice of the unique matched orbit on a code. -/
def solution (r : Route) := Classical.choose (P.solve r).exists

theorem box (r : Route) : Box ε m (P.solution r) :=
  (Classical.choose_spec (P.solve r).exists).1

theorem solves (r : Route) : (P.system r).Solves ε (P.solution r) :=
  (Classical.choose_spec (P.solve r).exists).2

theorem unique (r : Route) (hx : Box ε m x) (hs : (P.system r).Solves ε x) :
    x = P.solution r :=
  (P.solve r).unique ⟨hx,hs⟩ ⟨P.box r,P.solves r⟩

theorem interior (r : Route) : ‖scale ε (P.solution r)‖ < m * ε := by
  obtain ⟨U,G,hU,hG⟩ := P.solvers r
  exact ((P.bounds r).residuals P.small.pos.le P.small.le_one).interior
    U G hU hG P.small P.wide (P.box r) (P.solves r)

theorem distinguished (r : Route) {q : Point}
    (hp : ∀ k, I.origin r k = q) (hb : ∀ i z, (P.system r).B i (z,q) = 0) :
    (P.solution r).2 = 0 ∧ ∀ i, (P.system r).slowAt ε (P.solution r) i = q := by
  obtain ⟨U,G,hU,hG⟩ := P.solvers r
  exact Matching.System.ResidualBounds.distinguished hp hb
    ((P.bounds r).residuals P.small.pos.le P.small.le_one)
    U G hU hG P.small P.wide (P.box r) (P.solves r)

end Prepared

variable (I) in
/-- The cutoff margin is fixed before estimates involving the return table. -/
def Covers (c : ContDiffBump (0 : ℝ)) : Prop :=
  ∃ R, (∀ r k, ‖I.origin r k‖ ≤ R) ∧
    referenceBound I.α I.L I.β I.H I.p R < c.rIn

theorem exists_cover (I : Input) (A : ℝ) :
    ∃ c : ContDiffBump (0 : ℝ), I.Covers c ∧ A < c.rIn := by
  obtain ⟨R,_,hR⟩ := mark_bound I.connection
  let D := referenceBound I.α I.L I.β I.H I.p R
  let U := max 0 (max D A) + 1
  have hu : max 0 (max D A) < U := lt_add_one _
  exact ⟨⟨U, U + 1, (le_max_left _ _).trans_lt hu, lt_add_one _⟩,
    ⟨R,hR,((le_max_left _ _).trans (le_max_right _ _)).trans_lt hu⟩,
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hu⟩

theorem exists_fast_cutoff (I : Input) {R : ℝ} (hR : I.R < R) :
    ∃ f : ContDiffBump (0 : ℝ), I.R < f.rIn ∧ f.rOut < R := by
  obtain ⟨u,hu,hu'⟩ := exists_between hR
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  exact ⟨⟨u,v,(I.valid 0 0 (by decide)).radius.trans hu,hv⟩,hu,hv'⟩

variable (I) in
/-- Only compact, zero-detuning data on the return tables enter here.
There is no hypothesis on a matched trajectory. -/
structure Eligible (c f : ContDiffBump (0 : ℝ)) (V : FastTable) (T : HitTable) : Prop where
  covers : I.Covers c
  room : I.R < f.rIn
  smooth : ∀ i, ∀ a : Point, ‖a‖ ≤ f.rOut → ∀ y : Point, ‖y‖ ≤ c.rOut →
    ContDiffAt ℝ 2 (Function.uncurry (T i)) ((0, a), unphase y)
  values : ∀ w, ∀ j < (I.W w).hits, ∀ y, ‖y‖ ≤ c.rIn →
    reference T (I.W w) (I.a (fun _ => I.W w)) j (unphase y) =
      physical (I.C w j) (I.D w j) (unphase y)
  lifted : ∃ R > I.R, ∀ ij : Node × Node,
    FastRemainder.Return c (V ij) (I.G ij.1 ij.2) R

namespace Eligible

variable (h : I.Eligible c f V T) {R d D M : ℝ}

include h

theorem checks (he : I.Fits ε)
    (hR : ∀ r k, ‖I.origin r k‖ ≤ R)
    (hr : referenceBound I.α I.L I.β I.H I.p R < c.rIn)
    (hT : ∀ i, Regular (cutTable c T i) (Increments.box d I.R) D)
    (hd : ε ≤ d) (hM : budget I.R D ≤ M) (r : Route) (k : ℤ) :
    Checks I.A I.W I.γ ε M ((I.model c f V T he r).pull k) 0
      (I.blockList r k) (I.origin r k) := by
  have ha := I.orbit (I.σ ε r)
  refine checks_of_reads I.valid ha (fun w => I.orbit (fun _ => I.W w)) hT h.values I.shear
    I.action (reads I.W I.α I.L I.β I.H I.p ε r k) ?_ he.1 hd hM
    (script_positive I.connection I.α_pos I.L_pos I.β_pos I.L_lt_H r k) (hR r k)
    ((le_maxThree I.α I.L I.β I.H I.p _ r k).trans_lt hr)
  intro j y
  exact centeredStep_zero c T _ ha.1 h.room.le ε _ j y


private theorem of_bounds (he : I.Fits ε)
    (hR : ∀ r k, ‖I.origin r k‖ ≤ R)
    (hr : referenceBound I.α I.L I.β I.H I.p R < c.rIn)
    (hT : ∀ i, Regular (cutTable c T i) (Increments.box d I.R) D)
    (hd : ε ≤ d) (hM : budget I.R D ≤ M) (hM' : I.cap (threshold I.A R) ≤ M)
    (hC : I.cap (price M I.γ) ≤ C) (h₀ : 0 ≤ C) (hJ : 0 ≤ J)
    (hB : ∀ σ a i, Bounds (centeredStep c f T σ a ε i) J J)
    (hQ : ∀ (ij : Node × Node) a, ‖a‖ ≤ I.R →
      FastRemainder.FastBounds (FastRemainder.Q c (V ij) (I.G ij.1 ij.2) ε a) ε m C)
    (hs : Small ε (I.K * Matching.System.rowConstant m C J J I.time))
    (hwide : 2 * (I.K * C) < m) (ht : 180 * ε * M ≤ 1)
    (hf : m * ε ^ 2 + I.R < f.rIn)
    (hc : referenceBound I.α I.L I.β I.H I.p R +
      (prefixBound I.α I.L I.β I.H I.p M I.γ + 2 * m * Real.exp (J * I.time)) * ε < c.rIn) :
    I.Prepared c f V T ε m C J := by
  have hm : 0 ≤ m := (mul_nonneg (by norm_num) (mul_nonneg I.K_pos.le h₀)).trans hwide.le
  have hcheck := h.checks he hR hr hT hd hM
  have hl (r : Route) : (I.model c f V T he r).LocalBounds ε m C J J I.time := by
    have ha := I.aligned c f V T he r
    have hep := ha.endpoint I.connection I.α_pos I.L_pos I.β_pos I.L_lt_H he.1 hs.le_one
      I.γ_nonneg I.γ_lt ht (hR r) hM' hC (hcheck r)
    have hq (i : ℤ) :
        FastRemainder.FastBounds ((I.model c f V T he r).Q i) ε m C :=
      hQ (I.path ε r i, I.path ε r (i+1)) _ ((I.orbit (I.σ ε r)).1 i)
    refine ⟨hm,h₀,hJ,hJ,I.time_nonneg,
      ha.duration I.connection I.α_pos I.L_pos I.β_pos I.L_lt_H he.1,
      fun k j _ => ?_, fun i => (hq i).origin, fun i => (hq i).smooth,
      fun i => (hq i).dz, fun i => (hq i).dη, fun k => (hep k).1, fun k => (hep k).2⟩
    exact pull_bounds (S := I.model c f V T he r)
      (hB (I.σ ε r) (I.base ε r)) hJ k j
  refine ⟨he,hl,hs,hwide,fun r x hx i => ?_⟩
  have hz := (x.1.norm_coe_le_norm i).trans hx.1
  exact ⟨(norm_add_le _ _).trans_lt ((add_le_add hz ((I.orbit (I.σ ε r)).1 i)).trans_lt hf),
    (I.aligned c f V T he r).uncut I.α_pos I.L_pos I.β_pos I.H_pos I.connection.positive
      he.1 hs.le_one I.γ_nonneg I.γ_lt ht hM' (hR r) (hcheck r) (hl r) hc hx i⟩

set_option maxHeartbeats 600000 in
/-- Choose all constants before the detuning. The admissible box multiplier
can be increased arbitrarily, simultaneously on all three codes. -/
theorem prepare_uniform :
    ∃ C ≥ 0, ∃ J ≥ 0, ∀ m > 2 * (I.K * C), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      I.Prepared c f V T ε m C J := by
  obtain ⟨R,hR,hr⟩ := h.covers
  obtain ⟨d,hd,D,_,hT⟩ := uniform_cutTable (T := T) (R := I.R) (c := c)
    (fun i a ha => h.smooth i a (ha.trans (h.room.trans f.rIn_lt_rOut).le))
  obtain ⟨J,hJ,hB⟩ := centeredStep_bounds h.smooth
  obtain ⟨R',hR',hV⟩ := h.lifted
  obtain ⟨Q,hQ,hq⟩ := FastRemainder.fast_table (H := fun ij : Node × Node => I.G ij.1 ij.2)
    hR' hV
  let M := max (budget I.R D) (I.cap (threshold I.A R))
  let C := max Q (I.cap (price M I.γ))
  have h₀ : 0 ≤ C := hQ.trans (le_max_left _ _)
  refine ⟨C,h₀,J,hJ, fun m hm => ?_⟩
  have hsmall := small_eventually (mul_nonneg I.K_pos.le
    (Matching.System.rowConstant_pos m C J J I.time).le)
  have ht : Continuous (fun e : ℝ => 180 * e * M) := by fun_prop
  have hf : Continuous (fun e : ℝ => m * e ^ 2 + I.R) := by fun_prop
  filter_upwards [I.eventually_fits, hsmall, inside_eventually hr I.γ M m J I.time,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd), hB.filter_mono nhdsWithin_le_nhds,
    (hq m).filter_mono nhdsWithin_le_nhds, ht.continuousWithinAt.eventually
      (gt_mem_nhds (by simp : 180 * (0 : ℝ) * M < 1)),
    hf.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using h.room : m * (0 : ℝ)^2 + I.R < f.rIn))]
    with ε he hs hc hd' hb hv hsmall' hf'
  exact h.of_bounds (M := M) he hR hr hT (le_of_lt hd') (le_max_left _ _) (le_max_right _ _)
    (le_max_right _ _) h₀ hJ (fun σ a i => (hb σ a i).2)
    (fun ij a ha => (hv ij a ha).weaken (le_max_left _ _))
    hs hm (le_of_lt hsmall') hf' hc

theorem prepare :
    ∃ m > 0, ∃ C J, ∀ᶠ ε in 𝓝[>] (0 : ℝ), I.Prepared c f V T ε m C J := by
  obtain ⟨C,hC,J,_,hp⟩ := h.prepare_uniform
  have hk := I.K_pos
  exact ⟨2 * (I.K * C) + 1, by positivity, C, J, hp _ (lt_add_one _)⟩

end Eligible
end Input
end Kirchhoff.Slow.Estimate.Route
