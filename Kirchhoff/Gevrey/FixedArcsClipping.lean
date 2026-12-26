module

public import Kirchhoff.Gevrey.FixedArcs
public import Kirchhoff.Gevrey.FixedArcsMatches
public import Kirchhoff.Gevrey.ClippingFixed
public import Kirchhoff.Gevrey.CausalTrial

@[expose] public section

/-!
# Passing from clipped fixed points to exact finite trajectories

The finite problem uses the true unforced transfer. The integer count list
is chosen outside Brouwer, after considering all the fixed points at all
cutoffs. The only bands to identify with the comparison model are those
actually used on the passive side of a switch.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ArcTable

open Gluing (Pair)
open Directions (Plane)
open BandLimit (Model)
open Gevrey
open Filter Set

variable {N K : ℕ} {w : ℕ → ℕ} {e : Label ↪ ℕ}
  {a r U η l u β E b ε τ : ℝ} {L : Gevrey.Shift} {J : ℝ} {H : ℕ → ℝ} {M : Model}

/-- A trial system at a single cutoff and count list. Its stopping times
are measured on the outgoing arcs in the local time scale. -/
structure ClippedProblem (N : ℕ) (w : ℕ → ℕ) where
  data : Data N w Pair
  time : Table N w Pair → Node N w → ℝ
  corrected : Table N w Pair → Table N w Pair
  divisors : Table N w Pair → Node N w → Mode N → ℕ → ℝ
  direction : Node N w → Mode N → Plane
  phase : Table N w Pair → Causal.Phases

namespace ClippedProblem

variable (P : ClippedProblem N w)

def transfer (e : Label ↪ ℕ) (r a β E : ℝ) : Table N w Pair → ℕ → Mode N → Transfer :=
  fixedTransfer β E (fun i => freq (e i.val)) (fun j => r * a^j) P.time

/-- All fixed points of the clipped table map in the indicated trial box. -/
abbrev Run (e : Label ↪ ℕ) (r a β E b : ℝ) (K : ℕ) :=
  {x : Table N w Pair // x ∈ P.data.box ∧
    Clipping.Fixed b K (P.transfer e r a β E) P.divisors P.direction P.corrected x}

/-- This is the sole fixed-point step. It requires neither a lower bound on
a band product nor a continuous choice of the counts. -/
theorem exists_run (hb : 0 < b) (hne : P.data.box.Nonempty)
    (ht : ∀ s t, Step s t → ContinuousOn (fun x => P.time x s) P.data.box)
    (hc : ContinuousOn P.corrected P.data.box)
    (hw : ∀ s i k, ContinuousOn (fun x => P.divisors x s i k) P.data.box)
    (hg : ∀ x ∈ P.data.box, ∀ s i k, 1 ≤ P.divisors x s i k)
    (ha : ∀ x ∈ P.data.box, ActiveBounds P.data (P.corrected x))
    (hp : ∀ x ∈ P.data.box, PropagationBounds P.data
      (Clipping.seeds b K (P.transfer e r a β E x) (P.divisors x) P.direction (P.corrected x))
      (P.transfer e r a β E x)) : Nonempty (P.Run e r a β E b K) := by
  obtain ⟨x, hx, h⟩ := Clipping.exists_fixed (T := P.transfer e r a β E) hb hne hc
    (fixedTransfer_continuousOn β E _ _ ht) (fixedTransfer_symm_continuousOn β E _ _ ht)
    hw hg ha hp
  exact ⟨⟨x, hx, h⟩⟩

def band (e : Label ↪ ℕ) (r a β E : ℝ) (K : ℕ) (x : Table N w Pair)
    (s : Node N w) (i : Mode N) : Causal.Band :=
  ⟨inward (fun k => P.transfer e r a β E x k i) (outerStamp K s i) (stamp s),
    P.divisors x s i, spanLength (outerStamp K s i) (stamp s), P.direction s i⟩

/-- Data used only once a fixed point has been obtained. -/
structure Prepared (e : Label ↪ ℕ) (r a η : ℝ) (H : ℕ → ℝ) (l u β E b : ℝ)
    (K : ℕ) (P : ClippedProblem N w) : Prop where
  nonempty : Nonempty (P.Run e r a β E b K)
  radii : P.data.R = fixedRadius η H
  unit : ∀ s i, ‖P.direction s i‖ = 1
  selected : ∀ x : P.Run e r a β E b K,
    Clipping.Selected b K (P.transfer e r a β E x) (P.divisors x) P.direction (P.corrected x)
  control : ∀ x : P.Run e r a β E b K, ∀ s t, Step s t →
    FixedStepControl β E l u (fun i => freq (e i.val)) (fun j => r * a^j) x
      (P.corrected x) s t (P.time x s)

/-- Identify each actual external band on this particular fixed point.
The identification may depend on the endpoint and the passive mode. -/
def FitsModel (M : Model) (K : ℕ) (e : Label ↪ ℕ) (r a β E τ : ℝ) (x : Table N w Pair) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → ∃ d : BandSide,
      Causal.Band.Fits M K ⟨w, N, P.phase x⟩ i.val d τ (P.band e r a β E K x s i)

variable {P}

theorem Prepared.exists_fits (h : P.Prepared e r a η H l u β E b K) (hN : 0 < N) (hb : 0 < b)
    (x : P.Run e r a β E b K) (hf : P.FitsModel M K e r a β E τ x)
    (hex : ∀ i : Label, i.1 ≤ N → ∀ (d : BandSide) (B : Causal.Band),
      Causal.Band.Fits M K ⟨w, N, P.phase x⟩ i d τ B → Causal.Band.Exact b B) :
    ∃ A : ArcTable N w, A.FixedFits e r a η H l u β E := by
  have hsafe : Clipping.Safe b K (P.transfer e r a β E x) (P.divisors x) P.direction := by
    intro s hs i hi hi'
    obtain ⟨d, hd⟩ := hf s hs i hi hi'
    exact (show b ≤ 2*b by linarith).trans (hex i.val (mem_allLabels.mp i.property) d _ hd).lower
  have hm := x.property.2.toMatches hb h.unit (h.selected x) hsafe
  exact exists_fixed_fits hN x.property.1 h.radii hm (h.control x)

end ClippedProblem

/-- A family includes every count list. The hypotheses are only needed
on admissible counts and strictly positive cutoffs. -/
abbrev Systems := ∀ (w : ℕ → ℕ) (N : ℕ), ClippedProblem N w

namespace Systems

def runs (P : Systems) (e : Label ↪ ℕ) (r a β E b : ℝ) (K : ℕ)
    (w : ℕ → ℕ) (N : ℕ) := (P w N).Run e r a β E b K

def phase (P : Systems) (e : Label ↪ ℕ) (r a β E b : ℝ) (K : ℕ)
    (w : ℕ → ℕ) (N : ℕ) (x : runs P e r a β E b K w N) : Causal.Phases :=
  (P w N).phase x.val

def observations (P : Systems) (e : Label ↪ ℕ) (r a β E b : ℝ) (K : ℕ) : Set Causal.Run :=
  Causal.observations (runs P e r a β E b K) (phase P e r a β E b K) 1

/-- The three interfaces before selecting a common count list. -/
structure Ready (M : Model) (K : ℕ) (base : ℕ → ℕ) (e : Label ↪ ℕ)
    (r a η : ℝ) (H : ℕ → ℝ) (l u β E ε τ b : ℝ) (P : Systems) : Prop where
  trials : ∀ w, Causal.Window K base w → ∀ N, 0 < N →
    (P w N).Prepared e r a η H l u β E b K
  comparison : Causal.Comparison M K base (observations P e r a β E b K) ε
  bands : ∀ w, Causal.Window K base w → ∀ N, 0 < N →
    ∀ x : (P w N).Run e r a β E b K, (P w N).FitsModel M K e r a β E τ x

/-- Choose the comparison tolerances and clipping floor before the finite
problems. The returned single schedule works at every cutoff. -/
theorem select (h : M.FiniteTypes K) :
    ∃ ε τ b : ℝ, 0 < ε ∧ 0 < τ ∧ 0 < b ∧ b ≤ 1/4 ∧
      ∀ (base : ℕ → ℕ) (e : Label ↪ ℕ) (r a η : ℝ) (H : ℕ → ℝ) (l u β E : ℝ) (P : Systems),
      Ready M K base e r a η H l u β E ε τ b P →
      ∃ w : ℕ → ℕ, Causal.Window K base w ∧
        ∀ N, 0 < N → ∃ A : ArcTable N w, A.FixedFits e r a η H l u β E := by
  obtain ⟨ε, τ, _, b, hε, hτ, _, hb, hb', hs⟩ := Causal.select_family.{0} h
  refine ⟨ε, τ, b, hε, hτ, hb, hb', ?_⟩
  intro base e r a η H l u β E P hp
  obtain ⟨w, hw, hsel⟩ := hs base (runs P e r a β E b K) (phase P e r a β E b K) 1
    (fun w hw N hN => (hp.trials w hw N hN).nonempty) hp.comparison
  refine ⟨w, hw, fun N hN => ?_⟩
  obtain ⟨⟨x⟩, hx⟩ := hsel N hN
  exact (hp.trials w hw N hN).exists_fits hN hb x (hp.bands w hw N hN x) (hx x).2

def profileCounts (a J : ℝ) (L : Gevrey.Shift) (m : ℕ) : ℕ :=
  ⌈J^2 * a^(m/4) * FarSum.profile L (m/4)⌉₊

theorem family_of_profile (hw : Causal.Window K (profileCounts a J L) w)
    (hf : ∀ N, 0 < N → ∃ A : ArcTable N w,
      A.FixedFits e r a η (FarSum.ceilClock a J (FarSum.profile L)) l u β E) :
    FixedFamily e r a η (FarSum.ceilClock a J (FarSum.profile L)) (Causal.budget K) l u β E := by
  apply FixedFamily.of_common _ hf
  intro m
  have h := hw m
  simp only [Finset.mem_Icc, profileCounts] at h
  simp only [Set.mem_Icc, FarSum.ceilClock]
  exact_mod_cast h

/-- All constants used in selecting counts are fixed before J, the frequency
scale, the finite systems and the trial tables. The same weak terminal
profile and physical wave work for every Gevrey order and radius. -/
theorem eventually_strengthened (h : M.FiniteTypes K)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L.x) (hU : 0 < U)
    (hη : 0 < η) (hl : 0 < l) (hlu : l ≤ u) :
    ∃ ε τ b : ℝ, 0 < ε ∧ 0 < τ ∧ 0 < b ∧ b ≤ 1/4 ∧
      ∀ᶠ J : ℝ in atTop, ∀ (r : ℝ), 0 < r → ∀ e : Label ↪ ℕ,
        (∀ i : Label, freq (e i) ≤ U * (r * a^i.1)) → ∀ P : Systems,
        Ready M K (profileCounts a J L) e r a η (FarSum.ceilClock a J (FarSum.profile L))
          l u β E ε τ b P → FixedTerminal.Strengthened β E := by
  obtain ⟨ε, τ, b, hε, hτ, hb, hb', hs⟩ := select h
  refine ⟨ε, τ, b, hε, hτ, hb, hb', ?_⟩
  filter_upwards [eventually_fixed_ceil hβ hE ha hL hU hη hl hlu] with J hJ r hr e hu P hp
  obtain ⟨w, hw, hf⟩ := hs _ _ _ _ _ _ _ _ _ _ P hp
  exact hJ _ _ hr e hu (family_of_profile hw hf)

theorem eventually_rounded (h : M.FiniteTypes K)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L.x) (hU : 0 < U)
    (hη : 0 < η) (hl : 0 < l) (hlu : l ≤ u) :
    ∃ ε τ b : ℝ, 0 < ε ∧ 0 < τ ∧ 0 < b ∧ b ≤ 1/4 ∧
      ∀ᶠ J : ℝ in atTop, ∀ (R : ℕ) (Ω : Label → ℝ) (he : Frequencies.Admissible R Ω),
        (∀ i : Label, Ω i ≤ U * a^i.1) → ∀ P : Systems,
        Ready M K (profileCounts a J L) he.embedding R a η (FarSum.ceilClock a J (FarSum.profile L))
          l u β E ε τ b P → FixedTerminal.Strengthened β E := by
  obtain ⟨ε, τ, b, hε, hτ, hb, hb', hs⟩ := eventually_strengthened h hβ hE ha hL
    (show 0 < 3 * U / 2 by positivity) hη hl hlu
  refine ⟨ε, τ, b, hε, hτ, hb, hb', ?_⟩
  filter_upwards [hs] with J hJ R Ω he hΩ P hp
  refine hJ R (Nat.cast_pos.mpr he.pos) he.embedding ?_ P hp
  intro i
  rw [he.freq_embedding]
  exact (he.comparison i).2.trans (by
    linarith only [mul_le_mul_of_nonneg_left (hΩ i) (Nat.cast_nonneg (α := ℝ) R)])

end Systems

#print axioms Systems.eventually_strengthened
#print axioms Systems.eventually_rounded
#print axioms ClippedProblem.exists_run
#print axioms ClippedProblem.Prepared.exists_fits
#print axioms Systems.select

end Kirchhoff.Cascade.Trial.ArcTable
