module

public import Unified.JoinPrefix
public import Damping.TerminalNodes

@[expose] public section

/-!
# The full physical clock on a limiting trajectory

The four edges in a generation have separate endpoints. We use every
return and flight time of the same stopped chains used for compactness.
The extra subsequence preserves the original limiting trajectory and its
generation times.
-/

noncomputable section
namespace Kirchhoff.Unified.Join

open Cascade Filter Set Duration
open Damping.Terminal (Approximation)
open Damping.Waits (middle middle_four middle_strictMono nodeGen)
open scoped Topology

variable {a R c T K β E α μ B : ℝ} {γ : ℝ → ℝ}
    {U S H : ℕ → ℝ} {p : ℕ → ℕ} {e : Label ↪ ℕ}
    {C : Family e β γ (boundary S H p)} {Q : Approximation β E γ}

/-- The three path equalities supplied by finite approximation. -/
structure Recorded (C : Family e β γ (boundary S H p)) (Q : Approximation β E γ) : Prop where
  times : Q.d = fun N => spans (boundary S H p) (C N).step N
  x : Q.X = fun N => modes e (C N).I (C N).motion.X
  v : Q.V = fun N => modes e (C N).I (C N).motion.V

/-- The step function vanishes beyond its last return or flight. -/
def nodeTime (C : Family e β γ (boundary S H p)) (N s : ℕ) :=
  start (C N).step s

theorem node_mono (C : Family e β γ (boundary S H p)) (N : ℕ) :
    Monotone (nodeTime C N) := start_mono (C N).step_nn

namespace Recorded

variable (r : Recorded C Q)
include r

theorem start_eq {N j : ℕ} (hj : j ≤ N) :
    start (Q.d N) j = nodeTime C N (boundary S H p j) := by
  rw [r.times]
  exact start_spans (boundary_zero ..) hj

theorem finish_eq (N : ℕ) :
    Q.finish N = nodeTime C N (boundary S H p N) := r.start_eq le_rfl

theorem at_end {N s : ℕ} (hs : boundary S H p N ≤ s) :
    nodeTime C N s = Q.finish N := by
  induction s, hs using Nat.le_induction with
  | base => exact (r.finish_eq _).symm
  | succ s hs ih =>
    unfold nodeTime at ih ⊢
    rw [start_succ, ih, Chain.step, ite_eq_right (not_lt.mpr hs), add_zero]

theorem within (N s : ℕ) : nodeTime C N s ∈ Icc 0 (Q.finish N) := by
  have hl : 0 ≤ nodeTime C N s := by
    simpa [nodeTime] using node_mono C N (Nat.zero_le s)
  refine ⟨hl,?_⟩
  rcases le_total s (boundary S H p N) with h | h
  · exact (node_mono C N h).trans_eq (r.finish_eq N).symm
  exact (r.at_end h).le

theorem align (j : ℕ) : ∀ᶠ N in atTop,
    nodeTime C N (boundary S H p j) = start (Q.d N) j := by
  filter_upwards [eventually_ge_atTop j] with N hj using (r.start_eq hj).symm

end Recorded

/-- A limiting clock resolves all returns and flights, including the
nodes separating consecutive edges of the same generation. -/
structure EdgeClock (a R c T : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ)
    (Z : Q.Trajectory) (t : ℕ → ℝ) : Prop where
  zero : t 0 = 0
  strict : StrictMono t
  terminal : Tendsto t atTop (𝓝 Z.T)
  generation : ∀ j, t (boundary S H p j) = start Z.d j
  duration : ∀ s, t (s+1) - t s ∈
    Icc (lo R a c (nodeGen S H p s)) (lo R a T (nodeGen S H p s))

namespace FiniteEstimates

variable (g : FiniteEstimates a R c T K α E μ B U S H p C)
include g

theorem node_length (h : Stage.Schedule a R U S H) (s : ℕ) :
    ∀ᶠ N in atTop, nodeTime C N (s+1) - nodeTime C N s ∈
      Icc (lo R a c (nodeGen S H p s)) (lo R a T (nodeGen S H p s)) := by
  filter_upwards [(boundary_strict S H p).tendsto_atTop.eventually
    (eventually_gt_atTop s)] with N hN
  rw [nodeTime,nodeTime,start_succ,add_sub_cancel_left,(C N).step_eq hN,g.units N s hN]
  have hpos := (freq_positive h (nodeGen S H p s)).le
  exact ⟨div_le_div_of_nonneg_right (g.durations N s hN).1 hpos,
    div_le_div_of_nonneg_right (g.durations N s hN).2 hpos⟩

theorem node_clock (r : Recorded C Q) (h : Stage.Schedule a R U S H) (hc : 0 < c)
    {Z : Q.Trajectory} (W : Z.Nodes (nodeTime C)) :
    EdgeClock a R c T S H p Z W.a := by
  have hd (s) : W.a (s+1) - W.a s ∈
      Icc (lo R a c (nodeGen S H p s)) (lo R a T (nodeGen S H p s)) :=
    isClosed_Icc.mem_of_tendsto ((W.times _).sub (W.times _))
      (W.grows.eventually (g.node_length h s))
  have hm : StrictMono W.a := strictMono_nat_of_lt_succ fun s =>
    sub_pos.mp ((div_pos hc (freq_positive h _)).trans_le (hd s).1)
  have hb := W.boundary (k := boundary S H p) r.align
  refine ⟨?_,hm,W.terminal r.within hm.monotone ?_,hb,hd⟩
  · simpa only [boundary_zero,start_zero] using hb 0
  intro j
  refine ⟨boundary S H p j,?_⟩
  filter_upwards [r.align j] with N hN using hN.ge

end FiniteEstimates

end Kirchhoff.Unified.Join
