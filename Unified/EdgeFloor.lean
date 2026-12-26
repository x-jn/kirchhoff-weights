module

public import Unified.EdgeFloorFinite
public import Damping.TerminalClock

@[expose] public section

/-!
# Active mass on each closed edge of the limiting string

The active indices are held fixed while the finite edge endpoints move.
The same refinement of the approximation sequence works for all edges
and for all their nodes. In particular at a switching time both adjacent
estimates apply to the very same pair of limiting modal fields.
-/

noncomputable section
namespace Kirchhoff.Unified.Join

open Cascade Cascade.Frequencies Filter Set Duration Damping.Arcs
open Damping.Terminal (Approximation)
open Damping.Waits (middle middle_strictMono)
open scoped Topology

variable {a R c T K β E α μ B L : ℝ} {γ : ℝ → ℝ}
    {U S H : ℕ → ℝ} {p : ℕ → ℕ} {e : Label ↪ ℕ}
    {C : Family e β γ (boundary S H p)} {Q : Approximation β E γ}
    {Z : Q.Trajectory} {τ : ℕ → ℝ}

namespace EdgeClock

variable (d : EdgeClock a R c T S H p Z τ)
include d

theorem edge_strict : StrictMono (τ ∘ middle S H p) :=
  d.strict.comp (middle_strictMono S H p)

theorem edge_limit : Tendsto (τ ∘ middle S H p) atTop (𝓝 Z.T) :=
  d.terminal.comp (middle_strictMono S H p).tendsto_atTop

theorem within {m : ℕ} {t : ℝ} (ht : t ∈ closedEdge S H p τ m) : t ∈ Ico 0 Z.T :=
  ⟨d.zero.ge.trans ((d.strict.monotone (Nat.zero_le _)).trans ht.1),
    ht.2.trans_lt (d.strict.gt_of_tendsto d.terminal _)⟩

theorem partition {t : ℝ} (ht : t ∈ Ico 0 Z.T) :
    ∃! m, t ∈ Ico (τ (middle S H p m)) (τ (middle S H p (m+1))) := by
  have h₀ : (τ ∘ middle S H p) 0 = 0 := by
    simp [Damping.Waits.middle,Damping.Waits.nodeStart,d.zero]
  obtain ⟨m,_,hm⟩ := Damping.Terminal.cover_after d.edge_strict d.edge_limit
    (h₀.trans_le ht.1) ht.2
  refine ⟨m,hm,fun j hj => ?_⟩
  have h₁ : j < m+1 := d.edge_strict.lt_iff_lt.mp (hj.1.trans_lt hm.2)
  have h₂ : m < j+1 := d.edge_strict.lt_iff_lt.mp (hm.1.trans_lt hj.2)
  omega

end EdgeClock

/-- The active set in each estimate is exactly that of its edge.
The factor L is the lower bound in units of the generation frequency. -/
structure EdgeFloor (a R c T L : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (e : Label ↪ ℕ)
    (Z : Q.Trajectory) (τ : ℕ → ℝ) : Prop extends EdgeClock a R c T S H p Z τ where
  lower : ∀ m, ∀ t ∈ closedEdge S H p τ m,
    E/2 ≤ ∑ i ∈ activeAt m, (Z.x t (e i) ^ 2 + Z.v t (e i) ^ 2)
  frequency : ∀ m, ∀ i ∈ activeAt m, L * Damping.Waits.freq R a (m/4) ≤ freq (e i)

namespace FiniteEstimates
variable (g : FiniteEstimates a R c T K α E μ B U S H p C)
include g

theorem limit_edge (r : Recorded C Q) (h : Stage.Schedule a R U S H)
    (hK : 0 ≤ K) (hα : 0 < α)
    (hsmall : 2 * (∑' i, envelope (factor (ceiling K) T) α S i ^ 2) ≤ E/4)
    (W : Z.Nodes (nodeTime C)) {m : ℕ} {t : ℝ}
    (ht : t ∈ closedEdge S H p W.a m) :
    E/2 ≤ ∑ i ∈ activeAt m, (Z.x t (e i) ^ 2 + Z.v t (e i) ^ 2) ∧
    ∀ n ∉ (activeAt m).map e,
      |Z.x t n| ≤ fill e (envelope (factor (ceiling K) T) α S) n ∧
      |Z.v t n| ≤ fill e (envelope (factor (ceiling K) T) α S) n := by
  have hlr : ∀ᶠ N in atTop, nodeTime C N (middle S H p m) ≤
      nodeTime C N (middle S H p (m+1)) :=
    Eventually.of_forall fun N => node_mono C N
      ((middle_strictMono S H p).monotone (Nat.le_succ m))
  obtain ⟨u,_,hu,hlim⟩ := W.closed_arc r.within hlr ht
  have hf : ∀ᶠ N in atTop, m < 4 * W.stage N := by
    filter_upwards [W.grows.eventually (eventually_gt_atTop m)] with N hN
    omega
  constructor
  · have hsum := tendsto_finsetSum
      (f := fun i N => Q.X (W.stage N) (u N) (e i) ^ 2 + Q.V (W.stage N) (u N) (e i) ^ 2)
      (a := fun i => Z.x t (e i) ^ 2 + Z.v t (e i) ^ 2) (activeAt m)
      (fun i _ => ((hlim (e i)).1.pow 2).add ((hlim (e i)).2.pow 2))
    apply ge_of_tendsto hsum
    filter_upwards [hu,hf] with N hN hm using g.finite_edge_floor r h hK hα hsmall hm hN
  intro n hn
  have hb := (hu.and hf).mono fun _ hu' => g.edge_passive r hK hu'.2 hu'.1 hn
  exact ⟨le_of_tendsto (hlim n).1.abs (hb.mono fun _ h' => h'.1),
    le_of_tendsto (hlim n).2.abs (hb.mono fun _ h' => h'.2)⟩

theorem edge_floor (r : Recorded C Q) (h : Stage.Schedule a R U S H)
    (hc : 0 < c) (hK : 0 ≤ K) (hα : 0 < α)
    (hsmall : 2 * (∑' i, envelope (factor (ceiling K) T) α S i ^ 2) ≤ E/4)
    (hL : 0 ≤ L) (hl : ∀ i, L * Damping.Waits.freq R a i.1 ≤ freq (e i))
    (W : Z.Nodes (nodeTime C)) : EdgeFloor a R c T L S H p e Z W.a := by
  refine ⟨g.node_clock r h hc W,fun _ _ ht => (g.limit_edge r h hK hα hsmall W ht).1,?_⟩
  intro m i hi
  have hm : m/4 ≤ i.1 := by rcases mem_active_generation hi with h'|h' <;> omega
  exact (mul_le_mul_of_nonneg_left (Damping.Waits.freq_mono h.rpos.le h.growth.le hm)
    hL).trans (hl i)

/-- Applied directly to the output of finite approximation. The
trajectory can be any of its compactness limits. -/
theorem tailfloor (r : Recorded C Q) (h : Stage.Schedule a R U S H)
    (hc : 0 < c) (hK : 0 ≤ K) (hα : 0 < α)
    (hsmall : 2 * (∑' i, envelope (factor (ceiling K) T) α S i ^ 2) ≤ E/4)
    (hL : 0 < L) (hl : ∀ i, L * Damping.Waits.freq R a i.1 ≤ freq (e i))
    (Z : Q.Trajectory) : ∃ τ, EdgeFloor a R c T L S H p e Z τ ∧
      ∀ m, ∀ t ∈ closedEdge S H p τ m, ∀ n ∉ (activeAt m).map e,
        |Z.x t n| ≤ fill e (envelope (factor (ceiling K) T) α S) n ∧
        |Z.v t n| ≤ fill e (envelope (factor (ceiling K) T) α S) n := by
  obtain ⟨W⟩ := Z.nodes _ r.within
  exact ⟨W.a,g.edge_floor r h hc hK hα hsmall hL.le hl W,
    fun _ _ ht => (g.limit_edge r h hK hα hsmall W ht).2⟩

end FiniteEstimates
end Kirchhoff.Unified.Join
