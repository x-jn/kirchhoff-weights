module

public import Unified.EdgeFloorClock

@[expose] public section

/-!
# Exact active sets on the stopped finite chains

For each closed edge, the estimate at every passive node bounds both
components during the entire following step. The proof uses the actual
active set of this edge, even for an endpoint shared with its neighbour.
-/

noncomputable section
namespace Kirchhoff.Unified.Join

open Cascade Cascade.Frequencies Filter Set Duration Damping.Arcs
open Damping.Terminal (Approximation)
open Damping.Waits (middle middle_four middle_strictMono)
open Kirchhoff.Analysis.Limit (summable_sq)

variable {a R c T K β E α μ B : ℝ} {γ : ℝ → ℝ}
    {U S H : ℕ → ℝ} {p : ℕ → ℕ} {e : Label ↪ ℕ}
    {C : Family e β γ (boundary S H p)} {Q : Approximation β E γ}

def closedEdge (S H : ℕ → ℝ) (p : ℕ → ℕ) (t : ℕ → ℝ) (m : ℕ) : Set ℝ :=
  Icc (t (middle S H p m)) (t (middle S H p (m+1)))

theorem edge_envelope_sum (e : Label ↪ ℕ) (h : Stage.Schedule a R U S H)
    (hα : 0 < α) (F : ℝ) :
    Summable (fun n => fill e (envelope F α S) n ^ 2) := by
  apply summable_sq
  rw [summable_fill_iff]
  have hz : Summable (Damping.Waits.cutoff α S) := by simpa using fixed_moment h hα 0
  exact (Terminal.GaussianMajorant.summable_labels hz
    (fun j => (Stage.cutoff_pos _ _ j).le)).mul_left F

namespace FiniteEstimates
variable (g : FiniteEstimates a R c T K α E μ B U S H p C)
include g

theorem edge_passive (r : Recorded C Q) (hK : 0 ≤ K) {N m : ℕ} (hm : m < 4*N)
    {t : ℝ} (ht : t ∈ closedEdge S H p (nodeTime C N) m)
    {n : ℕ} (hn : n ∉ (activeAt m).map e) :
    |Q.X N t n| ≤ fill e (envelope (factor (ceiling K) T) α S) n ∧
    |Q.V N t n| ≤ fill e (envelope (factor (ceiling K) T) α S) n := by
  have h0 : middle S H p 0 = 0 := by
    simpa using (middle_four S H p 0).trans (boundary_zero S H p)
  have h4 : middle S H p (4*N) = boundary S H p N := middle_four S H p N
  have hA := envelope_nn (factor_nonneg (hK.trans (ceiling_ge hK)) T) α S
  rw [r.x,r.v]
  refine passive e (C N).motion hA (middle_strictMono S H p) h0 h4.symm hm ?_ ?_ hn
  · intro s hs i hi hn' u hu
    have hsn := (Finset.mem_Ico.mp hs).2.trans_le
      (((middle_strictMono S H p).monotone hm).trans_eq h4)
    exact (g.windows N s hsn).component (g.durations N s hsn).2 hi
      (g.passive_nodes N m hm s hs i hi hn') hu
  rw [start_spans h0 hm.le,start_spans h0 hm]
  exact ht

/-- The precise finite version of the lower bound, on both copies
of a shared endpoint. The approximation need not expose its auxiliary
packet or passive envelope. -/
theorem finite_edge_floor (r : Recorded C Q) (h : Stage.Schedule a R U S H)
    (hK : 0 ≤ K) (hα : 0 < α)
    (hsmall : 2 * (∑' i, envelope (factor (ceiling K) T) α S i ^ 2) ≤ E/4)
    {N m : ℕ} (hm : m < 4*N)
    {t : ℝ} (ht : t ∈ closedEdge S H p (nodeTime C N) m) :
    E/2 ≤ ∑ i ∈ activeAt m, (Q.X N t (e i) ^ 2 + Q.V N t (e i) ^ 2) := by
  have htime : t ∈ Icc 0 (Q.finish N) :=
    ⟨(r.within N _).1.trans ht.1,ht.2.trans (r.within N _).2⟩
  have hl := Q.lower N (by omega) t htime
  have hem : modalEnergy β (Q.X N) (Q.V N) t ∈ Ioc 0 1 :=
    ⟨by linarith only [hl,Q.energy_pos],(Q.upper N t htime).trans Q.energy_le⟩
  obtain ⟨G,hG⟩ := Q.support N
  have hx : Summable (fun n => Q.X N t n ^ 2) := by
    apply summable_of_ne_finset_zero (s := G)
    intro n hn
    simp [(hG t htime n hn).1]
  have hv : Summable (fun n => Q.V N t n ^ 2) := by
    apply summable_of_ne_finset_zero (s := G)
    intro n hn
    simp [(hG t htime n hn).2]
  have hcap : 2 * (∑' n, fill e (envelope (factor (ceiling K) T) α S) n ^ 2) ≤ E/4 := by
    rwa [tsum_fill_sq]
  have hactive : E/2 ≤ ∑ n ∈ (activeAt m).map e, (Q.X N t n ^ 2 + Q.V N t n ^ 2) := by
    refine le_trans (b := modalEnergy β (Q.X N) (Q.V N) t - E/4)
      (by linarith only [hl]) ?_
    apply Escape.active_of_passive (B := 0) (G := 0) Q.hβ hem
      ⟨le_rfl,by linarith only [Q.hβ.1]⟩ le_rfl hx hv _
      (edge_envelope_sum e h hα _) hcap (fun _ hn => g.edge_passive r hK hm ht hn)
    simp [modalEnergy,modalStrain]
  simpa only [Finset.sum_map] using hactive

end FiniteEstimates
end Kirchhoff.Unified.Join
