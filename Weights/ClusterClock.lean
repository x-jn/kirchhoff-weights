module

public import Weights.ClusterCalendar
public import Weights.ClusterTube

@[expose] public section

/-!
# Flight indices and bounds uniform in the choice of waits

The lower physical duration uses only the first flight of the edge.
Different prefixes may choose different outgoing counts while keeping
this lower bound and the total history estimate.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Damping.Waits Finset
open Kirchhoff.Unified.Stage (Allowed Schedule total)

variable {a R B C T β : ℝ} {U S W : ℕ → ℝ} {p : ℕ → ℕ} {J N i m : ℕ}

def wholeEdge (S W : ℕ → ℝ) (p : ℕ → ℕ) : ℕ → ℕ :=
  generation (edgeSteps S W p) (fun _ => by unfold edgeSteps; omega)

theorem wholeEdge_mem (S W : ℕ → ℝ) (p : ℕ → ℕ) (i : ℕ) :
    middle S W p (wholeEdge S W p i) ≤ i ∧ i < middle S W p (wholeEdge S W p i + 1) :=
  mem_Ico.mp (generation_mem (g := edgeSteps S W p) (fun _ => by unfold edgeSteps; omega) i)

theorem wholeEdge_eq (h : middle S W p m ≤ i) (h' : i < middle S W p (m+1)) :
    wholeEdge S W p i = m :=
  generation_eq (g := edgeSteps S W p) (fun _ => by unfold edgeSteps; omega) h h'

theorem wholeEdge_lt (h : i < middle S W p N) : wholeEdge S W p i < N :=
  (middle_strictMono S W p).lt_iff_lt.mp ((wholeEdge_mem S W p i).1.trans_lt h)

theorem timeUnit_edge (S W : ℕ → ℝ) (p : ℕ → ℕ) (i : ℕ) :
    timeUnit a R S W p i = (freq R a (wholeEdge S W p i / 4))⁻¹ := by
  rw [timeUnit,nodeGen_of_edge S W p (wholeEdge_mem S W p i).1 (wholeEdge_mem S W p i).2]

theorem timeUnit_pos (h : Schedule a R U S W) (p : ℕ → ℕ) (i : ℕ) :
    0 < timeUnit a R S W p i := inv_pos.mpr (freq_pos h.rpos h.apos _)

theorem timeUnit_total (h : Schedule a R U S W) (hp : Allowed S W J p)
    (hb : 2 * B^2 * (Unified.Stage.count J * total a R U W) ≤ 1) (N : ℕ) :
    cost N (fun i => 2 * B ^ 2 * timeUnit a R S W p i) ≤ 1 := by
  rw [cost,← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hb
  refine le_trans ?_ (h.sum_radius hp N)
  exact sum_le_sum fun i _ => clock_le_err h.rpos h.growth h.one (nodeGen S W p i)

def edgeLower (R a t : ℝ) (m : ℕ) := (freq R a (m/4))⁻¹ * t

theorem edgeLower_pos (h : Schedule a R U S W) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    0 < edgeLower R a t m := mul_pos (inv_pos.mpr (freq_pos h.rpos h.apos _)) ht

theorem edgeLower_le (h : Schedule a R U S W) {D : ℕ → ℝ} {t : ℝ}
    (ht : t ≤ D (middle S W p m)) :
    edgeLower R a t m ≤ timeUnit a R S W p (middle S W p m) * D (middle S W p m) := by
  rw [edgeLower,timeUnit,nodeGen_middle]
  exact mul_le_mul_of_nonneg_left ht (inv_pos.mpr (freq_pos h.rpos h.apos _)).le

open MeasureTheory

theorem stage_scale {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
    {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {w : Candidate σ r} {low : ℕ → ι} {θ : ℕ → ℝ}
    (h : Schedule a R U S W) (hp : Allowed S W J p)
    (hb : 2 * B^2 * (Unified.Stage.count J * total a R U W) ≤ 1)
    (hB : 1 ≤ B) (hT : T ≤ B) (hC : 1 ≤ C)
    (hr : ∀ j, 14*C ≤ r j) (hσ : ∀ j, ‖σ j‖ + 2 ≤ C * r j)
    (hz : ∀ j, ‖w.seed ν β low θ j‖ ≤ C) (N : ℕ) :
    w.Scale (ν := ν) (β := β) (T := T) (ρ := timeUnit a R S W p) low θ N B C :=
  ⟨hB,hT,fun i _ => timeUnit_pos h p i,timeUnit_total h hp hb N,hC,hr,hσ,hz⟩

end Kirchhoff.Weights.Cluster
