module

public import Weights.ClusterPassive
public import Weights.ClusterClock
public import Weights.ClusterParameter

@[expose] public section

/-!
# Loss over a matched packet chain

The linear damping parameter has the edge scale U n / λ n times at
most the label weight. Summing the true dissipated energy gives a
lower bound at the last middle, uniform in the number of flights.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Finset
open Damping.Waits (freq ups err)
open Kirchhoff.Unified.Stage (Allowed Schedule total Ready)
open Damping.Arcs (boost ceiling_ge)

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T B C H : ℝ} {ρ : ℕ → ℝ} {N : ℕ}
  {hβ : 0 ≤ β} {hp : ∀ i, dissipative ν (phase σ r (ρ i))} {hT : 0 ≤ T}
  {low : ℕ → ι} {θ : ℕ → ℝ} {w : Candidate σ r} {L : ℕ → ι → ℝ}

def totalLossFactor (H T : ℝ) (J : ℕ) :=
  4 * Damping.Arcs.ceiling H * T * Unified.Stage.count J

namespace Candidate.Agreement

theorem drop (u : w.Agreement hβ hp hT low θ N) {n : ℕ} (hn : n ≤ N) :
    w.value n + (∑ i ∈ range n, w.spent hβ hp hT low θ i) = w.value 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_comm _ (w.spent hβ hp hT low θ n),
      ← add_assoc,u.budget n hn,ih (Nat.le_of_succ_le hn)]

theorem one_loss (u : w.Agreement hβ hp hT low θ N)
    (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (m : w.Window (ν := ν) (β := β) (T := T) (ρ := ρ) low N H L)
    (hB : β + H + 1 ≤ B) {i : ℕ} (hi : i < N) {e : ℝ}
    (b : ParameterScale ν H e (phase σ r (ρ i)) (L i)) :
    0 ≤ w.spent hβ hp hT low θ i ∧
      w.spent hβ hp hT low θ i ≤ 4 * Damping.Arcs.ceiling H * T * e := by
  refine (m.profile i hi).loss_bound (w.trajectory_solves hβ hp hT low θ i)
    ((u.node_energy i hi.le).trans_le (m.energy i hi)) (u.initial_load s m hB hi)
    b.scale ?_ (w.duration_mem hβ hp hT low θ i)
  intro j
  filter_upwards [b.damp j] with q hq
  refine hq.2.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two b.scale))
  unfold excess
  nlinarith only [b.one j,(m.profile i hi).one]

theorem terminal_energy (u : w.Agreement hβ hp hT low θ N)
    (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (m : w.Window (ν := ν) (β := β) (T := T) (ρ := ρ) low N H L)
    (hB : β + H + 1 ≤ B) (hH : 0 ≤ H) {e : ℕ → ℝ} {t : ℝ}
    (b : ∀ i < N, ParameterScale ν H (e i) (phase σ r (ρ i)) (L i))
    (ht : (∑ i ∈ range N, e i) ≤ t) :
    w.value 0 - 4 * Damping.Arcs.ceiling H * T * t ≤ w.value N := by
  have hc := hH.trans (ceiling_ge hH)
  have h₁ := sum_le_sum (s := range N) fun i hi =>
    (u.one_loss s m hB (mem_range.mp hi) (b i (mem_range.mp hi))).2
  rw [← mul_sum] at h₁
  have hs := h₁.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  linarith only [hs,u.drop le_rfl]

end Candidate.Agreement

open Kirchhoff.Cascade Damping.Clusters Damping.Clusters.Narrow

variable {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ}
  {a R α M : ℝ} {S W : ℕ → ℝ} {p : ℕ → ℕ} {k : ℕ} {c d : Label → ℝ}
  (F : Narrow Label U ω γ c (fun i => freq R a i.1))
  (hβ₁ : β ≤ 1) (hd : ∀ i, d i ∈ phaseWindow γ (c i) (freq R a i.1))

def stageWeight (R a : ℝ) (S W : ℕ → ℝ) (p : ℕ → ℕ) (K : Finset Label)
    (i : ℕ) (j : K) : ℝ :=
  edgeWeight R a (wholeEdge S W p i) j.val

theorem stage_parameter_scale (hs : Ready a R α (ups γ R a M) S W k)
    (hM : 1 ≤ M) (hMH : M ≤ H)
    (hcap : ∀ i, F.windows.hi i ≤ M * freq R a i.1)
    (hact : ∀ m i, i ∈ activeAt m → F.windows.hi i ≤ M * freq R a (m/4))
    (K : Finset Label) (p : ℕ → ℕ) (i : ℕ) :
    ParameterScale (F.truncatedLaw hβ₁ hd K) H
      (Unified.Stage.radius a R (ups γ R a M) S W p i)
      (phase (centres β γ d K) (fun j => freq R a j.val.1) (timeUnit a R S W p i))
      (stageWeight R a S W p K i) := by
  rw [timeUnit_edge,Unified.Stage.radius,Damping.Waits.nodeGen_of_edge S W p
    (wholeEdge_mem S W p i).1 (wholeEdge_mem S W p i).2]
  exact physical_parameter_scale F hβ₁ hd hs hM hMH hcap hact K _

end Kirchhoff.Weights.Cluster
