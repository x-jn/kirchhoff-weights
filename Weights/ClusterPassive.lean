module

public import Weights.ClusterJoin
public import Weights.ClusterTube
public import Weights.ClusterInitial

@[expose] public section

/-!
# Finite prefixes from the central variables

At a matched path all energies are known. A weighted initial bound
involving only the prescribed coordinates suffices for the local
oscillator estimates. The missing velocity has weight zero in the
initial budget.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (boost Control factor)

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T H B C : ℝ} {ρ : ℕ → ℝ} {N : ℕ}

theorem initialBudget_replaceV {L : ι → ℝ} (κ : ι → ℝ) {low : ι}
    (hl : L low = 1) (z : ι → Pair) (v : ℝ) :
    initialBudget L κ (replaceV low z v) = initialBudget L κ z := by
  refine sum_congr rfl ?_
  intro j _
  by_cases h : j = low
  · subst j
    simp [excess,hl]
  simp [replaceV,h]

omit [Fintype ι] in
theorem packet_norm (z : Packets σ r) (j : ι) :
    ‖z j‖ ≤ ‖central z j‖ + ‖oscillation z j‖ := by
  have hn : 0 ≤ ‖central z j‖ + ‖oscillation z j‖ := by positivity
  refine (ContinuousMap.norm_le _ hn).mpr ?_
  intro q
  have he : z j q = central z j + oscillation z j q := by
    rw [← assemble_apply,assemble_central]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((oscillation z j).norm_coe_le_norm q))

namespace Candidate

variable (low : ℕ → ι) (w : Candidate σ r)

/-- Frequency bounds and the prescribed weighted central data per flight. -/
structure Window (N : ℕ) (H : ℝ) (L : ℕ → ι → ℝ) : Prop where
  profile : ∀ i < N, Profile ν β H T (excess (L i)) (phase σ r (ρ i))
  unit : ∀ i < N, ∀ j, 1 ≤ L i j
  active : ∀ i < N, L i (low i) = 1
  energy : ∀ i < N, w.value i ≤ H
  small : ∀ i < N, boost H T * (Damping.Arcs.ceiling H *
    (4 * initialBudget (L i) (fun j => tolerance (r j)) (w.base i))) ≤ 1

variable {hβ : 0 ≤ β} {hp : ∀ i, dissipative ν (phase σ r (ρ i))} {hT : 0 ≤ T}
  {low w} {θ : ℕ → ℝ} {L : ℕ → ι → ℝ} {ε : ι → ℝ}

namespace Agreement

theorem kernels (u : w.Agreement hβ hp hT low θ N)
    (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (he : ∀ i < N, β + w.value i + 1 ≤ B) :
    Controls N (packed ρ (w.duration hβ hp hT low θ) (w.fieldValue hβ hp hT low θ))
      (fun i => 2 * B ^ 2 * ρ i) := by
  refine s.controls hβ hp hT le_rfl ?_
  intro i hi
  rw [u.node_energy i hi.le]
  exact he i hi

theorem initial_load (u : w.Agreement hβ hp hT low θ N)
    (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (m : w.Window (ν := ν) (β := β) (T := T) (ρ := ρ) low N H L)
    (hB : β + H + 1 ≤ B) {i : ℕ} (hi : i < N) :
    boost H T * load ν β (excess (L i)) (w.trajectory hβ hp hT low θ i 0) ≤ 1 := by
  have he (k : ℕ) (hk : k < N) : β + w.value k + 1 ≤ B :=
    le_trans (add_le_add (add_le_add le_rfl (m.energy k hk)) le_rfl) hB
  have ha := u.kernels s he
  have hg (j : ι) : ‖w.errors hβ hp hT low θ i j‖ ≤ tolerance (r j) := by
    rw [errors_eq,state_zero]
    exact hsmall_sup (w.regular hβ hp hT low θ)
      (fun n hn => ha n (hn.trans hi)) (s.partial_cost hi.le)
      s.size (s.wide j) (s.centre j) (s.seed j)
  have h0 := (u.node_energy i hi.le).trans_le (m.energy i hi)
  rw [trajectory_initial,energy_assemble] at h0
  rw [trajectory_initial]
  refine (m.profile i hi).initial_load h0 hg (m.unit i hi) ?_
  rw [state,restored,initialBudget_replaceV _ (m.active i hi)]
  exact m.small i hi

theorem controls (u : w.Agreement hβ hp hT low θ N)
    (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (m : w.Window (ν := ν) (β := β) (T := T) (ρ := ρ) low N H L)
    (hB : β + H + 1 ≤ B) {i : ℕ} (hi : i < N) :
    Control (Damping.Arcs.ceiling H) T (w.fieldValue hβ hp hT low θ i) :=
  (m.profile i hi).control (w.trajectory_solves hβ hp hT low θ i)
    ((u.node_energy i hi.le).trans_le (m.energy i hi)) (u.initial_load s m hB hi)

theorem seed_amplitude (u : w.Agreement hβ hp hT low θ N)
    (m : w.Window (ν := ν) (β := β) (T := T) (ρ := ρ) low N H L)
    (hN : 0 < N) (j : ι) : ‖w.seed ν β low θ j‖ ≤ 2 * H := by
  have h := (m.profile 0 hN).total ((u.node_energy 0 hN.le).trans_le (m.energy 0 hN))
  rw [trajectory_initial,state_zero,errors_zero,strain_zero,kinetic_zero,
    ← sum_add_distrib] at h
  let z := w.seed ν β low θ
  have hs : position2 ν (assemble z 0) j + velocity2 ν (assemble z 0) j ≤ H * H :=
    (single_le_sum (f := fun i => position2 ν (assemble z 0) i + velocity2 ν (assemble z 0) i)
      (fun i _ => add_nonneg (position2_nonneg ν _ i) (velocity2_nonneg ν _ i))
      (mem_univ j)).trans h
  have hh := ((pair_average ν z (h := 0) (κ := 0) (by simp) j).1).trans hs
  norm_num at hh
  change ‖z j‖ ≤ _
  nlinarith only [hh,(m.profile 0 hN).pos, norm_nonneg (z j)]

theorem passive (u : w.Agreement hβ hp hT low θ N)
    (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (m : w.Window (ν := ν) (β := β) (T := T) (ρ := ρ) low N H L)
    (hB : β + H + 1 ≤ B) {i : ℕ} (hi : i < N) {t : ℝ}
    (ht : t ∈ Icc 0 (w.duration hβ hp hT low θ i))
    {j : ι} (hj : j ≠ low i) (hδ : 0 ≤ (σ j).2) {e : ℝ}
    (hz : ‖w.base i j‖ ≤ e) (he : tolerance (r j) ≤ e) :
    ‖w.trajectory hβ hp hT low θ i t j‖ ≤ (factor (Damping.Arcs.ceiling H) T + 1) * e := by
  have hv (k : ℕ) (hk : k < N) : β + w.value k + 1 ≤ B :=
    le_trans (add_le_add (add_le_add le_rfl (m.energy k hk)) le_rfl) hB
  refine (packet_norm _ _).trans (w.passive_trace hβ hp hT low θ u.duration_pos
    u.joins (u.kernels s hv) s.total s.size (s.wide j) (s.centre j) hδ (s.seed j)
    he hi ht (s.unit i hi).le (u.controls s m hB hi) ?_)
  simpa only [state,restored,replaceV,ite_eq_right hj] using hz

end Agreement

end Candidate

end Kirchhoff.Weights.Cluster
