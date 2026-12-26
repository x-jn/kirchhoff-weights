module

public import Unified.ForecastActual
public import Unified.StageRunData

@[expose] public section

/-!
# One transverse speed for all four moving marks

First compactness gives a velocity in energy units. The lower
frequency bound on the source edge then turns this into a lower
bound for the derivative in that edge's clock.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade Cascade.Factors
open Cascade.MarkTemplates (Key Return)
open Weights.CutReference (MovingMarks)
open Filter Set
open scoped Topology

variable {β E a f g ρ : ℝ} {B : Fin 4 → Return} {V : Set Key}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {k : Key} {S : Set Data}

theorem Patch.velocity (h : Patch m k S) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ q ∈ S, b ≤ (m.state k q).2 0 := by
  by_cases hS : S.Nonempty
  · have hs : ContinuousOn (m.state k) S :=
      fun q hq => (h.state q hq).continuousAt.continuousWithinAt
    have hu : ContinuousOn (fun q => (m.state k q).2 0) S :=
      (continuous_apply 0).comp_continuousOn hs.snd
    obtain ⟨q,hq,hmin⟩ := h.compact.exists_isMinOn hS hu
    have hp : 0 < (m.state k q).2 0 := (h.mark q hq).section_mem.2.1
    filter_upwards [(gt_mem_nhds hp).filter_mono nhdsWithin_le_nhds] with b hb x hx
    exact hb.le.trans (hmin hx)
  exact Eventually.of_forall fun _ p hp => (hS ⟨p,hp⟩).elim

theorem Patches.velocities (h : Patches m a f g ρ) :
    ∃ b > (0:ℝ), ∀ j, ∀ q ∈ region a f g β E ρ j, b ≤ (m.state (vertex a f g j) q).2 0 := by
  have h₀ : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := eventually_mem_nhdsWithin
  exact (h₀.and (eventually_all.mpr fun j => (h j).velocity)).exists

theorem Patches.parameters (h : Patches m a f g ρ) :
    ∀ᶠ H : ℝ in atTop, ∀ j, ∀ q ∈ region a f g β E ρ j,
      1 ≤ H*q.1.1 ∧ q.1.1 ≤ H ∧ q.1.2 ≤ H := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_all.mpr fun j => (h j).ranges]
    with H hH hh j q hq
  obtain ⟨hb,he,_⟩ := hh j q hq
  exact ⟨(by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hH).mp hb.1),hb.2,he⟩

variable {R A L H : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {U S₀ H₀ : ℕ → ℝ}
    {M n : ℕ}
open Damping.Waits Stage.Restore
open Damping.Transfer.Modal (relative)

theorem low_derivative (h : EdgeBox a R β A L H U S₀ H₀ ω γ M) (hn : n = M ∨ n = M+1) :
    L⁻¹ ≤ relative a R (M/4) ω (low n) := by
  have hl : low n ∈ activeAt M := support_mem hn (low_support n)
  have hg : M/4 ≤ (low n).1 := by simp only [low]; omega
  have hc := h.schedule
  have hf := (freq_mono hc.rpos.le hc.growth.le hg).trans
    (h.lo _ (active_subset (Nat.lt_succ_self M) hl))
  unfold relative
  rw [inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le h.dual),
    div_mul_eq_mul_div,le_div_iff₀ (Damping.Waits.freq_pos hc.rpos hc.apos _),one_mul,mul_comm]
  exact hf

theorem edge_rates (h : EdgeBox a R β A L H U S₀ H₀ ω γ M) (i : Label) (hi : i ∈ activeAt M) :
    |relative a R (M/4) ω i| ≤ H ∧ relative a R (M/4) ω i ^ 2 ≤ H := by
  have hh := h.active (active_subset (Nat.lt_succ_self M) hi) hi
  exact ⟨hh.trans h.bound,(sq_le_sq.mpr (hh.trans (le_abs_self _))).trans h.size⟩

end Kirchhoff.Unified.Forecast.Native
