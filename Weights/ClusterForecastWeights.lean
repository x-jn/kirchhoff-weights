module

public import Damping.TransferWeights
public import Unified.ForecastScale
public import Unified.StagePassiveBox

@[expose] public section

/-!
# Frequency and damping costs on the final edge

Every stamp with a successor is a genuine time step in the units of
the source generation. The terminal stamp is deliberately excluded.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Set
open Damping.Waits (freq err nodeGen_of_edge clock_le_err)
open Damping.Transfer.Modal (relative decay cost_active)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α β B F H : ℝ} {U : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}

local notation "e" => Fin.last M
local notation "W" => c.trialWeight a R α U K

theorem last_step_weight (hr : Ready a R α U c.short c.long K)
    {i j : c.Time e} (hj : j.val = i.val+1) :
    err U R a (M/4) ≤ W (c.stamp e i) ∧
      (Damping.Waits.freq R a (M/4))⁻¹ ≤ W (c.stamp e i) := by
  have h : radius a R U c.short c.long c.out (c.stamp e i) ≤ W (c.stamp e i) :=
    Damping.Extension.radius_le_weight (α := α) (c.stamp_mem e i).1 (delta_pos ..).le
  rw [radius,nodeGen_of_edge c.short c.long c.out (c.stamp_mem e i).1 (c.stamp_lt hj)] at h
  exact ⟨h,(clock_le_err hr.rpos hr.growth hr.one (M/4)).trans h⟩

omit [NeZero p] in
theorem last_active_bounds (h : Forecast.EdgeBox a R β B F H U c.short c.long ω γ M)
    {l : Label} (hl : l ∈ activeAt M) :
    |relative a R (M/4) ω l| ≤ H ∧
      decay a R β (M/4) ω γ l ∈ Icc 0 H ∧
      decay a R β (M/4) ω γ l ≤ err U R a (M/4) := by
  have hm := active_subset (Nat.lt_succ_self M) hl
  have hr := (h.active hm hl).trans h.bound
  refine ⟨hr,⟨?_,(h.shear hm).trans hr⟩,?_⟩
  · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h.sign l hm))
      (zero_le_one.trans (h.unit _))
  simpa only [cost_active hl,mul_one] using h.drag_cost hm

end Kirchhoff.Unified.Stage.Restore.Clock
