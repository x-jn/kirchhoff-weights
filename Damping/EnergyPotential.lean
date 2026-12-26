module

public import Damping.EnergyDefs

@[expose] public section

/-!
# The Kirchhoff potential on a half-line

The coefficient only needs to be continuous on the nonnegative half-line.
An auxiliary constant extension is used for differentiation at zero. All
values and estimates are independent of the extension off that half-line.
-/

noncomputable section

open Set MeasureTheory Filter

namespace Damping.Energy

variable {m : ℝ → ℝ} {μ S : ℝ}

theorem potential_integrable (hm : ContinuousOn m (Ici 0)) (hS : 0 ≤ S) :
    IntervalIntegrable m volume 0 S :=
  ContinuousOn.intervalIntegrable_of_Icc hS (hm.mono Icc_subset_Ici_self)

theorem potential_ge (hm : ContinuousOn m (Ici 0)) (hμm : ∀ r ≥ 0, μ ≤ m r)
    (hS : 0 ≤ S) : μ * S ≤ potential m S := by
  have h := intervalIntegral.integral_mono_on hS
    (intervalIntegrable_const (c := μ)) (potential_integrable hm hS)
    (fun r hr => hμm r hr.1)
  simpa only [potential, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm S] using h

private theorem continuous_extension (hm : ContinuousOn m (Ici 0)) :
    Continuous (fun r : ℝ => m (max 0 r)) :=
  hm.comp_continuous (continuous_const.max continuous_id) (fun r => mem_Ici.mpr (le_max_left 0 r))

private theorem potential_extension (m : ℝ → ℝ) (hS : 0 ≤ S) :
    potential m S = ∫ r in (0 : ℝ)..S, m (max 0 r) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hS]
  intro r hr
  exact (congrArg m (max_eq_right hr.1)).symm

theorem hasDerivWithinAt_potential (hm : ContinuousOn m (Ici 0))
    {J : Set ℝ} {s : ℝ → ℝ} {r t : ℝ} (hs : ∀ t, 0 ≤ s t)
    (hds : HasDerivWithinAt s r J t) :
    HasDerivWithinAt (fun x => potential m (s x)) (m (s t) * r) J t := by
  have hcm := continuous_extension hm
  have hd := (hcm.integral_hasStrictDerivAt 0 (s t)).hasDerivAt
  have hder := hd.comp_hasDerivWithinAt t hds
  have hEq : (fun x => potential m (s x)) =
      (fun S => ∫ r in (0 : ℝ)..S, m (max 0 r)) ∘ s :=
    funext fun x => potential_extension m (hs x)
  rw [hEq]
  simpa only [max_eq_right (hs t)] using hder

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ} {u v : Y → E}

theorem strain_nonneg (ν : Measure Y) (ω : Y → ℝ) (u : Y → E) :
    0 ≤ Local.strain ν ω u :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem total_ge (hm : ContinuousOn m (Ici 0)) (hμm : ∀ r ≥ 0, μ ≤ m r)
    (ν : Measure Y) (ω : Y → ℝ) (u v : Y → E) :
    (∫ y, ‖v y‖ ^ 2 ∂ν) + μ * Local.strain ν ω u ≤ total ν ω m u v :=
  add_le_add le_rfl (potential_ge hm hμm (strain_nonneg ν ω u))

theorem total_nonneg (hm : ContinuousOn m (Ici 0)) (hμ : 0 ≤ μ)
    (hμm : ∀ r ≥ 0, μ ≤ m r) (ν : Measure Y) (ω : Y → ℝ) (u v : Y → E) :
    0 ≤ total ν ω m u v :=
  (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (mul_nonneg hμ (strain_nonneg ν ω u))).trans (total_ge hm hμm ν ω u v)

end Damping.Energy
