module

public import Weights.ClusterForecastShift
public import Weights.ClusterForecastBudget
public import Weights.ClusterCalendar

@[expose] public section

/-!
# One large-frequency threshold for all appended histories

The constants for the history products may increase after both
coefficients of the comparison envelope are known. They are independent
of the integer choices and the number of measured labels.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade Stage Weights.Cluster Filter Real
open Damping.Waits (cutoff middle)
open scoped Topology

def historySize (H T F L A J : ℝ) :=
  max (max 1 T) (max (max (Damping.Arcs.ceiling H) F) (max L (max (2*A) (2*J))))

def historyBound (B C L μ : ℝ) :=
  max (max 1 C) (max L (max (4*B^2*(1+B)) (2*(1-exp (-μ))⁻¹)))

structure Threshold (a R α β H X : ℝ) (U S V : ℕ → ℝ) (K W : ℕ) : Prop where
  ready : Ready a R α U S V K
  exponent : α ≤ R
  allowance : total a R U V ≤ 1/2
  gain : ∀ I : Finset Label, shiftCost β (2*H) * (∑ j : I, cutoff α S j.val.1) ≤ 1
  slope : ∀ I : Finset Label, ∑ j : I, Damping.Waits.freq R a j.val.1 * cutoff α S j.val.1 ≤ 1
  size : 14*X ≤ R
  small : boxFactor a X (Fintype.card Letter) R ≤ 1
  clock : ∀ p, Allowed S V W p → ∀ M,
    Budget a X (timeUnit a R S V p) (weight a R α U S V p K M)
      (middle S V p M) (middle S V p (M+1))

variable {a R α β H B C L X μ : ℝ} {U S V : ℕ → ℝ} {K W : ℕ}

theorem historyBound_one (B C L μ : ℝ) : 1 ≤ historyBound B C L μ :=
  (le_max_left ..).trans (le_max_left ..)

theorem threshold_eventually {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (β : ℝ) (hH : 0 ≤ H)
    (hX : 1 ≤ X) (K W : ℕ) :
    ∀ᶠ R : ℝ in atTop, Threshold a R α β H X (𝒰 R) (𝒮 R) (ℋ R) K W := by
  have hs := family_shift h hα (zero_le_one.trans (shiftCost_one β (mul_nonneg zero_le_two hH)))
  filter_upwards [eventually_budget h hα hX K W (Fintype.card Letter),
    eventually_ge_atTop α,h.total_tendsto.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    hs,family_sum h hα 1 one_pos zero_le_one one_pos] with R hb ha ht hg hm
  obtain ⟨hr,hR,hb,hc⟩ := hb
  refine ⟨hr,ha,ht,hg,?_,hR,hb,fun p hp M => hc p hp M _ le_rfl⟩
  intro I
  rw [Finset.sum_coe_sort I (fun j => Damping.Waits.freq R a j.1 * cutoff α (𝒮 R) j.1)]
  simpa only [Stage.moment,pow_one,one_mul,Real.rpow_one] using hm I

theorem Threshold.tube (h : Threshold a R α β H X U S V K W) (I : Finset Label) :
    ∑ j : I, tolerance (Damping.Waits.freq R a j.val.1) ≤ 1 := by
  refine le_trans ?_ (h.slope I)
  apply Finset.sum_le_sum
  intro j _
  have h₁ := cutoff_le_one h.ready.toSchedule h.ready.alpha j.val.1
  have h₂ := h.ready.scale.trans
    (Damping.Waits.le_freq h.ready.rpos.le h.ready.growth.le j.val.1)
  exact (tolerance_square h.ready h.exponent _).trans
    ((sq _).trans_le (mul_le_mul_of_nonneg_right (h₁.trans h₂) (cutoff_pos ..).le))

theorem discarded_floor (h : Ready a R α U S V K) (hα : α ≤ R)
    {j : Label} {M : ℕ} (hj : j ∉ oldLabels K M) (p : ℕ → ℕ) (i : ℕ) :
    exp (-((scale R a j.1)^2)/4) ≤ weight a R α U S V p K M i := by
  refine le_trans ?_ ((recent_cutoff h hj).trans (h.delta_le ..))
  apply le_of_sq_le_sq _ (cutoff_pos ..).le
  rw [sq (exp _),← exp_add,show -((scale R a j.1)^2)/4 + -((scale R a j.1)^2)/4 =
    -((scale R a j.1)^2)/2 by ring]
  exact tolerance_square h hα _

end Kirchhoff.Unified.Forecast.Packet
