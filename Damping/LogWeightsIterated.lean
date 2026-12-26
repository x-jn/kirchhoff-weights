module

public import Damping.PowersTransport
public import Damping.LogWeightsPhysical
public import Weights.WaitExamples

@[expose] public section

/-!
# Logarithmic families above the critical Gevrey boundary

An iterated-log weight from the undamped theory can be evaluated at the
new frequency x^(1−2σ). Taking its outer exponent equal to two gives
one admissible weight dominating every first-log correction with
exponent strictly above one.
-/

noncomputable section

open Set Filter Real MeasureTheory Kirchhoff.Weights.Examples

namespace Damping.String

theorem AllWeights.of_eventually_le {a b : ℕ → ℝ} {φ ψ : ℝ → ℝ}
    (h : AllWeights ψ a b) (hle : ∀ᶠ x in atTop, φ x ≤ ψ x) : AllWeights φ a b := by
  intro Θ hΘ q hq
  apply (h Θ hΘ q hq).of_norm_bounded_eventually_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hle] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hΘ.le))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)

end Damping.String

namespace Damping.LogWeights

variable {δ σ p β : ℝ}

def iteratedWeight (σ β x : ℝ) : ℝ := iterLogPower β (x^(1-2*σ))

theorem iterated_weight (hlt : σ < 1/4) (β : ℝ) : Weight (iteratedWeight σ β) :=
  Powers.pullback_weight (d := 1-2*σ) (ψ := iterLogPower β) (by linarith)
    ⟨(iterLogPower_weight β).2,(iterLogPower_weight β).1⟩

theorem integral_iterated_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (β : ℝ) :
    Waits.criterion (Powers.power δ σ) (iteratedWeight σ β) < ⊤ ↔ 1 < β :=
  (Powers.power_finite_iff_finiteWeight (ψ := iterLogPower β) hδ hσ hlt
    ⟨(iterLogPower_weight β).2,(iterLogPower_weight β).1⟩).trans (finite_iterLogPower_iff β)

theorem critical_le_iterated (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hp : 1 < p) (β : ℝ) :
    ∀ᶠ x : ℝ in atTop, criticalWeight σ p (max 4 (2*p)) x ≤ iteratedWeight σ β x := by
  let d := 1 - 2*σ
  have hd : 0 < d := by unfold d; linarith
  have hx := tendsto_rpow_atTop hd
  have hl := Real.tendsto_log_atTop.comp hx
  have ho := (isLittleO_log_rpow_rpow_atTop β (sub_pos.mpr hp)).eventuallyLE
  filter_upwards [hx.eventually_ge_atTop (exp (exp (max 1 β))),
    hl.eventually (eventually_gt_atTop 1), hl.eventually ho,
    eventually_ge_atTop 1] with x hc hlog h hx1
  have hx0 := zero_lt_one.trans_le hx1
  have hxpow := rpow_pos_of_pos hx0 d
  have hL : 1 < log (x^d) := hlog
  have hL0 := zero_lt_one.trans hL
  have hll := Real.log_pos hL
  change ‖log (log (x^d)) ^ β‖ ≤ ‖log (x^d) ^ (p-1)‖ at h
  rw [Real.norm_of_nonneg (rpow_nonneg hll.le _),
    Real.norm_of_nonneg (rpow_nonneg hL0.le _)] at h
  have htop : log (x^d) ≤ max 4 (2*p) + log x := by
    rw [log_rpow hx0]
    have hd' : d ≤ 1 := by unfold d; linarith
    exact (mul_le_of_le_one_left (log_nonneg hx1) hd').trans
      (le_add_of_nonneg_left ((by norm_num : (0:ℝ) ≤ 4).trans (le_max_left _ _)))
  change exp (exp (max 1 β)) ≤ x^d at hc
  change x^d / (max 4 (2*p) + log x)^p ≤ iterLogPower β (x^d)
  unfold iterLogPower
  rw [max_eq_right hc]
  refine div_le_div_of_nonneg_left hxpow.le (by positivity) ?_
  calc
    _ ≤ log (x^d) * log (x^d)^(p-1) := mul_le_mul_of_nonneg_left h hL0.le
    _ = log (x^d)^p := by
      rw [mul_comm, ← Real.rpow_add_one hL0.ne', sub_add_cancel]
    _ ≤ _ := rpow_le_rpow hL0.le htop (zero_le_one.trans hp.le)

theorem all_log_corrections {a b : ℕ → ℝ} (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (h : String.AllWeights (iteratedWeight σ β) a b) (hp : 1 < p) :
    String.AllWeights (criticalWeight σ p (max 4 (2*p))) a b :=
  h.of_eventually_le (critical_le_iterated hσ hlt hp β)

theorem common_of_iterated {a b : ℕ → ℝ} (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (h : String.AllWeights (iteratedWeight σ β) a b) :
    String.AllWeights (weight σ) a b := by
  have he : criticalWeight σ 2 (max 4 (2*2)) = weight σ := by
    funext x
    rw [criticalWeight, weight, show max 4 (2*(2:ℝ)) = 4 by norm_num, Real.rpow_two]
  rw [← he]
  exact all_log_corrections hσ hlt h (by norm_num)

/-- One physical witness for every first-log power above one and
simultaneously for every supercritical Gevrey order and radius. -/
theorem all_log_orders_of_negative (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hneg : NegativeCase (Powers.power δ σ) (iteratedWeight σ 2)) :
    ∃ a b T u v, SupercriticalString δ σ a b T u v ∧
      ∀ p : ℝ, 1 < p → String.AllWeights (criticalWeight σ p (max 4 (2*p))) a b := by
  have hγ := (Powers.regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
  have hφ := iterated_weight hlt 2
  have hi := (integral_iterated_iff hδ hσ hlt 2).mpr (by norm_num)
  obtain ⟨a,b,T,u,v,hw,hs,_,hb⟩ := hneg hγ hφ
    ((Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hi)
  exact ⟨a,b,T,u,v,physical_of_solution hδ hσ hlt (common_of_iterated hσ hlt hw) hs hb,
    fun _ hp => all_log_corrections hσ hlt hw hp⟩

end Damping.LogWeights
