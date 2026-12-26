module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A comparison with the earlier phase test

We use only condition (2.9) of the realization criterion in Xu,
*Optimal blow-up rates and spectral regularity for the classical
Kirchhoff string*. Fixing the first argument at one limits the size
of every weight that can be majorized by such a profile.
-/

open Filter Real
namespace Kirchhoff.Weights.SparseJumps

/-- Condition (2.9), with the frequency quotient written out. -/
def PhaseCondition (ψ : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
    B * ψ x ≤ log y → log y * (ψ y / y) ≤ ε * (ψ x / x)

theorem PhaseCondition.bound {ψ : ℝ → ℝ} (hc : PhaseCondition ψ) (hp : 0 < ψ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in atTop, log y * (ψ y / y) ≤ ε := by
  obtain ⟨B, _, hB⟩ := hc _ (div_pos he hp)
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (B * ψ 1))] with y h1 h2
  simpa only [div_one, div_mul_cancel₀ _ hp.ne'] using hB 1 y le_rfl h1 h2

/-- A positive lower bound along one sequence precludes even an eventual
constant-factor comparison with any positive weight satisfying (2.9). -/
theorem no_comparison {φ ψ : ℝ → ℝ} {x : ℕ → ℝ} {b C : ℝ}
    (hx : Tendsto x atTop atTop) (hb : 0 < b)
    (hj : ∀ k, b ≤ log (x k) * (φ (x k) / x k))
    (hc : PhaseCondition ψ) (hp : 0 < ψ 1) (hC : 0 < C) :
    ¬ ∀ᶠ k in atTop, φ (x k) ≤ C * ψ (x k) := by
  intro h
  obtain ⟨k, hk', hk, hk''⟩ := (h.and (hx.eventually
    ((eventually_ge_atTop 1).and (hc.bound hp (div_pos (half_pos hb) hC))))).exists
  have hxk : 0 < x k := zero_lt_one.trans_le hk
  have htop : b ≤ b / 2 := calc
    b ≤ log (x k) * (φ (x k) / x k) := hj k
    _ ≤ log (x k) * ((C * ψ (x k)) / x k) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk' hxk.le) (log_nonneg hk)
    _ = C * (log (x k) * (ψ (x k) / x k)) := by rw [mul_div_assoc, mul_left_comm]
    _ ≤ C * (b / 2 / C) := mul_le_mul_of_nonneg_left hk'' hC.le
    _ = b / 2 := mul_div_cancel₀ _ hC.ne'
  exact (half_lt_self hb).not_ge htop

/-- The height lower bound at the sparse thresholds, expressed in
the normalization of the phase condition. -/
theorem normalized_height {k : ℕ} {y z : ℝ}
    (he : y = (2:ℝ)^(2^k : ℕ)) (hz : y / (2:ℝ)^k ≤ z) :
    log 2 ≤ log y * (z / y) := by
  have hy : 0 < y := by rw [he]; exact pow_pos (by norm_num) _
  have hy' : 1 ≤ y := by rw [he]; exact one_le_pow₀ (by norm_num)
  have hl : log y = (2:ℝ)^k * log 2 := by
    rw [he, Real.log_pow]
    simp
  calc
    log 2 = log y * ((y / (2:ℝ)^k) / y) := by rw [hl]; field_simp
    _ ≤ log y * (z/y) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz hy.le) (log_nonneg hy')

end Kirchhoff.Weights.SparseJumps
