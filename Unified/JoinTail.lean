module

public import Unified.StageMoments
public import Kirchhoff.Analysis.GaussianMajorant

@[expose] public section

/-! # Polynomial tails after fixing the scale -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Cascade Stage Filter Real Damping.Waits
open Terminal.GaussianMajorant (summable_labels tsum_labels)
open scoped Topology

variable {a R α C L E : ℝ} {U S H : ℕ → ℝ}

theorem fixed_moment (h : Schedule a R U S H) (hα : 0 < α) (n : ℕ) :
    Summable (fun j => Damping.Waits.freq R a j ^ n * cutoff α S j) := by
  have hlog : Tendsto (fun j => log (Damping.Waits.freq R a j)) atTop atTop :=
    tendsto_log_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt h.growth).const_mul_atTop h.rpos)
  have hc : 0 < α / 4 := by positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    (hlog.eventually (eventually_ge_atTop ((↑(n+1 : ℕ) : ℝ) / (α/4))))
  apply (summable_nat_add_iff J).mp
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg
    (pow_nonneg (Damping.Waits.freq_pos h.rpos h.apos _).le _) (Stage.cutoff_pos _ _ _).le)
    ?_ ((summable_nat_add_iff J).mpr (inv_freq_hasSum h.growth R).summable)
  intro j
  have hx := hJ (j+J) (Nat.le_add_left _ _)
  have hp := Damping.Waits.freq_pos h.rpos h.apos (j+J)
  have he : cutoff α S (j+J) ≤ Damping.Waits.freq R a (j+J) ^ (-(↑(n+1 : ℕ) : ℝ)) := by
    have hl := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hx)
      (log_nonneg (one_le_freq h.scale h.growth.le (j+J)))
    rw [cutoff, Real.rpow_def_of_pos hp, Real.exp_le_exp]
    linarith only [hl, mul_le_mul_of_nonneg_left (h.log_sq (j+J)) hc.le]
  rw [rpow_neg hp.le, Real.rpow_natCast, pow_succ] at he
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le n)).trans_eq (by field_simp)

def envelope (C α : ℝ) (S : ℕ → ℝ) (i : Label) := C * cutoff α S i.1

theorem envelope_nn (hC : 0 ≤ C) (α : ℝ) (S : ℕ → ℝ) (i : Label) :
    0 ≤ envelope C α S i :=
  mul_nonneg hC (Stage.cutoff_pos _ _ _).le

theorem rapid_envelope (e : Label ↪ ℕ) (h : Schedule a R U S H) (hα : 0 < α)
    (hC : 0 ≤ C) (hcap : ∀ i, Kirchhoff.freq (e i) ≤ L * Damping.Waits.freq R a i.1)
    (q : ℕ) : Summable (fun i => Kirchhoff.freq (e i) ^ q * envelope C α S i) := by
  have hs := summable_labels (fixed_moment h hα q)
    (fun j => mul_nonneg (pow_nonneg (Damping.Waits.freq_pos h.rpos h.apos j).le q)
      (Stage.cutoff_pos _ _ _).le)
  have hf (i : Label) : 0 ≤ Kirchhoff.freq (e i) := by unfold Kirchhoff.freq; positivity
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (hf i) _) (envelope_nn hC _ _ _)) ?_
    (hs.mul_left (L ^ q * C))
  intro i
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf i) (hcap i) q)
    (envelope_nn hC _ _ _)).trans_eq ?_
  rw [mul_pow, envelope]
  ring

end Kirchhoff.Unified.Join
