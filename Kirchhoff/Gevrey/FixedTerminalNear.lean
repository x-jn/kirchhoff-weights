module

public import Kirchhoff.Gevrey.FixedTerminal
public import Kirchhoff.Gevrey.NearWeights

@[expose] public section

/-!
# The logarithmic waits and fixed-energy compactness

The threshold for the smallness of the envelope is independent of the
integer embedding and of every choice of waits above the prescribed lower
bound. Polynomial estimates and exponential moments use only the upper
frequency estimate, whose constant may depend on the embedding.
-/

noncomputable section

namespace Kirchhoff.FixedTerminal

open Cascade (Label)
open Cascade.Frequencies Gevrey.NearWeights Real Filter
open Gevrey.FarSum (profile profileFactor profile_weight)
open scoped Topology

variable {a : ℝ} {L : Gevrey.Shift} {J U C r β E : ℝ} {H : ℕ → ℝ} {e : Label ↪ ℕ}

theorem nonneg_envelope (hC : 0 ≤ C) (n : ℕ) : 0 ≤ envelope e H C r n := by
  by_cases hn : n ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hn
    rw [Gevrey.NearWeights.on_label]
    positivity
  · exact (Gevrey.NearWeights.off_label e H C r hn).ge

/-- A weighted square estimate with the decay rate halved also controls all
linear polynomial moments of the passive envelope. -/
theorem rapid_envelope (h : Lower a L J H) (hr : 0 < r) (hU : 0 < U)
    (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1) (hC : 0 ≤ C) (k : ℕ) :
    Summable (fun n => freq n ^ k * envelope e H C r n) := by
  unfold envelope
  rw [fill_map e _ (fun n y => freq n ^ k * y) (by simp), summable_fill_iff]
  have hs := (h.weighted_labels (half_pos hr) (by norm_num : (1 : ℝ) < 2) hU hf 1 k).mul_left C
  apply Summable.of_nonneg_of_le _ _ hs
  · intro i
    unfold freq
    positivity
  intro i
  have hi := (freq_pos (e i)).le
  have hb : freq (e i) ≤ exp (2 * √(freq (e i))) := by
    have h₀ : √(freq (e i)) ≤ exp (√(freq (e i))) :=
      by linarith [Real.add_one_le_exp (√(freq (e i)))]
    have h₁ := pow_le_pow_left₀ (sqrt_nonneg _) h₀ 2
    rw [Real.sq_sqrt hi] at h₁
    rwa [two_mul, Real.exp_add, ← sq]
  have hw := pow_le_pow_left₀ hi hb k
  rw [← Real.exp_natCast_mul] at hw
  rw [one_mul, ← Real.exp_natCast_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (-(r / 2) * H i.1) = -r * H i.1 by ring, ← Real.sqrt_eq_rpow,
    show (2 : ℝ) * k * √(freq (e i)) = (k : ℝ) * (2 * √(freq (e i))) by ring,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_right hw (by positivity)

/-- Uniformly over embeddings and waits, a single large J makes the
terminal square sum small compared with the conserved energy. -/
theorem small_envelope (ha : 1 < a) (hL : 0 < L.x) (hr : 0 < r)
    (hE : 0 < E) (C : ℝ) :
    ∀ᶠ J : ℝ in atTop, ∀ H : ℕ → ℝ, Lower a L J H → ∀ e : Label ↪ ℕ,
      2 * (∑' n, envelope e H C r n ^ 2) ≤ E / 2 := by
  let f (j : ℕ) := a^j * profile L j
  let B := profileFactor a L
  have hw := profile_weight ha hL
  have hB : 0 < B := zero_lt_one.trans_le hw.factor
  have h₁ : Lower a L 1 f := ⟨ha, hL, le_rfl, by intro j; simp [f]⟩
  have hs := Terminal.GaussianMajorant.summable_labels (h₁.summable_decay hr)
    (fun _ => (Real.exp_pos _).le)
  let K := ∑' i : Label, exp (-r * f i.1)
  have hlim : Tendsto (fun J : ℝ => exp (-(r/B) * J^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg
      (neg_neg_of_pos (div_pos hr hB)))
  have hlim' : Tendsto (fun J : ℝ => 2 * (C^2 * exp (-(r/B) * J^2) * K)) atTop (𝓝 0) :=
    by simpa using ((hlim.const_mul (C^2)).mul_const K).const_mul 2
  filter_upwards [hlim'.eventually_le_const (half_pos hE)] with J hJ H h e
  apply le_trans _ hJ
  unfold envelope K
  rw [tsum_fill_sq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← tsum_mul_left]
  have hmaj := hs.mul_left (C^2 * exp (-(r/B) * J^2))
  have hle (i : Label) : (C * exp (-r * H i.1)) ^ 2 ≤
      C^2 * exp (-(r/B) * J^2) * exp (-r * f i.1) := by
    have hlow : J^2 / B ≤ H i.1 := by
      apply le_trans _ (h.waits i.1)
      rw [mul_assoc, div_le_iff₀ hB]
      exact (show J ^ 2 ≤ J ^ 2 * (B * (a ^ i.1 * profile L i.1)) from
        le_mul_of_one_le_right (sq_nonneg _) (hw.ge_one i.1)).trans_eq (by ring)
    have hlow' := mul_le_mul_of_nonneg_left hlow hr.le
    rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [show -(r/B) * J^2 = -(r * (J^2 / B)) by ring]
    linarith only [hlow', mul_le_mul_of_nonneg_left (show f i.1 ≤ H i.1 from h.base i.1) hr.le]
  exact (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hmaj).tsum_le_tsum hle hmaj

namespace Approximation

/-- It suffices that the passive majorant agree with the logarithmic
construction up to domination away from finitely many frequencies. -/
theorem strengthened_of_lower (P : Approximation β E) (h : Lower a L J H)
    (hr : 0 < r) (hU : 0 < U) (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1)
    (hA : ∀ᶠ n in cofinite, P.A n ≤ envelope e H C r n) : Strengthened β E := by
  apply P.strengthened
  intro s hs t _
  apply Summable.of_norm_bounded_eventually (h.weighted_envelope hr hs hU hf C t)
  filter_upwards [hA] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.nonneg n) hn 2) (Real.exp_pos _).le

theorem g2_of_lower (P : Approximation β E) (h : Lower a L J H)
    (hr : 0 < r) (hU : 0 < U) (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1)
    (hA : ∀ᶠ n in cofinite, P.A n ≤ envelope e H C r n) : G2 :=
  (P.strengthened_of_lower h hr hU hf hA).g2

end Approximation

#print axioms rapid_envelope
#print axioms small_envelope
#print axioms Approximation.strengthened_of_lower
#print axioms Approximation.g2_of_lower

end Kirchhoff.FixedTerminal
