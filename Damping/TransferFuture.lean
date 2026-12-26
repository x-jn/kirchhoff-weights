module

public import Damping.TransferOld
public import Damping.TransferEdge

@[expose] public section

/-!
# The far-future corollary

The numerical cutoff is chosen before R. Its constants do not depend on
the cap on the additional outgoing periods. The same bounds apply at
each frequency in the allowed window.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits
open Kirchhoff Kirchhoff.Cascade.Products Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Old Kirchhoff.Weights.Old.Period
open Finset Real Filter

variable {a R θ M r ω k C α β : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {γ : ℝ → ℝ}
variable {W j s t l K : ℕ} {D : Data}

def slowThreshold (M : ℝ) := (4*(2*M)^5)⁻¹

def oldConst (M r C : ℝ) :=
  max (4 * edgeConst (2*M) r)
    (max (4 * prefactor (2*M)) (Generation.rate (2*M) r / 2 * C))

theorem slowThreshold_pos (hM : 0 < M) : 0 < slowThreshold M := by
  unfold slowThreshold
  positivity

theorem oldConst_edge (M r C : ℝ) : 4 * edgeConst (2*M) r ≤ oldConst M r C :=
  le_max_left _ _

theorem oldConst_prefactor (M r C : ℝ) : 4 * prefactor (2*M) ≤ oldConst M r C :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem oldConst_rate (M r C : ℝ) :
    Generation.rate (2*M) r / 2 * C ≤ oldConst M r C :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem oldConst_pos (hM : 0 < M) (r C : ℝ) : 0 < oldConst M r C :=
  lt_of_lt_of_le (by unfold prefactor; positivity) (oldConst_prefactor _ _ _)

theorem slow_of_threshold (hM : 0 < M) (hω : 0 < ω) (hs : ω ≤ slowThreshold M) :
    Slow (2*M) ω := by
  refine ⟨hω, ?_⟩
  have hp : 0 < 4*(2*M)^5 := by positivity
  exact (mul_le_mul_of_nonneg_left hs hp.le).trans_eq (mul_inv_cancel₀ hp.ne')

/-- The physical coefficient controls the *same* shear on the entire
interval, irrespective of how the active sets change. -/
theorem shear_ratio_small (hw : Schedule a R U S H) (hβ : β ≤ 1)
    (hc : 0 ≤ C) (hω : 0 < ω) (hωl : freq R a l ≤ C*ω)
    (hγ₀ : 0 ≤ γ ω) (hγ : 1 + γ ω ≤ U l)
    (hD : (C * total a R U H)^2 ≤ (2*M)⁻¹) :
    (Real.sqrt β * γ ω / ω)^2 ≤ (2*M)⁻¹ := by
  have hb := damping_ratio_le hw.rpos hw.growth hβ hω hωl hγ₀ hγ 0
  rw [damping_ratio_eq hw.rpos hw.growth hω] at hb
  have he := hb.trans (mul_le_mul_of_nonneg_left (hw.err_le _) hc)
  exact (pow_le_pow_left₀ (by positivity) he 2).trans hD

theorem old_bound (h : D.Fits (layout S H p) M r s t)
    (hw : Schedule a R U S H) (hθ : θ < 1) (hS : ∀ j, S (j+1) ≤ a^θ * S j)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (hM : Real.exp 1 ≤ M) (hr : 0 ≤ r) (hr' : r < 1)
    (hω : 0 < ω) (hωl : ω ≤ C*freq R a l) (hρ : ω/freq R a j ≤ slowThreshold M)
    (hk : k^2 ≤ (2*M)⁻¹) (hmark : middle S H p (4*j) ≤ s) (hst : s ≤ t)
    (he : ∑ u ∈ range (t-s), D.e (s+u) ≤ 1) :
    Controlled (oldConst M r C *
      Real.exp (oldConst M r C * freq R a l * shortTail a R S j))
      (segment (reducedStep D.arc a R ω k S H p) s (t-s)) := by
  have hm := (Real.exp_pos _).trans_le hM
  have hs := slow_of_threshold hm (div_pos hω (freq_pos hw.rpos hw.apos _)) hρ
  have ho := old_reduced h hw hθ hS hp hW hM hr hr' hω hs hk hmark hst he
  refine ho.mono (mul_le_mul (oldConst_prefactor _ _ _) ?_ (Real.exp_pos _).le
    (oldConst_pos hm _ _).le)
  rw [Real.exp_le_exp]
  have ht : 0 ≤ shortTail a R S j :=
    tsum_nonneg fun _ => div_nonneg (zero_le_one.trans (hw.Sle _)) (freq_pos hw.rpos hw.apos _).le
  apply mul_le_mul_of_nonneg_right _ ht
  have hrate := Generation.rate_nonneg (by positivity : 0 ≤ 2*M) hr'
  refine (mul_le_mul_of_nonneg_left hωl (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (oldConst_rate _ _ _) (freq_pos hw.rpos hw.apos l).le

/-- Equal reserve for the uniform prefactor and the short tail.
Old-mode damping contributes no further exponent. -/
theorem future_bound (h : D.Fits (layout S H p) M r s t)
    (hw : Schedule a R U S H) (hθ : θ < 1) (hS : ∀ j, S (j+1) ≤ a^θ * S j)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (hM : Real.exp 1 ≤ M) (hr : 0 ≤ r) (hr' : r < 1)
    (hω : 0 < ω) (hωl : ω ≤ C*freq R a l) (hk : k^2 ≤ (2*M)⁻¹)
    (hα : 0 < α) (hwide : C*a⁻¹^K ≤ slowThreshold M)
    (hcost : oldConst M r C * slowRatio a θ ^ (K+1) / (1-slowRatio a θ) ≤ α/32)
    (hR : Real.log (oldConst M r C) ≤ α/32 * S 0)
    (hmark : middle S H p (4*(l+K+1)) ≤ s) (hst : s ≤ t)
    (he : ∑ u ∈ range (t-s), D.e (s+u) ≤ 1) :
    Controlled (cutoff α S l ^ (-(1/4) : ℝ))
      (segment (reducedStep D.arc a R ω k S H p) s (t-s)) := by
  have hm := (Real.exp_pos _).trans_le hM
  have hc := oldConst_pos hm r C
  have hρ := old_ratio_small hw.rpos hw.growth (slowThreshold_pos hm)
    hwide (Nat.lt_succ_self (l+K)) hωl
  have ho := old_bound h hw hθ hS hp hW hM hr hr' hω hωl hρ hk hmark hst he
  have ht := (old_short_cost hw.rpos hw.growth hθ hc hcost
    (fun i => zero_le_one.trans (hw.Sle i)) hS l).2
  have hpref := hR.trans (mul_le_mul_of_nonneg_left
    (hw.Smono (Nat.zero_le l)) (by positivity))
  refine ho.mono ?_
  conv_lhs => lhs; rw [← Real.exp_log hc]
  rw [cutoff, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    ← Real.exp_add, Real.exp_le_exp, shortTail]
  linarith only [ht, hpref]

theorem large_scale {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hM : 0 < M) (r C : ℝ) (W : ℕ) :
    ∀ᶠ R : ℝ in atTop, (W:ℝ)+1 ≤ 𝒮 R 0 ∧
      Real.log (oldConst M r C) ≤ α/32 * 𝒮 R 0 ∧
      (C * total a R (𝒰 R) (ℋ R))^2 ≤ (2*M)⁻¹ := by
  have hs := h.lower_zero
  have hδ : 0 < α/32 := by positivity
  have hd : Tendsto (fun R => (C * total a R (𝒰 R) (ℋ R))^2) atTop (nhds 0) := by
    simpa using (h.total_tendsto.const_mul C).pow 2
  filter_upwards [hs.eventually (eventually_ge_atTop ((W:ℝ)+1)),
    hs.eventually (eventually_ge_atTop (Real.log (oldConst M r C)/(α/32))),
    hd.eventually (ge_mem_nhds (by positivity : 0 < (2*M)⁻¹))] with R hw hr hk
  exact ⟨hw, (div_le_iff₀' hδ).mp hr, hk⟩

end Damping.Transfer
