module

public import Weights.OldWindow
public import Weights.OldControl

@[expose] public section

/-!
# Old modes in all subsequent generations

For the actual integer clock, arbitrary subintervals and arbitrary positive
passive frequency, the exponent is a constant times the short tail. The
same proof gives the Euclidean and product norms in both directions.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.Products Gevrey.Averaging
open Finset Real Period
open StageWeight (Waits Clock steps mark gen frequency short eps)

variable {M r a R α U ω : ℝ} {H : ℕ → ℝ} {extra : ℕ → ℕ}
variable {j k s t n l W K : ℕ} {D : Data}

theorem short_tail (hw : Waits a R H) (l K : ℕ) :
    HasSum (fun i : ℕ => short a R (l+K+1+i) / frequency a R (l+K+1+i))
      (short a R l * tailRatio a K / frequency a R l) := by
  have h := (short_profile_sum hw l K).mul_left (frequency a R l)⁻¹
  rw [div_eq_inv_mul (short a R l * _)]
  convert h using 1
  funext i
  rw [inv_mul_cancel_left₀ (hw.frequency_pos l).ne']

/-- The weighted sum in Lemma 5.2. Its summability is proved in short_tail. -/
def charge (a R : ℝ) (l j : ℕ) :=
  frequency a R l * ∑' i : ℕ, short a R (j+i) / frequency a R (j+i)

theorem charge_eq (hw : Waits a R H) (l K : ℕ) :
    charge a R l (l+K+1) = short a R l * tailRatio a K := by
  rw [charge, (short_tail hw l K).tsum_eq, mul_div_cancel₀ _ (hw.frequency_pos l).ne']

theorem slow_tail (hw : Waits a R H) (hM : 0 ≤ M) (hω : 0 < ω)
    (hs : Slow M (ω / frequency a R (l+K+1))) (hj : l+K+1 ≤ j) (i : ℕ) :
    Slow M (relative a R ω j i) := by
  refine ⟨div_pos hω (hw.frequency_pos _), ?_⟩
  have hle : relative a R ω j i ≤ ω / frequency a R (l+K+1) :=
    div_le_div_of_nonneg_left hω.le (hw.frequency_pos _) (hw.frequency_mono (by omega))
  exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4*M^5)).trans hs.2

theorem gen_lower {N : ℕ → ℕ} (hc : Clock a R H N)
    (hmark : mark N (4*j) ≤ s) : j ≤ gen N s := by
  have h := hc.le_edge hmark
  unfold gen
  omega

/-- Lemma 5.2(ii), starting with the generation l+K+1, for K arbitrary.
Only the slowness at this first generation is assumed. -/
theorem Data.Fits.old (h : D.Fits (clockLayout a R H extra) M r s t)
    (hw : Waits a R H) (hW : (W:ℝ)+1 ≤ √R) (hx : ∀ m, extra m ≤ W)
    (hM : Real.exp 1 ≤ M) (hr : 0 ≤ r) (hr' : r < 1)
    (hU : 0 ≤ U) (hω₀ : 0 < ω) (hω : ω ≤ U * frequency a R l)
    (hs : Slow M (ω / frequency a R (l+K+1)))
    (hmark : mark (steps a R H extra) (4*(l+K+1)) ≤ s) (hst : s ≤ t)
    (he : ∑ k ∈ range (t-s), D.e (s+k) ≤ 1) :
    Controlled (prefactor M * Real.exp (Generation.rate M r * U / 2 * charge a R l (l+K+1)))
      (segment (D.transfer a R ω (steps a R H extra)) s (t-s)) := by
  let N := steps a R H extra
  let L := clockLayout a R H extra
  let i := gen N s
  let m := gen N t - i
  let g := D.parts L s t i
  have hc : Clock a R H N := hw.clock (show (W:ℝ) ≤ √R by linarith) hx
  have hm := (Real.exp_pos _).le.trans hM
  have hi : l+K+1 ≤ i := gen_lower hc hmark
  have ho : L.Ordered := clock_ordered a R H extra
  have h₀ : first L s t i 0 = s := first_start hc hst (fun _ => rfl)
  have h₁ : first L s t i (m+1) = t := first_end hc hst (fun _ => rfl)
  have hg : ∀ u ≤ m, (g u).Valid M r (short a R (i+u)) :=
    fun u _ => h.slice_valid hst ho hm hr hr'.le (middle_count hw hW hx (i+u))
  have hd : totalError g m ≤ 1 := (D.parts_error ho h₀ h₁).trans_le he
  have ht := controlled_generations hM hr hr' hg (fun u _ => slow_tail hw hm hω₀ hs hi u)
    (fun u _ => hw.one_le_short (i+u)) hd
  rw [← D.parts_transfer a R ω hc h₀ h₁, charge_eq hw]
  refine ht.mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by unfold prefactor; positivity))
  have hu := mul_le_mul_of_nonneg_left (short_sum_bound hw hω hU hi (m+1))
    (Generation.rate_nonneg hm hr')
  linarith only [hu]

/-- Corollary 5.3 on the actual transfer segment, including its inverse
on every pair. The constants in Wide are independent of R. -/
theorem Data.Fits.far (h : D.Fits (clockLayout a R H extra) M r s t)
    (hw : Waits a R H) (hW : (W:ℝ)+1 ≤ √R) (hx : ∀ m, extra m ≤ W)
    (hM : Real.exp 1 ≤ M) (hr : 0 ≤ r) (hr' : r < 1) (hα : 0 < α)
    (hU : 0 ≤ U) (hω₀ : 0 < ω) (hω : ω ≤ U * frequency a R l)
    (hK : Wide M a U α r K) (hR : prefactor M ≤ Real.exp (α/32 * √R))
    (hmark : mark (steps a R H extra) (4*(l+K+1)) ≤ s) (hst : s ≤ t)
    (he : ∑ k ∈ range (t-s), D.e (s+k) ≤ 1) :
    Controlled (eps a R α l ^ (-(1/4) : ℝ))
      (segment (D.transfer a R ω (steps a R H extra)) s (t-s)) := by
  have hm := (Real.exp_pos _).le.trans hM
  have hs := hK.slow hw hm hω₀ hω le_rfl 0
  have ho := h.old hw hW hx hM hr hr' hU hω₀ hω hs hmark hst he
  refine ho.mono ((mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le).trans ?_)
  rw [eps, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add,
    Real.exp_le_exp, charge_eq hw]
  have hl := mul_le_mul_of_nonneg_right hK.2 (short_positive hw l).le
  have hp := mul_le_mul_of_nonneg_left (hw.short_ge l) (show 0 ≤ α/32 by positivity)
  linarith only [hl,hp]

end Kirchhoff.Weights.Old
