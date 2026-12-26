module

public import Kirchhoff.Gevrey.ScaleTime
public import Kirchhoff.Gevrey.ShiftTailLog

@[expose] public section

/-!
# Inverting the clock for spectral growth

The constants account for the change of time unit by the square root of
the baseline stiffness. Both bounds hold along the full left filter.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Duration (generation)
open Cascade.Trial.ArcTable (fixedLower fixedUpper)
open scoped Topology

variable {L : Shift} {a R l u T b p m M : ℝ} {J W : ℕ} {d : ℕ → ℝ}

theorem rescaled_time (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hl : 0 < l) (hu : 0 < u) (hb : 0 < b)
    (hd : ∀ j : ℕ, d j ∈ Icc (fixedLower (H a L J) a R l j)
      (fixedUpper (H a L J) W a R u j)) (hT : T = ∑' k, d k) :
    0 < T ∧ Tendsto (fun t => generation d (t / √b)) (𝓝[<] (√b*T)) atTop ∧
      ∃ A > 0, ∃ B > 0, ∀ᶠ t in 𝓝[<] (√b*T),
        A * (L.x + generation d (t / √b)) ≤ logClock L.p (√b*T) t ∧
        logClock L.p (√b*T) t ≤ B * (L.x + generation d (t / √b)) := by
  subst T
  have ha' := zero_lt_one.trans ha
  have hJ' : 0 < J := hJ
  have hq := sub_pos.mpr L.hp
  have hc : 0 < timeLo J L R l / ((L.p-1) * (1+1/L.x)^(L.p-1)) := by unfold timeLo; positivity
  have hC : 0 < timeHi J W a L R u * ((1+1/L.x)^L.p/(L.p-1)) := by unfold timeHi; positivity
  obtain ⟨hs, he⟩ := remaining_fixed ha hL hg hJ hR hl hu hd
  have hp (j : ℕ) : 0 < d j :=
    (Cascade.Trial.ArcTable.fixedLower_pos
      (fun j => zero_lt_one.trans_le (H_one_le ha hL hg hJ j)) ha hR hl j).trans_le (hd j).1
  have h₀ := Duration.tsum_pos hp hs
  refine ⟨h₀, (Duration.tendsto_generation hp hs).comp (Rescale.time_tendsto hb _),
    (1/(√b*(timeHi J W a L R u * ((1+1/L.x)^L.p/(L.p-1))))) ^ (1/(L.p-1) : ℝ), by positivity,
    (1/(√b*(timeLo J L R l / ((L.p-1) * (1+1/L.x)^(L.p-1))))) ^ (1/(L.p-1) : ℝ), by positivity, ?_⟩
  filter_upwards [(Rescale.time_tendsto hb _).eventually (Ico_mem_nhdsLT h₀)] with t ht
  obtain ⟨h₁, h₂⟩ := he _ _ (Ico_subset_Icc_self (Duration.generation_mem hs ht))
  exact logClock_bounds hL hb hc hC h₁ h₂

theorem log_bounds {z : ℝ → ℝ}
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hl : 0 < l) (hu : 0 < u) (hb : 0 < b)
    (hd : ∀ j : ℕ, d j ∈ Icc (fixedLower (H a L J) a R l j)
      (fixedUpper (H a L J) W a R u j)) (hT : T = ∑' k, d k)
    (hm : 0 < m) (hM : 0 < M) (hp : 0 < p)
    (hz : ∀ᶠ t in 𝓝[<] (√b*T), m * (R * a ^ generation d (t / √b)) ^ p ≤ z t ∧
      z t ≤ M * (R * a ^ generation d (t / √b)) ^ p) : LogBounds L.p (√b*T) z := by
  obtain ⟨_, ht, A, hA, B, hB, hc⟩ := rescaled_time ha hL hg hJ hR hl hu hb hd hT
  have hx := mul_pos hp (Real.log_pos ha)
  refine ⟨p * log a / 2 / B, by positivity, 2 * (p * log a) / A, by positivity, ?_⟩
  filter_upwards [hz, hc, ht.eventually (eventually_log_linear ha hR hm hM hp L.x)]
    with t h₁ h₂ h₃
  obtain ⟨hpos, hlow, hhigh⟩ := h₃ (z t) h₁.1 h₁.2
  refine ⟨hpos, le_trans ?_ hlow, hhigh.trans ?_⟩
  · apply (mul_le_mul_of_nonneg_left h₂.2
      (by positivity : 0 ≤ p * log a / 2 / B)).trans_eq
    rw [← mul_assoc, div_mul_cancel₀ _ hB.ne']
  · apply le_trans _ (mul_le_mul_of_nonneg_left h₂.1
      (by positivity : 0 ≤ 2 * (p * log a) / A))
    rw [← mul_assoc _ A _, div_mul_cancel₀ _ hA.ne']

#print axioms rescaled_time
#print axioms log_bounds

end Kirchhoff.Gevrey.Scale
