module

public import Kirchhoff.Gevrey.EventDiffWindow
public import Kirchhoff.Gevrey.ArcStabilityTrial

@[expose] public section

/-!
# Mixed differences of two stopped active trajectories

All constants are independent of the cutoff. The two actual trajectories
use the same active frequencies and each has its own scalar passive sum.
The only regularity of the passive background used below is the bound on
its value and the comparison inequality for its change.
-/

noncomputable section

namespace Kirchhoff.Gevrey.EventDiff

open Set Modal Cascade.ShortArcs ArcStability

variable {ι : Type*} [Fintype ι] {β H T m D ε s t l r : ℝ}
    {ρ η : ι → ℝ} {f g : ℝ → State ι} {c d X : ℝ → ℝ}

/-- Uniform velocity bound on an active arc. -/
def velocity (H : ℝ) : ℝ := H * (1 + H) * H

theorem velocity_nonneg (hH : 0 ≤ H) : 0 ≤ velocity H := by
  unfold velocity
  positivity

theorem velocity_le (h : Arc β H T ρ f c X) (ht : t ∈ Icc 0 T) :
    ‖drift ρ (c t) (f t)‖ ≤ velocity H := by
  have hb := h.state_le _ ht
  have hH := (norm_nonneg _).trans hb
  apply state_le (velocity_nonneg hH)
  intro i
  obtain ⟨hx,hv⟩ := coords_le (f t) i
  constructor
  · change |ρ i * (f t).2 i| ≤ _
    rw [abs_mul]
    exact mul_le_mul ((h.rates _).trans (le_mul_of_one_le_right hH
      (le_add_of_nonneg_right hH))) (hv.trans hb) (abs_nonneg _) (by positivity)
  · change |-ρ i * c t * (f t).1 i| ≤ _
    rw [abs_mul, abs_mul, abs_neg]
    exact mul_le_mul (mul_le_mul (h.rates i) ((h.coeff_le t ht).trans
      (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _) hH)
      (hx.trans hb) (abs_nonneg _) (by positivity)

/-- The ideal velocity is Lipschitz in time. The actual coefficient
need not satisfy a Lipschitz estimate. -/
theorem ideal_velocity_change (h : Arc β H T η g d 0)
    (hn : Fintype.card ι ≤ 3) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖drift η (d s) (g s) - drift η (d t) (g t)‖ ≤ slope H * velocity H * |s-t| := by
  have hH := (norm_nonneg _).trans (h.state_le _ hs)
  have hd : |d s - d t| ≤ 6 * H * ‖g s - g t‖ + 0 := by
    rw [h.coefficient _ hs, h.coefficient _ ht, Pi.zero_apply, Pi.zero_apply, add_zero,
      add_zero, add_zero]
    exact card_bound hn β (h.state_le _ hs) (h.state_le _ ht)
  have hb := drift_bound (η := η) hH (show 0 ≤ 6*H by positivity) le_rfl h.rates
    (by simp) (h.coeff_le _ hs) (h.coeff_le _ ht) hd (h.state_le _ ht)
  simp only [mul_zero, zero_mul, add_zero] at hb
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (time_error h.derives (fun _ hu => velocity_le h hu) ht hs) (slope_nonneg hH))

def arcFactor (H T : ℝ) := cost H T + velocity H

def arcError (H T : ℝ) := cost H T + tangentFactor H + slope H * velocity H

theorem arcFactor_le (hH : 0 ≤ H) (T : ℝ) : cost H T ≤ arcFactor H T :=
  le_add_of_nonneg_right (velocity_nonneg hH)

theorem arcError_le (hH : 0 ≤ H) (T : ℝ) : cost H T ≤ arcError H T :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (tangentFactor_nonneg hH))
    (mul_nonneg (slope_nonneg hH) (velocity_nonneg hH))

theorem tangent_change (h : Single β H T ε ρ η f g c d X)
    (hn : Fintype.card ι ≤ 3) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : |s-t| ≤ ε) :
    ‖drift ρ (c s) (f s) - drift η (d t) (g t)‖ ≤ arcError H T * ε := by
  have hH := (norm_nonneg _).trans (h.actual.state_le _ hs)
  have hε := (abs_nonneg _).trans hst
  have hb := (ideal_velocity_change h.ideal hn hs ht).trans
    (mul_le_mul_of_nonneg_left hst (mul_nonneg (slope_nonneg hH) (velocity_nonneg hH)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (drift η (d s) (g s)) _).trans
    ((add_le_add (h.tangent hn hH hs) hb).trans ?_)
  unfold arcError
  linarith only [mul_nonneg (zero_le_one.trans (cost_one hH T)) hε]

/-- A pointwise positive normal speed suffices for a whole comparison
segment when the ideal times are close. -/
theorem normal_segment (h : Arc β H T η g d 0) (hn : Fintype.card ι ≤ 3)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) {k : ι}
    (hv : m ≤ η k * (g s).2 k) (hsmall : slope H * velocity H * |s-t| ≤ m/2)
    (u : ℝ) (hu : u ∈ uIcc s t) :
    m/2 ≤ coordinate k (drift η (d u) (g u)) := by
  have hH := (norm_nonneg _).trans (h.state_le _ hs)
  have hu' : u ∈ uIcc t s := by rwa [uIcc_comm]
  have habs : |s-u| ≤ |s-t| :=
    abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hu' right_mem_uIcc)
  have hb := (ideal_velocity_change h hn hs (uIcc_subset_Icc hs ht hu)).trans
    ((mul_le_mul_of_nonneg_left habs (mul_nonneg (slope_nonneg hH)
      (velocity_nonneg hH))).trans hsmall)
  have hdiff := (coordinate_le k _).trans hb
  rw [map_sub] at hdiff
  change m ≤ coordinate k (drift η (d s) (g s)) at hv
  linarith only [(abs_le.mp hdiff).2,hv]

theorem individual (h : Single β H T ε ρ η f g c d X)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : |s-t| ≤ ε) :
    ‖f s - g t‖ ≤ (1 + velocity H)*ε := by
  have hH := (norm_nonneg _).trans (h.actual.state_le _ hs)
  have hb := (time_error h.ideal.derives (fun _ hu => velocity_le h.ideal hu) ht hs).trans
    (mul_le_mul_of_nonneg_left hst (velocity_nonneg hH))
  rw [add_mul,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g s) _).trans (add_le_add (h.state _ hs) hb)

variable {f₁ f₂ g₁ g₂ : ℝ → State ι} {c₁ c₂ d₁ d₂ X₁ X₂ : ℝ → ℝ}
    {s₁ s₂ S₁ S₂ L δ : ℝ} {k : ι}

/-- Error coefficient controlling both mixed differences. The last term
is used only for well separated ideal stops. -/
def eventError (H T L m : ℝ) :=
  1 + max (max (timeError (arcFactor H T) (m/2) * arcError H T)
    (outputError (arcFactor H T) (m/2) * arcError H T))
    (2 * (1 + velocity H) * (slope H * velocity H * |L| / (m/2)))

theorem eventError_pos (hH : 0 ≤ H) (T L : ℝ) (hm : 0 < m) : 0 < eventError H T L m := by
  have h := velocity_nonneg hH
  have ha := slope_nonneg hH
  unfold eventError
  exact add_pos_of_pos_of_nonneg zero_lt_one (le_max_of_le_right (by positivity))

private theorem separated
    (h₁ : Single β H T ε ρ η f₁ g₁ c₁ d₁ X₁)
    (h₂ : Single β H T ε ρ η f₂ g₂ c₂ d₂ X₂)
    (hm : 0 < m) (hD : 0 ≤ D)
    (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) (hS₁ : S₁ ∈ Icc 0 T) (hS₂ : S₂ ∈ Icc 0 T)
    (he₁ : |s₁ - S₁| ≤ ε) (he₂ : |s₂ - S₂| ≤ ε)
    (hL : |S₁ - S₂| ≤ L * D) (hsep : m/2 ≤ slope H * velocity H * |S₁-S₂|) :
    |s₁ - s₂ - (S₁ - S₂)| ≤ eventError H T L m * ε * D ∧
    ‖f₁ s₁ - f₂ s₂ - (g₁ S₁ - g₂ S₂)‖ ≤ eventError H T L m * ε * D := by
  have hε := (abs_nonneg _).trans he₁
  have hH := (norm_nonneg _).trans (h₁.ideal.state_le _ hS₁)
  have hv := velocity_nonneg hH
  have hbig : 1 ≤ slope H * velocity H * |L| / (m/2) * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hm), one_mul, mul_assoc _ |L|]
    exact hsep.trans (mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) hD)) (mul_nonneg (slope_nonneg hH) hv))
  have hfactor : 2 * (1 + velocity H) * ε ≤ eventError H T L m * ε * D := by
    have he : 2 * (1 + velocity H) * (slope H * velocity H * |L| / (m/2)) ≤
        eventError H T L m :=
      (le_max_right ..).trans (le_add_of_nonneg_left zero_le_one)
    apply (le_mul_of_one_le_right (by positivity) hbig).trans
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hε) hD)
  rw [sub_sub_sub_comm, sub_sub_sub_comm (f₁ s₁)]
  exact ⟨(abs_sub ..).trans ((add_le_add he₁ he₂).trans ((show ε+ε ≤ 2*(1+velocity H)*ε by
    linarith only [mul_nonneg hv hε]).trans hfactor)), (norm_sub_le ..).trans
    ((add_le_add (individual h₁ hs₁ hS₁ he₁) (individual h₂ hs₂ hS₂ he₂)).trans
      ((le_of_eq (by ring)).trans hfactor))⟩

/-- If the ideal arc is transverse on the whole segment between the
ideal stops, no bound on the difference of the ideal times is needed. -/
theorem arc_window (hH : 1 ≤ H) (hT : 0 ≤ T) (hm : 0 < m)
    (h₁ : Single β H T ε ρ η f₁ g₁ c₁ d₁ X₁)
    (h₂ : Single β H T ε ρ η f₂ g₂ c₂ d₂ X₂)
    (hn : Fintype.card ι ≤ 3) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hsmall : 2 * gain H T * ε ≤ 1) (htiny : arcError H T * ε ≤ m/2)
    (hi : ‖f₁ 0 - f₂ 0‖ ≤ H * D)
    (hi' : ‖f₁ 0 - f₂ 0 - (g₁ 0 - g₂ 0)‖ ≤ ε * D)
    (hfb : Feedback T ε D c₁ c₂ X₁ X₂)
    (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) (hS₁ : S₁ ∈ Icc 0 T) (hS₂ : S₂ ∈ Icc 0 T)
    (hf₁ : (f₁ s₁).1 k = 0) (hf₂ : (f₂ s₂).1 k = 0)
    (hg₁ : (g₁ S₁).1 k = 0) (hg₂ : (g₂ S₂).1 k = 0)
    (he₁ : |s₁ - S₁| ≤ ε) (he₂ : |s₂ - S₂| ≤ ε)
    (hv : ∀ u ∈ uIcc S₁ S₂, m ≤ η k * (g₁ u).2 k) :
    |s₁ - s₂| ≤ timeFactor (arcFactor H T) m * D ∧
    |s₁ - s₂ - (S₁ - S₂)| ≤ timeError (arcFactor H T) m * (arcError H T * ε) * D ∧
    ‖f₁ s₁ - f₂ s₂ - (g₁ S₁ - g₂ S₂)‖ ≤
      outputError (arcFactor H T) m * (arcError H T * ε) * D := by
  have hH₀ := zero_le_one.trans hH
  have hC := cost_one hH₀ T
  have hK := arcFactor_le hH₀ T
  have hV : velocity H ≤ arcFactor H T :=
    le_add_of_nonneg_left (zero_le_one.trans hC)
  have hA := arcError_le hH₀ T
  have h (u) (hu : u ∈ Icc 0 T) :=
    h₁.comparison h₂ hn hH hT hD hε hε₁ hsmall hi hi' hfb hu
  have hdt := mul_le_mul_of_nonneg_right hK hD
  have hds := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hε) hD
  exact sync_stopped (f := f₁) (g := f₂) (F := g₁) (G := g₂)
    (s := s₁) (t := s₂) (S := S₁) (T := S₂)
    (coordinate_le k) hm ((zero_le_one.trans hC).trans hK) hD
    hs₁ hs₂ hS₁ hS₂ left_mem_uIcc right_mem_uIcc hf₁ hf₂ hg₁ hg₂
    h₁.actual.derives h₁.ideal.derives h₂.ideal.derives
    hv
    (fun _ hu => (velocity_le h₁.ideal hu).trans hV)
    (fun u hu => (h u hu).ideal_drift.trans hdt)
    ((h _ hs₂).state.trans hdt) ((h _ hs₂).double.trans hds)
    (le_mul_of_one_le_left hε (hC.trans hA)) htiny he₁ he₂
    (fun _ hx _ hy hxy => tangent_change h₁ hn hx hy hxy)

/-- Uniform two-arc estimate with an explicit error coefficient. No
division by D is used even when the two lifts coincide. -/
theorem arc_stopped (hH : 1 ≤ H) (hT : 0 ≤ T) (hm : 0 < m)
    (h₁ : Single β H T ε ρ η f₁ g₁ c₁ d₁ X₁)
    (h₂ : Single β H T ε ρ η f₂ g₂ c₂ d₂ X₂)
    (hn : Fintype.card ι ≤ 3) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hsmall : 2 * gain H T * ε ≤ 1) (htiny : arcError H T * ε ≤ m/2/2)
    (hi : ‖f₁ 0 - f₂ 0‖ ≤ H * D)
    (hi' : ‖f₁ 0 - f₂ 0 - (g₁ 0 - g₂ 0)‖ ≤ ε * D)
    (hfb : Feedback T ε D c₁ c₂ X₁ X₂)
    (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) (hS₁ : S₁ ∈ Icc 0 T) (hS₂ : S₂ ∈ Icc 0 T)
    (hf₁ : (f₁ s₁).1 k = 0) (hf₂ : (f₂ s₂).1 k = 0)
    (hg₁ : (g₁ S₁).1 k = 0) (hg₂ : (g₂ S₂).1 k = 0)
    (he₁ : |s₁ - S₁| ≤ ε) (he₂ : |s₂ - S₂| ≤ ε)
    (hL : |S₁ - S₂| ≤ L * D) (hv : m ≤ η k * (g₁ S₁).2 k) :
    |s₁ - s₂ - (S₁ - S₂)| ≤ eventError H T L m * ε * D ∧
    ‖f₁ s₁ - f₂ s₂ - (g₁ S₁ - g₂ S₂)‖ ≤ eventError H T L m * ε * D := by
  rcases le_total (m/2) (slope H * velocity H * |S₁-S₂|) with hsep | hnear
  · exact separated h₁ h₂ hm hD hs₁ hs₂ hS₁ hS₂ he₁ he₂ hL hsep
  obtain ⟨_,ht,ho⟩ := arc_window hH hT (half_pos hm) h₁ h₂ hn hD hε hε₁ hsmall htiny
    hi hi' hfb hs₁ hs₂ hS₁ hS₂ hf₁ hf₂ hg₁ hg₂ he₁ he₂ (normal_segment h₁.ideal hn hS₁ hS₂ hv hnear)
  have hmax : max (timeError (arcFactor H T) (m/2) * arcError H T)
      (outputError (arcFactor H T) (m/2) * arcError H T) ≤ eventError H T L m :=
    (le_max_left ..).trans (le_add_of_nonneg_left zero_le_one)
  rw [← mul_assoc _ (arcError H T)] at ht ho
  exact ⟨ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (max_le_iff.mp hmax).1 hε) hD),
    ho.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (max_le_iff.mp hmax).2 hε) hD)⟩

/-- Tolerance uniform over all active index sets of size at most three.
The time and state errors have the prescribed small coefficient δ. -/
theorem uniform (hH : 1 ≤ H) (hT : 0 ≤ T) (L : ℝ) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ {ι : Type*} [Fintype ι] {β ε D : ℝ} {ρ η : ι → ℝ}
      {f₁ f₂ g₁ g₂ : ℝ → State ι} {c₁ c₂ d₁ d₂ X₁ X₂ : ℝ → ℝ}
      {s₁ s₂ S₁ S₂ : ℝ} {k : ι},
    Single β H T ε ρ η f₁ g₁ c₁ d₁ X₁ → Single β H T ε ρ η f₂ g₂ c₂ d₂ X₂ →
    Fintype.card ι ≤ 3 → 0 ≤ D → 0 ≤ ε → ε ≤ ε₀ →
    ‖f₁ 0 - f₂ 0‖ ≤ H * D → ‖f₁ 0 - f₂ 0 - (g₁ 0 - g₂ 0)‖ ≤ ε * D →
    Feedback T ε D c₁ c₂ X₁ X₂ →
    s₁ ∈ Icc 0 T → s₂ ∈ Icc 0 T → S₁ ∈ Icc 0 T → S₂ ∈ Icc 0 T →
    (f₁ s₁).1 k = 0 → (f₂ s₂).1 k = 0 → (g₁ S₁).1 k = 0 → (g₂ S₂).1 k = 0 →
    |s₁ - S₁| ≤ ε → |s₂ - S₂| ≤ ε → |S₁ - S₂| ≤ L * D → m ≤ η k * (g₁ S₁).2 k →
    |s₁ - s₂ - (S₁ - S₂)| ≤ δ * D ∧
    ‖f₁ s₁ - f₂ s₂ - (g₁ S₁ - g₂ S₂)‖ ≤ δ * D := by
  have hH₀ := zero_le_one.trans hH
  have hA := zero_lt_one.trans_le ((cost_one hH₀ T).trans (arcError_le hH₀ T))
  have hE := eventError_pos hH₀ T L hm
  have hG : 0 < 2 * gain H T := mul_pos zero_lt_two (zero_lt_one.trans_le (gain_one hH₀ T))
  refine ⟨min (min 1 (1/(2 * gain H T)))
    (min ((m/2/2) / arcError H T) (δ / eventError H T L m)), by positivity, ?_⟩
  intro ι _ β ε D ρ η f₁ f₂ g₁ g₂ c₁ c₂ d₁ d₂ X₁ X₂ s₁ s₂ S₁ S₂ k h₁ h₂ hn hD hε htol
    hi hi' hfb hs₁ hs₂ hS₁ hS₂ hf₁ hf₂ hg₁ hg₂ he₁ he₂ hL hv
  simp only [le_min_iff, le_div_iff₀ hA, le_div_iff₀ hE, le_div_iff₀ hG] at htol
  obtain ⟨⟨hu,hs⟩,ha,hb⟩ := htol
  rw [mul_comm] at hs ha hb
  have h := mul_le_mul_of_nonneg_right hb hD
  obtain ⟨ht,ho⟩ := arc_stopped hH hT hm h₁ h₂ hn hD hε hu hs ha
    hi hi' hfb hs₁ hs₂ hS₁ hS₂ hf₁ hf₂ hg₁ hg₂ he₁ he₂ hL hv
  exact ⟨ht.trans h, ho.trans h⟩

#print axioms arc_window
#print axioms arc_stopped
#print axioms uniform

end Kirchhoff.Gevrey.EventDiff
