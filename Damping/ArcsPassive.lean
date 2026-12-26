module

public import Damping.ArcsMotion

@[expose] public section

/-!
# Variation of the passive correction at a fixed passive input

With all passive input pairs fixed, their contribution to the mixed
difference of the stiffness gains a factor of the inverse clock.
The conclusion also holds for the passive velocity mass.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*} {I B : Finset ι} {β H T r t ε : ℝ}
  {W L ρ d : ι → ℝ} {x v y w : ι → ℝ → ℝ} {c b : ℝ → ℝ}

theorem Signals.fixed_pair (h : Signals I H T ρ d c x v)
    (h' : Signals I H T ρ d b y w) {i : ι} (hi : i ∈ I)
    (hx : x i 0 = y i 0) (hv : v i 0 = w i 0)
    (hε : 0 ≤ ε) (hc : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) :
    amp (x i t - y i t) (v i t - w i t) ≤
      factor H T ^ 2 * T * |ρ i| * amp (y i 0) (w i 0) * ε := by
  have hh := h.control.compare h'.control (h.damp i hi) (h'.damp i hi)
    (h.solves i hi) (h'.solves i hi) hε hc ht
  have hz : amp 0 0 = 0 := by simp [amp_eq]
  rw [hx,hv] at hh
  simp only [sub_self,abs_zero,hz,zero_mul,mul_zero,add_zero,zero_add] at hh
  exact hh.trans_eq (by ring)

theorem Signals.fixed_mass (h : Signals I H T ρ d c x v)
    (h' : Signals I H T ρ d b y w) (hs : ∀ i ∈ I, x i 0 = y i 0 ∧ v i 0 = w i 0)
    (hε : 0 ≤ ε) (hc : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) :
    |mass I x t - mass I y t| ≤ 2 * factor H T ^ 3 * T * ε *
      (∑ i ∈ I, |ρ i| * (y i 0 ^ 2 + w i 0 ^ 2)) ∧
    |mass I v t - mass I w t| ≤ 2 * factor H T ^ 3 * T * ε *
      (∑ i ∈ I, |ρ i| * (y i 0 ^ 2 + w i 0 ^ 2)) := by
  have hF := factor_nonneg h.control.pos.le T
  have hT := h.control.time
  have hz (i) (hi : i ∈ I) := phase_sq_sub (h.envelope_le h' hi ht)
    (h.fixed_pair h' hi (hs i hi).1 (hs i hi).2 hε hc ht)
  have hb (i) (hi : i ∈ I) :
      factor H T * envelope x v y w i *
        (factor H T ^ 2 * T * |ρ i| * amp (y i 0) (w i 0) * ε) ≤
      2 * factor H T ^ 3 * T * ε * (|ρ i| * (y i 0 ^ 2 + w i 0 ^ 2)) := by
    rw [envelope, (hs i hi).1, (hs i hi).2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (amp_sq_le (y i 0) (w i 0)) (abs_nonneg (ρ i)))
      (by positivity : 0 ≤ 2 * factor H T ^ 3 * T * ε))
    exact le_of_eq (by ring)
  unfold mass
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
    (hz i hi).1.trans (hb i hi)), (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => (hz i hi).2.trans (hb i hi))⟩


def passiveLip (H T : ℝ) := 2 * gain H T ^ 3 * T * H ^ 2

theorem passiveLip_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) : 0 ≤ passiveLip H T := by
  have := gain_nonneg hH T
  unfold passiveLip
  positivity

theorem Bounded.passive_freq (h : Bounded I β H T r W ρ d x v) (hB : B ⊆ I)
    (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i) :
    (∑ i ∈ B, |ρ i| * (x i 0 ^ 2 + v i 0 ^ 2)) ≤ H ^ 2 * r := by
  have hH := h.toWindow.pos.le
  have hr := h.scale
  have hsum := mul_le_mul_of_nonneg_left (h.weighted_mass (left_mem_Icc.mpr h.time))
    (mul_nonneg hH hr)
  rw [Finset.mul_sum] at hsum
  refine le_trans ?_ (hsum.trans_eq (by ring))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hB ?_)
  · refine Finset.sum_le_sum ?_
    intro i hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hρ i hi) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro i hi _
    exact mul_nonneg (mul_nonneg hH hr)
      (mul_nonneg (h.weight i hi) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem Bounded.fixed_passive (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hB : B ⊆ I)
    (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i)
    (hs : ∀ i ∈ B, x i 0 = y i 0 ∧ v i 0 = w i 0)
    (hε : 0 ≤ ε) (hc : ∀ u ∈ Icc 0 T, |stiffness I β x u - stiffness I β y u| ≤ ε)
    (ht : t ∈ Icc 0 T) :
    |mass B x t - mass B y t| ≤ passiveLip H T * r * ε ∧
    |mass B v t - mass B w t| ≤ passiveLip H T * r * ε := by
  obtain ⟨hx,hv⟩ := (h.signals.subset hB).fixed_mass (h'.signals.subset hB) hs hε hc ht
  have hT := h.time
  have hF := factor_nonneg h.control.pos.le T
  have hp := mul_le_mul_of_nonneg_left (h'.passive_freq hB hρ)
    (by positivity : 0 ≤ 2 * factor (ceiling H) T ^ 3 * T * ε)
  have he : 2 * factor (ceiling H) T ^ 3 * T * ε * (H ^ 2 * r) =
      passiveLip H T * r * ε := by unfold passiveLip gain; ring
  exact ⟨hx.trans (hp.trans_eq he), hv.trans (hp.trans_eq he)⟩

end Damping.Arcs
