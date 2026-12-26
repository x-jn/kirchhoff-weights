module

public import Damping.ArcsStability
public import Damping.ArcsDrift
public import Damping.ArcsLoss

@[expose] public section

/-!
# Two actual solutions with arbitrary finite support

The weight L can be one for active labels and the generation scale
for passive labels. The weighted input distance controls the stiffness,
every active coordinate, and the loss at a variable stopping time.
The loss comparison retains the small factor r.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*}

structure Scale (I : Finset ι) (H r : ℝ) (W ρ d L : ι → ℝ) : Prop where
  one : ∀ i ∈ I, 1 ≤ L i
  square : ∀ i ∈ I, L i ^ 2 ≤ H + W i
  freq : ∀ i ∈ I, |ρ i| ≤ H * L i
  damp : ∀ i ∈ I, d i ≤ r * L i

def distance (I : Finset ι) (L : ι → ℝ) (x v y w : ι → ℝ → ℝ) :=
  ∑ i ∈ I, L i * envelope x v y w i * deviation x v y w i

def gain (H T : ℝ) := factor (ceiling H) T

def coeffLip (H T : ℝ) :=
  feedback (ceiling H) T (H * (4 * ceiling H)) * gain H T ^ 2

def pairLip (H T : ℝ) :=
  gain H T * (1 + H * gain H T * coeffLip H T * T)

def rateLip (H T : ℝ) :=
  4 * pairLip H T ^ 2 * (1 + 4 * ceiling H)

variable {I B : Finset ι} {β H T r t s : ℝ} {W ρ d L : ι → ℝ}
  {x v y w : ι → ℝ → ℝ}

theorem Scale.nonneg (h : Scale I H r W ρ d L) (i : ι) (hi : i ∈ I) :
    0 ≤ L i := zero_le_one.trans (h.one i hi)

theorem distance_nonneg (hL : ∀ i ∈ I, 0 ≤ L i) (x v y w : ι → ℝ → ℝ) :
    0 ≤ distance I L x v y w :=
  Finset.sum_nonneg fun i hi => mul_nonneg
    (mul_nonneg (hL i hi) (envelope_nonneg _ _ _ _ _)) (deviation_nonneg _ _ _ _ _)

theorem distance_dominates (hL : ∀ i ∈ I, 1 ≤ L i) (x v y w : ι → ℝ → ℝ) :
    (∑ i ∈ I, envelope x v y w i * deviation x v y w i) ≤ distance I L x v y w :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (envelope_nonneg _ _ _ _ _) (hL i hi))
    (deviation_nonneg _ _ _ _ _)

theorem Bounded.signals (h : Bounded I β H T r W ρ d x v) :
    Signals I (ceiling H) T ρ d (stiffness I β x) x v :=
  h.sol.signals (Finset.Subset.refl I) h.damp h.control

theorem Bounded.envelope_budget (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hL : Scale I H r W ρ d L) :
    (∑ i ∈ I, L i ^ 2 * envelope x v y w i ^ 2) ≤ 4 * ceiling H := by
  have h₀ := left_mem_Icc.mpr h.time
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (h.total_mass h₀) (h'.total_mass h₀)) (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans ?_ (hsum.trans_eq (by ring))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hsq : envelope x v y w i ^ 2 ≤
      2 * ((x i 0 ^ 2 + v i 0 ^ 2) + (y i 0 ^ 2 + w i 0 ^ 2)) := by
    unfold envelope
    linarith only [amp_sq_le (x i 0) (v i 0), amp_sq_le (y i 0) (w i 0),
      sq_nonneg (amp (x i 0) (v i 0) - amp (y i 0) (w i 0))]
  exact (mul_le_mul (hL.square i hi) hsq (sq_nonneg _)
    (add_nonneg h.toWindow.pos.le (h.weight i hi))).trans_eq (by ring)

theorem Bounded.envelope_freq (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hL : Scale I H r W ρ d L) :
    (∑ i ∈ I, |ρ i| * envelope x v y w i ^ 2) ≤ H * (4 * ceiling H) := by
  have hH := h.toWindow.pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.envelope_budget h' hL) hH)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hL.freq i hi).trans
    (mul_le_mul_of_nonneg_left (show L i ≤ L i ^ 2 by
      rw [sq]; exact le_mul_of_one_le_right (hL.nonneg i hi) (hL.one i hi)) hH))
    (sq_nonneg _)

theorem gain_nonneg (hH : 0 ≤ H) (T : ℝ) : 0 ≤ gain H T :=
  factor_nonneg (hH.trans (ceiling_ge hH)) T

theorem coeffLip_nonneg (hH : 0 ≤ H) (T : ℝ) : 0 ≤ coeffLip H T := by
  have hc := hH.trans (ceiling_ge hH)
  exact mul_nonneg (zero_le_one.trans (feedback_ge_one hc (by positivity) T)) (sq_nonneg _)

theorem gain_le_pairLip (hH : 0 ≤ H) (hT : 0 ≤ T) : gain H T ≤ pairLip H T := by
  have hg := gain_nonneg hH T
  have hC := coeffLip_nonneg hH T
  exact le_mul_of_one_le_right hg (le_add_of_nonneg_right (by positivity))

theorem Bounded.coeff_delta (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hL : Scale I H r W ρ d L)
    (ht : t ∈ Icc 0 T) :
    |stiffness I β x t - stiffness I β y t| ≤ coeffLip H T * distance I L x v y w := by
  have hH := h.toWindow.pos
  have hC := h.control.pos
  have hb := h.signals.stable h'.signals (P := envelope x v y w) (U := deviation x v y w)
    (fun _ _ => le_rfl) (by simp [residual_zero])
    (distance_nonneg hL.nonneg x v y w) (by positivity : 0 ≤ H * (4 * ceiling H))
    (le_refl 0) (distance_dominates hL.one x v y w) (h.envelope_freq h' hL)
    (by simp [stiffness]) ht
  exact hb.trans_eq (by unfold coeffLip gain; ring)

/-- The forcing in a single oscillator is scaled by its frequency and
initial amplitude. Zero initial data in both solutions stay zero. -/
theorem Bounded.pair_delta (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hL : Scale I H r W ρ d L)
    {i : ι} (hi : i ∈ I) (ht : t ∈ Icc 0 T) :
    amp (x i t - y i t) (v i t - w i t) ≤ pairLip H T *
      (deviation x v y w i + L i * envelope x v y w i * distance I L x v y w) := by
  have hH := h.toWindow.pos.le
  have hT := h.time
  have hC := coeffLip_nonneg hH T
  have hA := gain_nonneg hH T
  have hD := distance_nonneg hL.nonneg x v y w
  have hB := envelope_nonneg x v y w i
  have hL₀ := hL.nonneg i hi
  have hV := deviation_nonneg x v y w i
  have hcomp := h.control.compare h'.control (h.damp i hi) (h.damp i hi)
    (h.signals.solves i hi) (h'.signals.solves i hi) (mul_nonneg hC hD)
    (fun _ hu => h.coeff_delta h' hL hu) ht
  simp only [sub_self, abs_zero, zero_mul, mul_zero, add_zero] at hcomp
  have hy : amp (y i 0) (w i 0) ≤ envelope x v y w i :=
    le_add_of_nonneg_left (amp_nonneg _ _)
  have hf := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (hL.freq i hi) (mul_nonneg hC hD))
      (mul_le_mul_of_nonneg_left hy hA) (mul_nonneg hA (amp_nonneg _ _))
      (mul_nonneg (mul_nonneg hH hL₀) (mul_nonneg hC hD))) hT) hA
  have h₁ : 0 ≤ gain H T * (H * gain H T * coeffLip H T * T) * deviation x v y w i :=
    by positivity
  have h₂ : 0 ≤ gain H T * (L i * envelope x v y w i * distance I L x v y w) :=
    by positivity
  refine hcomp.trans ?_
  unfold pairLip
  change gain H T * (deviation x v y w i +
    |ρ i| * (coeffLip H T * distance I L x v y w) * (gain H T * amp (y i 0) (w i 0)) *
      T) ≤ _
  linarith only [hf, h₁, h₂]


theorem Bounded.rate_delta (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hL : Scale I H r W ρ d L)
    (ht : t ∈ Icc 0 T) :
    |rate I d v t - rate I d w t| ≤ rateLip H T * distance I L x v y w * r := by
  have hH := h.toWindow.pos.le
  have hr := h.scale
  have hD := distance_nonneg hL.nonneg x v y w
  have hv (i) (hi : i ∈ I) :
      |v i t| + |w i t| ≤ pairLip H T * envelope x v y w i :=
    (add_le_add (le_amp_snd _ _) (le_amp_snd _ _)).trans
      ((h.signals.envelope_le h'.signals hi ht).trans
        (mul_le_mul_of_nonneg_right (gain_le_pairLip hH h.time)
          (envelope_nonneg _ _ _ _ _)))
  have hh := rate_sub_le_of_variation (U := deviation x v y w)
    (Δ := distance I L x v y w) hr hL.nonneg (fun i hi => ⟨h.damp i hi, hL.damp i hi⟩)
    hv (fun i hi => (le_amp_snd _ _).trans (h.pair_delta h' hL hi ht))
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (distance I L x v y w))
      (mul_le_mul_of_nonneg_right (h.envelope_budget h' hL) hD))
    (by positivity : 0 ≤ 4 * r * pairLip H T ^ 2)).trans_eq (by unfold rateLip; ring))

theorem Bounded.loss_delta (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hL : Scale I H r W ρ d L)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |loss I d v 0 t - loss I d w 0 s| ≤
      r * (rateLip H T * distance I L x v y w * t + 4 * ceiling H * |t - s|) := by
  refine h.sol.loss_sub_le h'.sol ht hs (fun _ hu => h.rate_delta h' hL hu) ?_
  intro u hu
  rw [abs_of_nonneg (rate_nonneg h.damp _ _)]
  exact h'.rate_le hu

theorem Bounded.loss_lipschitz (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d y w) (hL : Scale I H r W ρ d L)
    {C D : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (hD : distance I L x v y w ≤ D) (hstop : |t - s| ≤ C * D) :
    |loss I d v 0 t - loss I d w 0 s| ≤
      (rateLip H T * T + 4 * ceiling H * C) * r * D := by
  have hC := h.control.pos
  have hp : 0 ≤ rateLip H T := by unfold rateLip; positivity
  have hD₀ := (distance_nonneg hL.nonneg x v y w).trans hD
  refine (h.loss_delta h' hL ht hs).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hD hp) ht.2 ht.1
      (mul_nonneg hp hD₀))
      (mul_le_mul_of_nonneg_left hstop (by positivity : 0 ≤ 4 * ceiling H))) h.scale).trans_eq
      (by ring)

end Damping.Arcs
