module

public import Damping.ArcsDriven

@[expose] public section

/-!
# Original oscillator bounds on a common comparison window

The comparison keeps the forcing proportional to the second input
amplitude. This is needed when multiplying by passive amplitudes
before summation over an unbounded range of frequencies.
-/

noncomputable section

namespace Damping.Arcs

open Set Transfer

def Damped (T ρ d : ℝ) (c x v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, DampedAt (Icc 0 T) ρ d c x v t

variable {T H ρ η d e t s B P ε : ℝ} {c b x v y w f g r G : ℝ → ℝ}

theorem Control.forced_const (hc : Control H T c) (hd : 0 ≤ d)
    (h : Driven T ρ d c x v f g) (hB : 0 ≤ B)
    (hF : ∀ u ∈ Icc 0 T, |f u| ≤ B ∧ |g u| ≤ B) (ht : t ∈ Icc 0 T) :
    amp (x t) (v t) ≤ factor H T * (amp (x 0) (v 0) + B * T) := by
  have hh := hc.forced (G := id) (r := fun _ => 1) hd h hB rfl
    (fun _ _ _ _ hr => hr) (fun _ _ => hasDerivWithinAt_id _ _)
    (by simpa only [mul_one] using hF) ht
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ht.2 hB)) (factor_nonneg hc.pos.le T))

theorem Control.damped (hc : Control H T c) (hd : 0 ≤ d)
    (h : Damped T ρ d c x v) (ht : t ∈ Icc 0 T) :
    amp (x t) (v t) ≤ factor H T * amp (x 0) (v 0) := by
  have h₀ : Driven T ρ d c x v (fun _ => 0) (fun _ => 0) := by
    simpa only [Driven, add_zero, Damped, DampedAt] using h
  simpa only [zero_mul, add_zero] using hc.forced_const hd h₀ (le_refl 0)
    (fun _ _ => by simp) ht

theorem Damped.sub (h : Damped T ρ d c x v) (h' : Damped T η e b y w) :
    Driven T ρ d c (fun u => x u - y u) (fun u => v u - w u)
      (fun u => (ρ - η) * w u)
      (fun u => -ρ * (c u - b u) * y u - (ρ - η) * b u * y u - 2 * (d - e) * w u) := by
  intro u hu
  obtain ⟨hx, hv⟩ := h u hu
  obtain ⟨hy, hw⟩ := h' u hu
  exact ⟨(hx.sub hy).congr_deriv (by ring), (hv.sub hw).congr_deriv (by ring)⟩

theorem Damped.sub_fixed (h : Damped T ρ d c x v) (h' : Damped T ρ d b y w) :
    Driven T ρ d c (fun u => x u - y u) (fun u => v u - w u) (fun _ => 0)
      (fun u => -ρ * (c u - b u) * y u) := by
  simpa only [sub_self, zero_mul, mul_zero, sub_zero] using h.sub h'

/-- Equal parameters, varying coefficient, no differentiation of the
difference of the coefficients. -/
theorem Control.variation (hc : Control H T c) (hb : Control H T b) (hd : 0 ≤ d)
    (h : Damped T ρ d c x v) (h' : Damped T ρ d b y w)
    (hG₀ : G 0 = 0) (hG : MonotoneOn G (Icc 0 T))
    (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt G |c u - b u| (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) :
    amp (x t - y t) (v t - w t) ≤ factor H T *
      (amp (x 0 - y 0) (v 0 - w 0) + |ρ| * (factor H T * amp (y 0) (w 0)) * G t) := by
  have hA := factor_nonneg hc.pos.le T
  have hP := amp_nonneg (y 0) (w 0)
  have hB := mul_nonneg (abs_nonneg ρ) (mul_nonneg hA hP)
  have hest := hc.forced (t := t) (r := fun u => |c u - b u|) (ρ := ρ) (d := d)
    (x := fun u => x u - y u) (v := fun u => v u - w u)
    (f := fun _ => 0) (g := fun u => -ρ * (c u - b u) * y u)
    hd (h.sub_fixed h') hB hG₀ hG hr
  refine hest ?_ ht
  intro u hu
  constructor
  · rw [abs_zero]; exact mul_nonneg hB (abs_nonneg _)
  · rw [abs_mul, abs_mul, abs_neg, mul_right_comm |ρ| |c u - b u|]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        ((le_amp_fst _ _).trans (hb.damped hd h' hu)) (abs_nonneg _)) (abs_nonneg _)

theorem difference_source {C D Y V : ℝ} (hH : 1 ≤ H) (hD : |D| ≤ H)
    (hcd : |C - D| ≤ ε) (hy : amp Y V ≤ P) (ρ η d e : ℝ) :
    |(ρ - η) * V| ≤ (|ρ| * ε + |ρ - η| * H + 2 * |d - e|) * P ∧
    |-ρ * (C - D) * Y - (ρ - η) * D * Y - 2 * (d - e) * V| ≤
      (|ρ| * ε + |ρ - η| * H + 2 * |d - e|) * P := by
  have hP := (amp_nonneg Y V).trans hy
  have hY := (le_amp_fst _ _).trans hy
  have hV := (le_amp_snd _ _).trans hy
  have hε := (abs_nonneg _).trans hcd
  have hH₀ := zero_le_one.trans hH
  constructor
  · rw [abs_mul]
    apply mul_le_mul _ hV (abs_nonneg _) (by positivity)
    exact (le_mul_of_one_le_right (abs_nonneg _) hH).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ |ρ| * ε)).trans
        (le_add_of_nonneg_right (by positivity)))
  · refine (abs_sub _ _).trans ?_
    rw [add_mul, add_mul]
    refine add_le_add ((abs_sub _ _).trans ?_) ?_
    · simp only [abs_mul, abs_neg]
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hcd (abs_nonneg _)) hY
          (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hD (abs_nonneg _)) hY
          (abs_nonneg _) (by positivity))
    · simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hV (by positivity)

/-- A uniform bound for the original comparison when frequencies,
damping, initial point, and coefficient all vary. -/
theorem Control.compare (hc : Control H T c) (hb : Control H T b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (h : Damped T ρ d c x v) (h' : Damped T η e b y w)
    (hε : 0 ≤ ε) (hcb : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) :
    amp (x t - y t) (v t - w t) ≤ factor H T * (amp (x 0 - y 0) (v 0 - w 0) +
      (|ρ| * ε + |ρ - η| * H + 2 * |d - e|) * (factor H T * amp (y 0) (w 0)) * T) := by
  have hH := hc.pos
  have hA := factor_nonneg hH.le T
  have hP := amp_nonneg (y 0) (w 0)
  have hB := mul_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (abs_nonneg ρ) hε) (mul_nonneg (abs_nonneg (ρ-η)) hH.le))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg (d-e)))) (mul_nonneg hA hP)
  have hf (u) (hu : u ∈ Icc 0 T) :=
    difference_source hc.one (hb.abs hu) (hcb u hu) (hb.damped he h' hu) ρ η d e
  have hest := hc.forced_const (ρ := ρ) (d := d)
    (x := fun u => x u - y u) (v := fun u => v u - w u)
    (f := fun u => (ρ - η) * w u)
    (g := fun u => -ρ * (c u - b u) * y u - (ρ - η) * b u * y u - 2 * (d - e) * w u)
    hd (h.sub h') hB hf ht
  exact hest

theorem damped_velocity {C X V : ℝ} (hC : |C| ≤ H) (hP : amp X V ≤ P)
    (ρ d : ℝ) :
    amp (ρ * V) (-ρ * C * X - 2 * d * V) ≤ (|ρ| * (1+H) + 2 * |d|) * P := by
  have hX := (le_amp_fst _ _).trans hP
  have hV := (le_amp_snd _ _).trans hP
  have hH := (abs_nonneg _).trans hC
  have hp := (amp_nonneg _ _).trans hP
  apply amp_le
  · rw [abs_mul]
    refine mul_le_mul ?_ hV (abs_nonneg _) (by positivity)
    exact (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right hH)).trans
      (le_add_of_nonneg_right (by positivity))
  · refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [add_mul]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left
      (hC.trans (le_add_of_nonneg_left (by norm_num))) (abs_nonneg _)) hX
      (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hV (by positivity))

theorem Control.damped_increment (hc : Control H T c) (hd : 0 ≤ d)
    (h : Damped T ρ d c x v) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    amp (x t - x s) (v t - v s) ≤
      (|ρ| * (1+H) + 2 * |d|) * (factor H T * amp (x 0) (v 0)) * |t - s| := by
  have hvel (u) (hu : u ∈ Icc 0 T) :=
    damped_velocity (hc.abs hu) (hc.damped hd h hu) ρ d
  apply amp_le
  · refine Arcs.increment (convex_Icc _ _) ?_ ht hs
    intro u hu
    exact ⟨_, (h u hu).1, (le_amp_fst _ _).trans (hvel u hu)⟩
  · refine Arcs.increment (convex_Icc _ _) ?_ ht hs
    intro u hu
    exact ⟨_, (h u hu).2, (le_amp_snd _ _).trans (hvel u hu)⟩

/-- Moving right endpoints on a fixed comparison window. -/
theorem Control.damped_stop (hc : Control H T c) (hb : Control H T b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (h : Damped T ρ d c x v) (h' : Damped T η e b y w)
    (hε : 0 ≤ ε) (hcb : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    amp (x t - y s) (v t - w s) ≤ factor H T * (amp (x 0 - y 0) (v 0 - w 0) +
      (|ρ| * ε + |ρ - η| * H + 2 * |d - e|) * (factor H T * amp (y 0) (w 0)) * T) +
      (|η| * (1+H) + 2 * |e|) * (factor H T * amp (y 0) (w 0)) * |t - s| :=
  (amp_dist _ _ (y t) (w t) _ _).trans (add_le_add
    (hc.compare hb hd he h h' hε hcb ht) (hb.damped_increment he h' ht hs))

end Damping.Arcs
