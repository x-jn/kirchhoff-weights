module

public import Damping.ArcsForcing
public import Damping.TransferBasic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# A frequency-independent estimate with integrable forcing

The maximum phase norm on a truncated window majorizes the work of
both forcing components. This gives a linear estimate in the integral
of the forcing even at a simultaneous zero. The constants do not involve
the frequency, damping, or dimension of the ambient arc.
-/

noncomputable section

namespace Damping.Arcs

open Set Transfer

/-- Uniform bounds with derivatives relative to the closed window. -/
structure Control (H T : ℝ) (c : ℝ → ℝ) : Prop where
  one : 1 ≤ H
  time : 0 ≤ T
  upper : ∀ t ∈ Icc 0 T, c t ≤ H
  lower : ∀ t ∈ Icc 0 T, 1 ≤ H * c t
  slopes : ∀ t ∈ Icc 0 T, ∃ p, HasDerivWithinAt c p (Icc 0 T) t ∧ |p| ≤ H

/-- An oscillator with residuals in both equations. -/
def Driven (T ρ d : ℝ) (c x v f g : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T,
    HasDerivWithinAt x (ρ * v t + f t) (Icc 0 T) t ∧
    HasDerivWithinAt v (-ρ * c t * x t - 2 * d * v t + g t) (Icc 0 T) t

def amp (x v : ℝ) : ℝ := ‖(x, v)‖

theorem amp_eq (x v : ℝ) : amp x v = max |x| |v| := by
  rw [amp, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

theorem amp_nonneg (x v : ℝ) : 0 ≤ amp x v := norm_nonneg _
theorem le_amp_fst (x v : ℝ) : |x| ≤ amp x v := by rw [amp_eq]; exact le_max_left _ _
theorem le_amp_snd (x v : ℝ) : |v| ≤ amp x v := by rw [amp_eq]; exact le_max_right _ _

theorem amp_le {x v a : ℝ} (hx : |x| ≤ a) (hv : |v| ≤ a) : amp x v ≤ a := by
  rw [amp_eq]
  exact max_le hx hv

theorem amp_sq_le (x v : ℝ) : amp x v ^ 2 ≤ x ^ 2 + v ^ 2 := by
  rw [amp_eq]
  rcases le_total |x| |v| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem amp_triangle (x v y w : ℝ) : amp (x + y) (v + w) ≤ amp x v + amp y w :=
  norm_add_le (x, v) (y, w)

theorem amp_dist (x v y w z u : ℝ) :
    amp (x-z) (v-u) ≤ amp (x-y) (v-w) + amp (y-z) (w-u) :=
  norm_sub_le_norm_sub_add_norm_sub (x,v) (y,w) (z,u)

variable {H T ρ d t s B : ℝ} {c x v f g r G : ℝ → ℝ}

theorem Control.pos (hc : Control H T c) : 0 < H := zero_lt_one.trans_le hc.one

theorem Control.coeff_pos (hc : Control H T c) (ht : t ∈ Icc 0 T) : 0 < c t := by
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos hc.pos.le h
  linarith [hc.lower t ht]

theorem Control.abs (hc : Control H T c) (ht : t ∈ Icc 0 T) : |c t| ≤ H := by
  rw [abs_of_pos (hc.coeff_pos ht)]
  exact hc.upper t ht

theorem Control.continuousOn (hc : Control H T c) : ContinuousOn c (Icc 0 T) := by
  intro t ht
  obtain ⟨_, h, _⟩ := hc.slopes t ht
  exact h.continuousWithinAt

theorem increment {J : Set ℝ} {a b L : ℝ} (hJ : Convex ℝ J)
    (hf : ∀ u ∈ J, ∃ p, HasDerivWithinAt f p J u ∧ |p| ≤ L)
    (ha : a ∈ J) (hb : b ∈ J) : |f a - f b| ≤ L * |a - b| := by
  choose! p hp hL using hf
  simpa only [Real.norm_eq_abs] using hJ.norm_image_sub_le_of_norm_hasDerivWithin_le
    hp (fun t ht => (Real.norm_eq_abs _).trans_le (hL t ht)) hb ha

theorem Control.increment (hc : Control H T c) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |c t - c s| ≤ H * |t - s| :=
  Arcs.increment (convex_Icc _ _) hc.slopes ht hs

theorem Control.enlarge {K : ℝ} (hc : Control H T c) (h : H ≤ K) : Control K T c := by
  refine ⟨hc.one.trans h, hc.time, fun t ht => (hc.upper t ht).trans h, ?_, ?_⟩
  · intro t ht
    exact (hc.lower t ht).trans (mul_le_mul_of_nonneg_right h (hc.coeff_pos ht).le)
  · intro t ht
    obtain ⟨p, hp, h'⟩ := hc.slopes t ht
    exact ⟨p, hp, h'.trans h⟩

theorem Driven.continuousOn (h : Driven T ρ d c x v f g) :
    ContinuousOn (fun u => amp (x u) (v u)) (Icc 0 T) := by
  intro u hu
  obtain ⟨hx, hv⟩ := h u hu
  exact (hx.prodMk hv).continuousWithinAt.norm

private theorem source_rate {C X V F U R S p : ℝ}
    (hH : 1 ≤ H) (hc : 1 ≤ H * C) (hu : |C| ≤ H) (hp : |p| ≤ H)
    (hd : 0 ≤ d) (hR : amp X V ≤ R) (hF : |F| ≤ S) (hU : |U| ≤ S) :
    p * X ^ 2 - 4 * d * V ^ 2 + 2 * (C * X * F + V * U) ≤
      H ^ 2 * (C * X ^ 2 + V ^ 2) + 2 * (H+1) * R * S := by
  have hH₀ : 0 ≤ H := by linarith
  have hR₀ := (amp_nonneg X V).trans hR
  have h₁ : p * X ^ 2 ≤ H ^ 2 * (C * X ^ 2 + V ^ 2) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hH₀) (sq_nonneg X)
    linarith [mul_le_mul_of_nonneg_right ((le_abs_self _).trans hp) (sq_nonneg X),
      mul_nonneg (sq_nonneg H) (sq_nonneg V)]
  have h₂ : C * X * F ≤ H * R * S := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hu ((le_amp_fst X V).trans hR) (abs_nonneg _) hH₀) hF
      (abs_nonneg _) (mul_nonneg hH₀ hR₀)
  have h₃ : V * U ≤ R * S := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul ((le_amp_snd X V).trans hR) hU (abs_nonneg _) hR₀
  linarith [mul_nonneg hd (sq_nonneg V)]

private theorem source_start {C X V R : ℝ} (hH : 0 ≤ H) (hc : C ≤ H)
    (hR : amp X V ≤ R) : C * X ^ 2 + V ^ 2 ≤ (H + 1) * R * amp X V := by
  have h₁ : X ^ 2 ≤ R * amp X V := by
    rw [← sq_abs, sq]
    exact mul_le_mul ((le_amp_fst X V).trans hR) (le_amp_fst X V) (abs_nonneg _)
      ((amp_nonneg X V).trans hR)
  have h₂ : V ^ 2 ≤ R * amp X V := by
    rw [← sq_abs, sq]
    exact mul_le_mul ((le_amp_snd X V).trans hR) (le_amp_snd X V) (abs_nonneg _)
      ((amp_nonneg X V).trans hR)
  exact (add_le_add (mul_le_mul hc h₁ (sq_nonneg _) hH) h₂).trans_eq (by ring)

private theorem source_end {C X V : ℝ} (hH : 1 ≤ H) (hc : 1 ≤ H * C) :
    amp X V ^ 2 ≤ H * (C * X ^ 2 + V ^ 2) := by
  refine (amp_sq_le X V).trans ?_
  linarith [mul_le_mul_of_nonneg_right hH (sq_nonneg V),
    mul_le_mul_of_nonneg_right hc (sq_nonneg X)]

def factor (H T : ℝ) : ℝ := 2 * H * (H + 1) * Real.exp (H ^ 2 * T)

theorem factor_nonneg (h : 0 ≤ H) (T : ℝ) : 0 ≤ factor H T := by
  unfold factor
  positivity

/-- Control with arbitrary residuals bounded by the derivative of a
monotone primitive. -/
theorem Control.forced (hc : Control H T c) (hd : 0 ≤ d)
    (h : Driven T ρ d c x v f g)
    (hB : 0 ≤ B) (hG₀ : G 0 = 0) (hG : MonotoneOn G (Icc 0 T))
    (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt G (r u) (Icc 0 T) u)
    (hF : ∀ u ∈ Icc 0 T, |f u| ≤ B * r u ∧ |g u| ≤ B * r u)
    (ht : t ∈ Icc 0 T) :
    amp (x t) (v t) ≤ factor H T * (amp (x 0) (v 0) + B * G t) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) t := left_mem_Icc.mpr ht.1
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, h₀⟩
    (h.continuousOn.mono hsub)
  let R := amp (x s) (v s)
  have hR : 0 ≤ R := amp_nonneg _ _
  have hH := hc.pos.le
  have hm : amp (x t) (v t) ≤ R := hmax (right_mem_Icc.mpr ht.1)
  have hG₁ : 0 ≤ G s := hG₀.symm.trans_le (hG (hsub h₀) (hsub hs) hs.1)
  refine hm.trans ?_
  rcases hR.eq_or_lt with hzero | hpos
  · rw [← hzero]
    have hGt : 0 ≤ G t := hG₁.trans (hG (hsub hs) ht hs.2)
    exact mul_nonneg (factor_nonneg hH T)
      (add_nonneg (amp_nonneg _ _) (mul_nonneg hB hGt))
  let E := fun u => c u * x u ^ 2 + v u ^ 2
  choose! p hp hple using hc.slopes
  let Q := fun u => p u * x u ^ 2 - 4 * d * v u ^ 2 + 2 * (c u * x u * f u + v u * g u)
  have hE (u) (hu : u ∈ Icc 0 t) : HasDerivWithinAt E (Q u) (Icc 0 t) u := by
    obtain ⟨hx, hv⟩ := h u (hsub hu)
    unfold E Q
    convert (((hp u (hsub hu)).mul (hx.fun_pow 2)).add (hv.fun_pow 2)).mono hsub using 1
    norm_num
    ring
  let A := 2 * (H + 1) * R * B
  have hA : 0 ≤ A := by unfold A; positivity
  have hQ (u) (hu : u ∈ Icc 0 t) : Q u ≤ H^2 * E u + A * r u := by
    obtain ⟨h₁, h₂⟩ := hF u (hsub hu)
    exact (source_rate hc.one (hc.lower u (hsub hu)) (hc.abs (hsub hu))
      (hple u (hsub hu)) hd (hmax hu) h₁ h₂).trans_eq (by unfold E A; ring)
  have hg := forced_growth_bound hE (fun u hu => (hr u (hsub hu)).mono hsub)
    hG₀ (hG.mono hsub) (sq_nonneg H) hA hQ hs
  have hstart : E 0 ≤ (H+1)*R*amp (x 0) (v 0) :=
    source_start hH (hc.upper 0 (hsub h₀)) (hmax h₀)
  have he : Real.exp (H^2*s) ≤ Real.exp (H^2*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsub hs).2 (sq_nonneg _))
  have hE₀ : 0 ≤ E 0 := add_nonneg
    (mul_nonneg (hc.coeff_pos (hsub h₀)).le (sq_nonneg _)) (sq_nonneg _)
  have hs' : E s ≤ Real.exp (H^2*T) *
      ((H+1)*R*amp (x 0) (v 0) + A * G s) :=
    hg.trans (mul_le_mul he (add_le_add hstart le_rfl) (add_nonneg hE₀
      (mul_nonneg hA hG₁)) (Real.exp_pos _).le)
  have hlast : R ^ 2 ≤ factor H T * (amp (x 0) (v 0) + B * G s) * R := by
    refine (source_end (X := x s) (V := v s) hc.one (hc.lower s (hsub hs))).trans
      ((mul_le_mul_of_nonneg_left hs' hH).trans ?_)
    exact (le_add_of_nonneg_right
      (show 0 ≤ H * Real.exp (H^2*T) * (H+1) * R * amp (x 0) (v 0)
        from mul_nonneg (by positivity) (amp_nonneg _ _))).trans_eq
      (by unfold factor A; ring)
  rw [sq] at hlast
  exact (le_of_mul_le_mul_right hlast hpos).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hG (hsub hs) ht hs.2) hB)) (factor_nonneg hH T))

/-- Canonical extension for the use of transfer operators on real time. -/
def extend (T : ℝ) (c : ℝ → ℝ) (u : ℝ) := c (max 0 (min u T))

theorem extend_eq (c : ℝ → ℝ) (ht : t ∈ Icc 0 T) : extend T c t = c t := by
  simp [extend, min_eq_left ht.2, max_eq_right ht.1]

theorem Control.continuous_extend (hc : Control H T c) : Continuous (extend T c) := by
  refine hc.continuousOn.comp_continuous (f := fun u => max 0 (min u T)) (by fun_prop) ?_
  exact fun u => ⟨le_max_left _ _, max_le hc.time (min_le_right _ _)⟩

theorem Control.congr {b : ℝ → ℝ} (hc : Control H T c) (he : EqOn b c (Icc 0 T)) :
    Control H T b := by
  refine ⟨hc.one, hc.time, ?_, ?_, ?_⟩
  · intro u hu
    rw [he hu]
    exact hc.upper u hu
  · intro u hu
    rw [he hu]
    exact hc.lower u hu
  · intro u hu
    obtain ⟨p, hp, hp'⟩ := hc.slopes u hu
    exact ⟨_, hp.congr_of_mem (fun _ h => he h) hu, hp'⟩

end Damping.Arcs
