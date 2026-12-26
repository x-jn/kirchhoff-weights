module

public import Damping.ArcsDamped

@[expose] public section

/-!
# Single-arc bounds in the reduced variables

Subtract in the original reduced coordinates before shearing the
difference. Thus a change of damping costs |d-e|, even at small
frequency. Separate endpoint shears would give only |d/ρ-e/η|.
-/

noncomputable section

namespace Damping.Arcs

open Set Transfer

def Reduced (T ρ d : ℝ) (c x v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ReducedAt (Icc 0 T) ρ d c x v t

/-- The common lower bound may be halved by the shear. -/
structure Tilt (H T k : ℝ) (c : ℝ → ℝ) : Prop where
  base : Control H T c
  shift : Control H T (fun u => c u - k ^ 2)
  tilt : |k| ≤ 1

variable {H T k l ρ η d e t s P ε : ℝ} {c b x v y w : ℝ → ℝ}

theorem Control.tilt (hc : Control H T c) (hk : |k| ≤ 1)
    (hκ : ∀ u ∈ Icc 0 T, 2 * k ^ 2 ≤ c u) : Tilt (2 * H) T k c := by
  have hH := hc.pos
  have h : H ≤ 2 * H := by linarith
  refine ⟨hc.enlarge h, ⟨hc.one.trans h, hc.time, ?_, ?_, ?_⟩, hk⟩
  · intro u hu
    exact (sub_le_self _ (sq_nonneg k)).trans ((hc.upper u hu).trans h)
  · intro u hu
    linarith only [hc.lower u hu, mul_le_mul_of_nonneg_left (hκ u hu) hH.le]
  · intro u hu
    obtain ⟨p, hp, h'⟩ := hc.slopes u hu
    exact ⟨p, hp.sub_const _, h'.trans h⟩

theorem amp_shear {X V : ℝ} (hk : |k| ≤ 1) :
    amp X (V + k * X) ≤ 2 * amp X V := by
  rw [two_mul]
  refine amp_le ((le_amp_fst _ _).trans (le_add_of_nonneg_right (amp_nonneg _ _)))
    ((abs_add_le _ _).trans (add_le_add (le_amp_snd _ _) ?_))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg X) hk).trans (le_amp_fst _ _)

theorem amp_unshear {X V : ℝ} (hk : |k| ≤ 1) :
    amp X V ≤ 2 * amp X (V + k * X) := by
  have h : |-k| ≤ 1 := by rwa [abs_neg]
  simpa using amp_shear (X := X) (V := V + k * X) h

theorem Reduced.sheared (h : Reduced T ρ d c x v) (hd : d = ρ * k) :
    Damped T ρ 0 (fun u => c u - k^2) x (fun u => v u + k * x u) := by
  intro u hu
  simpa only [DampedAt, mul_zero, zero_mul, sub_zero] using (h u hu).shear hd

theorem Tilt.norm (hc : Tilt H T k c) (hd : d = ρ * k)
    (h : Reduced T ρ d c x v) (ht : t ∈ Icc 0 T) :
    amp (x t) (v t) ≤ 4 * factor H T * amp (x 0) (v 0) := by
  have hh := hc.shift.damped (le_refl 0) (h.sheared hd) ht
  refine (amp_unshear hc.tilt).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left (amp_shear hc.tilt)
      (factor_nonneg hc.base.pos.le T))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem Reduced.sub (h : Reduced T ρ d c x v) (h' : Reduced T η e b y w)
    (hd : d = ρ * k) :
    Driven T ρ 0 (fun u => c u - k^2)
      (fun u => x u - y u) (fun u => v u - w u + k * (x u - y u))
      (fun u => (ρ - η) * w u + (d - e) * y u)
      (fun u => -ρ * (c u - b u) * y u - (ρ - η) * b u * y u - (d - e) * w u +
        k * ((ρ - η) * w u + (d - e) * y u)) := by
  subst d
  intro u hu
  obtain ⟨hx, hv⟩ := h u hu
  obtain ⟨hy, hw⟩ := h' u hu
  constructor
  · exact (hx.sub hy).congr_deriv (by ring)
  · exact ((hv.sub hw).add ((hx.sub hy).const_mul k)).congr_deriv (by ring)

def discrepancy (H ρ η d e ε : ℝ) :=
  |ρ| * ε + |ρ - η| * (H+1) + 2 * |d - e|

theorem discrepancy_nonneg (hH : 0 ≤ H) (hε : 0 ≤ ε) (ρ η d e : ℝ) :
    0 ≤ discrepancy H ρ η d e ε := by unfold discrepancy; positivity

private theorem reduced_source {C D Y V : ℝ} (hk : |k| ≤ 1) (hD : |D| ≤ H)
    (hcd : |C - D| ≤ ε) (hy : amp Y V ≤ P) (ρ η d e : ℝ) :
    |(ρ - η) * V + (d - e) * Y| ≤ discrepancy H ρ η d e ε * P ∧
    |-ρ * (C - D) * Y - (ρ - η) * D * Y - (d - e) * V +
      k * ((ρ - η) * V + (d - e) * Y)| ≤ discrepancy H ρ η d e ε * P := by
  have hP := (amp_nonneg Y V).trans hy
  have hY := (le_amp_fst _ _).trans hy
  have hV := (le_amp_snd _ _).trans hy
  have hε := (abs_nonneg _).trans hcd
  have hH := (abs_nonneg _).trans hD
  have h₁ : |(ρ - η) * V + (d - e) * Y| ≤ (|ρ - η| + |d - e|) * P := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hV (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
  have h₂ : |-ρ * (C - D) * Y - (ρ - η) * D * Y - (d - e) * V| ≤
      (|ρ| * ε + |ρ - η| * H + |d - e|) * P := by
    refine (abs_sub _ _).trans ?_
    rw [add_mul, add_mul]
    refine add_le_add ((abs_sub _ _).trans ?_) ?_
    · simp only [abs_mul, abs_neg]
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hcd (abs_nonneg _)) hY
          (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hD (abs_nonneg _)) hY
          (abs_nonneg _) (by positivity))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  unfold discrepancy
  constructor
  · refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hP)
    linarith only [mul_nonneg (abs_nonneg ρ) hε, mul_nonneg (abs_nonneg (ρ-η)) hH,
      abs_nonneg (d-e)]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul k]
    exact (add_le_add h₂ ((mul_le_of_le_one_left (abs_nonneg _) hk).trans h₁)).trans_eq
      (by ring)

theorem Tilt.compare (hc : Tilt H T k c) (hb : Tilt H T l b)
    (hd : d = ρ * k) (he : e = η * l)
    (h : Reduced T ρ d c x v) (h' : Reduced T η e b y w)
    (hε : 0 ≤ ε) (hcb : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) :
    amp (x t - y t) (v t - w t) ≤ 2 * factor H T * (2 * amp (x 0 - y 0) (v 0 - w 0) +
      discrepancy H ρ η d e ε * (4 * factor H T * amp (y 0) (w 0)) * T) := by
  have hA := factor_nonneg hc.base.pos.le T
  have hP := amp_nonneg (y 0) (w 0)
  have hδ := discrepancy_nonneg hc.base.pos.le hε ρ η d e
  have hh := hc.shift.forced_const (le_refl 0) (h.sub h' hd)
    (B := discrepancy H ρ η d e ε * (4 * factor H T * amp (y 0) (w 0)))
    (by positivity)
    (fun u hu => reduced_source hc.tilt (hb.base.abs hu) (hcb u hu) (hb.norm he h' hu) _ _ _ _)
    ht
  rw [mul_assoc 2]
  exact (amp_unshear hc.tilt).trans (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left (add_le_add (amp_shear hc.tilt) le_rfl) hA))
    (by norm_num))

private theorem reduced_velocity {C X V : ℝ} (hH : 1 ≤ H) (hC : |C| ≤ H)
    (hP : amp X V ≤ P) (hd : |d| ≤ |ρ|) :
    amp (ρ * V + d * X) (-ρ * C * X - d * V) ≤ |ρ| * (1 + H) * P := by
  have hX := (le_amp_fst _ _).trans hP
  have hV := (le_amp_snd _ _).trans hP
  have hp := (amp_nonneg _ _).trans hP
  have hH₀ := zero_le_one.trans hH
  apply amp_le
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (abs_nonneg ρ)) hp
    exact (add_le_add (mul_le_mul_of_nonneg_left hV (abs_nonneg _))
      (mul_le_mul hd hX (abs_nonneg _) (abs_nonneg _))).trans (by linarith only [hu])
  · refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_neg]
    exact (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hC (abs_nonneg _)) hX (abs_nonneg _)
        (by positivity))
      (mul_le_mul hd hV (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

theorem Tilt.increment (hc : Tilt H T k c) (hd : d = ρ * k)
    (h : Reduced T ρ d c x v) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    amp (x t - x s) (v t - v s) ≤
      |ρ| * (1+H) * (4 * factor H T * amp (x 0) (v 0)) * |t - s| := by
  have hd' : |d| ≤ |ρ| := by
    rw [hd, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hc.tilt
  have hvel (u) (hu : u ∈ Icc 0 T) :=
    reduced_velocity hc.base.one (hc.base.abs hu) (hc.norm hd h hu) hd'
  apply amp_le
  · refine Arcs.increment (convex_Icc _ _) ?_ ht hs
    intro u hu
    exact ⟨_, (h u hu).1, (le_amp_fst _ _).trans (hvel u hu)⟩
  · refine Arcs.increment (convex_Icc _ _) ?_ ht hs
    intro u hu
    exact ⟨_, (h u hu).2, (le_amp_snd _ _).trans (hvel u hu)⟩

theorem Tilt.stop (hc : Tilt H T k c) (hb : Tilt H T l b)
    (hd : d = ρ * k) (he : e = η * l)
    (h : Reduced T ρ d c x v) (h' : Reduced T η e b y w)
    (hε : 0 ≤ ε) (hcb : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    amp (x t - y s) (v t - w s) ≤ 2 * factor H T * (2 * amp (x 0 - y 0) (v 0 - w 0) +
      discrepancy H ρ η d e ε * (4 * factor H T * amp (y 0) (w 0)) * T) +
      |η| * (1+H) * (4 * factor H T * amp (y 0) (w 0)) * |t - s| :=
  (amp_dist _ _ (y t) (w t) _ _).trans (add_le_add
    (hc.compare hb hd he h h' hε hcb ht) (hb.increment he h' ht hs))

end Damping.Arcs
