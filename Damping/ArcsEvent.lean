module

public import Damping.ArcsDamped
public import Kirchhoff.Cascade.ShortArcs

@[expose] public section

/-!
# The prescribed section crossing

Only the designated window is used. Multiplying the coordinate by
the prescribed sign handles both orientations without changing any
of the comparison constants.
-/

noncomputable section

namespace Damping.Arcs

open Set
open Kirchhoff.Cascade.ShortArcs (slope_lower crossing_window)

structure Gate (T τ r σ m : ℝ) : Prop where
  sign : |σ| = 1
  margin : 0 < m
  width : 0 < r
  left : 0 < τ - r
  right : τ + r < T

/-- Data at the designated crossing, including a quantitative
orientation condition on the whole time window. -/
structure Hit (T τ r σ m ρ : ℝ) (x v : ℝ → ℝ) (D : ℝ) : Prop extends
    Gate T τ r σ m where
  arrival : D ∈ Ioo (τ-r) (τ+r)
  zero : x D = 0
  sign_speed : ∀ u ∈ Icc (τ-r) (τ+r), m ≤ σ * (ρ * v u)
  unique : ∀ u ∈ Icc (τ-r) (τ+r), x u = 0 → u = D

variable {T τ r σ m ρ η d e ε D S H : ℝ} {c b x v y w : ℝ → ℝ}

theorem Gate.center (g : Gate T τ r σ m) : τ ∈ Icc (τ-r) (τ+r) :=
  ⟨sub_le_self _ g.width.le, le_add_of_nonneg_right g.width.le⟩

theorem Gate.inside (g : Gate T τ r σ m) :
    Icc (τ-r) (τ+r) ⊆ Ioo (0:ℝ) T :=
  fun _ hu => ⟨g.left.trans_le hu.1, hu.2.trans_lt g.right⟩

theorem Gate.abs_mul (g : Gate T τ r σ m) (a : ℝ) : |σ * a| = |a| := by
  rw [_root_.abs_mul, g.sign, one_mul]

theorem Gate.signed (g : Gate T τ r σ m) (h : Damped T ρ d c x v) :
    ∀ u ∈ Icc (τ-r) (τ+r),
      HasDerivAt (fun t => σ * x t) (σ * (ρ * v u)) u := by
  intro u hu
  have hi := g.inside hu
  exact ((h u (Ioo_subset_Icc_self hi)).1.const_mul σ).hasDerivAt
    (Icc_mem_nhds hi.1 hi.2)

theorem Gate.cross (g : Gate T τ r σ m) (h : Damped T ρ d c x v)
    (hx : |x τ| ≤ ε) (hsmall : ε < m * r)
    (hv : ∀ u ∈ Icc (τ-r) (τ+r), m ≤ σ * (ρ * v u)) :
    ∃ D, Hit T τ r σ m ρ x v D ∧ |D - τ| ≤ ε / m := by
  obtain ⟨D, hD, hz, hd, hu⟩ := crossing_window (x := fun u => σ * x u)
    (τ := τ) (x' := fun u => σ * (ρ * v u))
    g.margin ((g.abs_mul _).trans_le hx) hsmall (g.signed h) hv
  have hs : σ ≠ 0 := by
    intro hzero
    have := g.sign
    simp [hzero] at this
  refine ⟨D, ⟨g, hD, (mul_eq_zero.mp hz).resolve_left hs, hv, ?_⟩, hd⟩
  intro u hu' hx'
  exact hu u hu' (by simp [hx'])

theorem Gate.perturb (g : Gate T τ r σ m) (h : Damped T ρ d c x v)
    (hy : y τ = 0) (hx : |x τ - y τ| ≤ ε) (hsmall : ε < m * r)
    (hw : ∀ u ∈ Icc (τ-r) (τ+r), 2 * m ≤ σ * (η * w u))
    (hv : ∀ u ∈ Icc (τ-r) (τ+r), |ρ * v u - η * w u| ≤ m) :
    ∃ D, Hit T τ r σ m ρ x v D ∧ |D - τ| ≤ ε / m := by
  rw [hy, sub_zero] at hx
  refine g.cross h hx hsmall ?_
  intro u hu
  have hh := (g.abs_mul _).trans_le (hv u hu)
  rw [mul_sub] at hh
  linarith only [(abs_le.mp hh).1, hw u hu]


theorem Hit.mem (h : Hit T τ r σ m ρ x v D) : D ∈ Icc 0 T :=
  Ioo_subset_Icc_self (h.toGate.inside (Ioo_subset_Icc_self h.arrival))

theorem Hit.duration (h : Hit T τ r σ m ρ x v D) : 0 < D ∧ D < T :=
  h.toGate.inside (Ioo_subset_Icc_self h.arrival)

theorem Hit.speed (h : Hit T τ r σ m ρ x v D) : m ≤ |ρ * v D| :=
  (h.sign_speed D (Ioo_subset_Icc_self h.arrival)).trans
    ((le_abs_self _).trans_eq (h.toGate.abs_mul _))

theorem Hit.difference (h : Hit T τ r σ m ρ x v D) (h' : Hit T τ r σ m η y w S)
    (hx : Damped T ρ d c x v) (hxy : |x S - y S| ≤ ε) :
    |D - S| ≤ ε / m := by
  have h₁ := Ioo_subset_Icc_self h.arrival
  have h₂ := Ioo_subset_Icc_self h'.arrival
  have h₃ := h.toGate.signed hx
  rw [h'.zero, sub_zero] at hxy
  have h₄ := (h.toGate.abs_mul _).trans_le hxy
  rw [le_div_iff₀ h.margin]
  rcases le_total D S with hDS | hSD
  · rw [abs_of_nonpos (sub_nonpos.mpr hDS)]
    have hh := slope_lower (x' := fun u => σ * (ρ * v u))
      hDS h₁.1 h₂.2 h₃ h.sign_speed
    rw [h.zero] at hh
    linarith only [hh, (abs_le.mp h₄).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr hSD)]
    have hh := slope_lower (x' := fun u => σ * (ρ * v u))
      hSD h₂.1 h₁.2 h₃ h.sign_speed
    rw [h.zero] at hh
    linarith only [hh, (abs_le.mp h₄).1]

/-- A slope margin at a single reference time, together with a
Lipschitz bound from the reference equation, gives the window. -/
theorem Gate.reference (g : Gate T τ r σ m) (hc : Control H T b)
    (h : Damped T η e b y w) (he : 0 ≤ e)
    (hv : 3 * m ≤ σ * (η * w τ))
    (hr : |η| * ((|η| * (1 + H) + 2 * |e|) * (factor H T * amp (y 0) (w 0))) * r ≤ m)
    {u : ℝ} (hu : u ∈ Icc (τ-r) (τ+r)) : 2 * m ≤ σ * (η * w u) := by
  have hH := hc.pos
  have hA := factor_nonneg hH.le T
  have hp := amp_nonneg (y 0) (w 0)
  have hτ := Ioo_subset_Icc_self (g.inside g.center)
  have ht := Ioo_subset_Icc_self (g.inside hu)
  have hd : |u - τ| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hb := hc.damped_increment he h ht hτ
  have hδ : |σ * (η * (w u - w τ))| ≤ m := by
    rw [g.abs_mul, _root_.abs_mul]
    refine le_trans ?_ hr
    rw [mul_assoc |η| _ r]
    exact mul_le_mul_of_nonneg_left (((le_amp_snd _ _).trans hb).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))) (abs_nonneg _)
  rw [mul_sub, mul_sub] at hδ
  linarith only [(abs_le.mp hδ).1, hv]

end Damping.Arcs
