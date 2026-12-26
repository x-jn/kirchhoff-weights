module

public import Damping.ArcsWindow
public import Damping.ArcsLocalMark

@[expose] public section

/-!
# The independently continued marked arc

A known family of ideal solutions and prescribed durations can
be identified using the uniform gate. It is enough to control
the drift of the durations and the transverse speed at each
individual mark. No uniform slope hypothesis on the entire
time window is needed.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Cascade.ShortArcs (slope_lower)

variable {T τ u κ ν t : ℝ}

section One

variable {η : ℝ} {c x v : ℝ → ℝ}

theorem Gate.hit (h : Gate T τ u κ ν) (p : Damped T η 0 c x v)
    (ht : |t-τ| < u) (hx : x t = 0)
    (hv : ∀ s ∈ Icc (τ-u) (τ+u), ν ≤ κ * (η * v s)) :
    Hit T τ u κ ν η x v t := by
  have ht' : t ∈ Ioo (τ-u) (τ+u) :=
    ⟨by linarith only [(abs_lt.mp ht).1], by linarith only [(abs_lt.mp ht).2]⟩
  refine ⟨h,ht',hx,hv,?_⟩
  intro z hz he
  rcases lt_trichotomy z t with h₁ | h₁ | h₁
  · have hp := slope_lower (x' := fun s => κ * (η * v s))
      h₁.le hz.1 ht'.2.le (h.signed p) hv
    rw [hx,he,mul_zero,sub_self] at hp
    exact False.elim ((mul_pos h.margin (sub_pos.mpr h₁)).not_ge hp)
  · exact h₁
  · have hp := slope_lower (x' := fun s => κ * (η * v s))
      h₁.le ht'.1.le hz.2 (h.signed p) hv
    rw [hx,he,mul_zero,sub_self] at hp
    exact False.elim ((mul_pos h.margin (sub_pos.mpr h₁)).not_ge hp)

end One

variable {ι : Type*} {A : Finset ι} {H t₀ t₁ V σ m : ℝ}
  {c : ℝ → ℝ} {η : ι → ℝ} {x v : ι → ℝ → ℝ} {j : ι}

theorem Active.moved_hit (p : Active A H T η 0 c x v) (hj : j ∈ A)
    (h : Gate T τ u κ ν)
    (ht : |t-τ| < u) (hx : x j t = 0)
    (hv : 3*ν ≤ κ * (η j * v j t)) (hs : H * activeSpeed H T * u ≤ ν) :
    Hit T τ u κ ν (η j) (x j) (v j) t := by
  have ht' : t ∈ Icc (τ-u) (τ+u) :=
    ⟨by linarith only [(abs_lt.mp ht).1], by linarith only [(abs_lt.mp ht).2]⟩
  refine h.hit (p.solves _ hj) ht hx ?_
  intro s hz
  have hd : |s-t| ≤ 2*u := abs_le.mpr
    ⟨by linarith only [hz.1,ht'.2],by linarith only [hz.2,ht'.1]⟩
  have hp := p.increment hj (Ioo_subset_Icc_self (h.inside hz))
    (Ioo_subset_Icc_self (h.inside ht'))
  have hH := p.control.pos.le
  have hh := activeSpeed_nonneg hH T
  have hm : |κ * (η j * (v j s - v j t))| ≤ 2*ν := by
    rw [h.abs_mul,abs_mul]
    refine (mul_le_mul (p.freq _ hj) ((le_amp_snd _ _).trans hp) (abs_nonneg _) hH).trans ?_
    have hδ := mul_le_mul_of_nonneg_left hd (mul_nonneg hH hh)
    linarith only [hδ,hs]
  rw [mul_sub,mul_sub] at hm
  linarith only [(abs_le.mp hm).1,hv]

variable [DecidableEq ι] {i l : A} {z : Modal.Mark.Chart ↥A} {q : ℝ × ℝ}

theorem MarkedArc.of_shift (p : Bounded A q.1 H T 0 0 η 0 x v) (hn : A.card ≤ 3)
    (hm : 0 < m) (hσ : |σ| = 1)
    (h₀ : sample A x v 0 = start i σ q.1 q.2 z) (hlo : m ≤ |v i.val 0|)
    (h : Gate T τ u κ ν)
    (ht : |t-τ| < u) (hx : x l.val t = 0)
    (hv : 3*ν ≤ κ * (η l.val * v l.val t))
    (hs : ceiling H * activeSpeed (ceiling H) T * u ≤ ν) :
    MarkedArc A H T σ m τ u κ ν q η x v i l z t := by
  refine ⟨p,h₀,?_,?_,(p.ideal_active hn).moved_hit l.property h ht hx hv hs⟩
  · rw [← sample_energy,h₀]
    exact start_energy hσ ((by positivity : 0 ≤ 2*(m/2)^2).trans
      (reference_margin hm hσ h₀ hlo))
  · have he : v i.val 0 = σ * Real.sqrt (Modal.Mark.margin q.1 q.2 0 0 i z) :=
      (congrArg (fun s : Modal.State ↥A => s.2 i) h₀).trans (start_low _ _ _ _ _).2
    have hσσ : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
    rw [he,← mul_assoc,← sq,hσσ,one_mul]
    rw [he,abs_mul,hσ,one_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hlo
    exact (half_lt_self hm).le.trans hlo

end Damping.Arcs
