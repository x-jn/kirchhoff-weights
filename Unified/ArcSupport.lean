module

public import Unified.ArcBox
public import Unified.ArcPhysical

@[expose] public section

/-!
# Passive observations and the weights of the input

A passive label can be observed even if it is absent from the
finite support. Only its own frequency bound and damping cap are
used. The identities at the end give the physical second moment
and section distance without a dimension-dependent norm conversion.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs Damping.Waits
open Damping.Transfer.Modal (weight cost)

variable {a R β L δ ω : ℝ} {U S H : ℕ → ℝ} {γ : ℝ → ℝ} {n : ℕ}

theorem ScaleReady.column (h : ScaleReady a R β L δ U S H)
    (hβ : β ≤ 1) (hL : 0 ≤ L) (hω : 0 < ω)
    (hlo : Damping.Waits.freq R a n ≤ L * ω)
    (hγ : 0 ≤ γ ω) (hU : 1+γ ω ≤ U n) (j : ℕ) :
    let k := Real.sqrt β * γ ω / ω
    |k| ≤ 1 ∧ 2*k^2 ≤ β ∧
      (ω / Damping.Waits.freq R a j) * k = Real.sqrt β * γ ω / Damping.Waits.freq R a j := by
  have hp := h.schedule
  have he := damping_ratio_le hp.rpos hp.growth hβ hω hlo hγ hU j
  rw [damping_ratio_eq hp.rpos hp.growth hω] at he
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (hp.err_le _) hL)
  have h₀ := div_nonneg (mul_nonneg (Real.sqrt_nonneg β) hγ) hω.le
  have hk := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans h.shift
  refine ⟨?_,hk,?_⟩
  · rw [abs_of_nonneg h₀]
    nlinarith only [hk,hβ,sq_nonneg (Real.sqrt β * γ ω / ω - 1)]
  · rw [← damping_ratio_eq hp.rpos hp.growth hω j,mul_div_cancel₀]
    exact (div_pos hω (Damping.Waits.freq_pos hp.rpos hp.apos _)).ne'

variable {ι : Type*} [DecidableEq ι] {B A : Finset ι}
  {E E' M T m ν u C r σ τ κ d₀ t s s' t' : ℝ}
  {W F ρ d η : ι → ℝ} {P Q x v y w Y V X Z : ι → ℝ → ℝ}
  {i l : A} {z z₀ : Modal.Mark.Chart ↥A}

theorem Solution.column
    (p : Solution B A β E E' M T m ν u C r σ τ κ d₀ W F ρ d η P Q
      x v y w Y V X Z i l z z₀ t s s' t')
    (h : ScaleReady a R β L δ U S H) (hβ : β ≤ 1) (hL : 0 ≤ L) (hω : 0 < ω)
    (hlo : Damping.Waits.freq R a n ≤ L * ω)
    (hγ : 0 ≤ γ ω) (hU : 1+γ ω ≤ U n) (j : ℕ)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖z j - z₀ j‖ ≤ D) :
    let k := Real.sqrt β * γ ω / ω
    let ξ := ω / Damping.Waits.freq R a j
    let A₀ := Rop k (curve (B ∪ A) β T x) ξ t
    A₀.det = 1 ∧ ‖A₀‖ ≤ C ∧ ‖A₀-1‖ ≤ C * ξ ∧
      ‖A₀ - Rop 0 (curve A (entryParameter B β E' P Q).1 T X) ξ t'‖ ≤
        C * ξ * (D + r) + C * (Real.sqrt β * γ ω / Damping.Waits.freq R a j) := by
  obtain ⟨hk,hb,he⟩ := h.column hβ hL hω hlo hγ hU j
  have hf := Damping.Waits.freq_pos h.schedule.rpos h.schedule.apos j
  have ha := p.step.single.passive _ hk hb (ω / Damping.Waits.freq R a j)
  have hc := p.passive D hD hd _ hk hb (ω / Damping.Waits.freq R a j)
  rw [abs_of_pos (div_pos hω hf)] at ha
  rw [abs_of_pos (div_pos hω hf),he,
    abs_of_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ) hf.le)] at hc
  exact ⟨ha.1,ha.2.1,ha.2.2,hc⟩

theorem physical_error (hB : Disjoint B A) (gen : ι → ℕ) (a R r E E' : ℝ)
    (P Q : ι → ℝ → ℝ) :
    inputError B (weight a R gen A) P Q r E E' =
      r + |E'-E| +
      ∑ n ∈ B, Damping.Waits.freq R a (gen n)^2 * (P n 0^2 + Q n 0^2) := by
  unfold inputError quadratic
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro n hn
  have hw : weight a R gen A n = Damping.Waits.freq R a (gen n)^2 :=
    ite_eq_right (Finset.disjoint_left.mp hB hn)
  rw [hw]

theorem physical_distance (hB : Disjoint B A) (gen : ι → ℕ) (a R : ℝ)
    (x v y w : ι → ℝ → ℝ) :
    distance B (cost a R gen A) x v y w =
      ∑ n ∈ B, Damping.Waits.freq R a (gen n) *
        (‖(x n 0,v n 0)‖ + ‖(y n 0,w n 0)‖) * ‖(x n 0,v n 0) - (y n 0,w n 0)‖ := by
  unfold distance
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [Damping.Transfer.Modal.cost_inactive (Finset.disjoint_left.mp hB hn)]
  rfl

end Kirchhoff.Unified.Arc
