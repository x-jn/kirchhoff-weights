module

public import Unified.StagePeriodic
public import Damping.ArcsActive

@[expose] public section

/-!
# Placing a moving periodic return in the actual gate

The nominal gate is centered at a different time. Its width controls
the speed oscillation on either side of the moving zero, and the
signed lower derivative bound determines the zero uniquely.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Arcs Cascade Cascade.ShortArcs Set

variable {ι : Type*} {A : Finset ι} {H T τ r σ ν D β : ℝ}
    {ρ : ι → ℝ} {x v : ι → ℝ → ℝ} {i : ι}

theorem periodic_gate
    (h : Bounded A β H T 0 0 ρ 0 x v)
    (ha : A.card ≤ 3) (hi : i ∈ A) (g : Gate T τ r σ ν)
    (ht : |D - τ| < r) (hz : x i D = 0) (hs : 3*ν ≤ σ * (ρ i * v i D))
    (hd : Damping.Arcs.ceiling H * activeSpeed (Damping.Arcs.ceiling H) T * r ≤ ν) :
    Hit T τ r σ ν (ρ i) (x i) (v i) D := by
  have hm : D ∈ Ioo (τ-r) (τ+r) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
    exact ⟨by linarith,by linarith⟩
  have hm' := Ioo_subset_Icc_self hm
  have hf := h.ideal_active ha
  have hv : ∀ u ∈ Icc (τ-r) (τ+r), ν ≤ σ * (ρ i * v i u) := by
    intro u hu
    have hh := hf.control.pos.le
    have hp : 0 ≤ activeSpeed (Damping.Arcs.ceiling H) T := by
      unfold activeSpeed
      have := factor_nonneg hh T
      positivity
    have hdiff := (le_amp_snd ..).trans (hf.increment hi
      (Ioo_subset_Icc_self (g.inside hu)) (Ioo_subset_Icc_self (g.inside hm')))
    have hb : |u-D| ≤ 2*r := by
      rw [abs_le]
      constructor <;> linarith only [hu.1,hu.2,hm'.1,hm'.2]
    have he : |σ*(ρ i * (v i u - v i D))| ≤ 2*ν := by
      rw [g.abs_mul,abs_mul]
      refine (mul_le_mul (hf.freq i hi)
        (hdiff.trans (mul_le_mul_of_nonneg_left hb hp)) (abs_nonneg _) hh).trans ?_
      linarith only [hd]
    rw [mul_sub,mul_sub] at he
    linarith only [(abs_le.mp he).1,hs]
  refine ⟨g,hm,hz,hv,?_⟩
  intro u hu hu'
  have he := g.signed (hf.solves i hi)
  rcases le_total u D with hl|hl
  · have hh := slope_lower (x' := fun t => σ * (ρ i * v i t))
      hl hu.1 hm'.2 he hv
    rw [hz,hu'] at hh
    refine le_antisymm hl (le_of_not_gt ?_)
    intro hlt
    linarith only [hh,mul_pos g.margin (sub_pos.mpr hlt)]
  · have hh := slope_lower (x' := fun t => σ * (ρ i * v i t))
      hl hm'.1 hu.2 he hv
    rw [hz,hu'] at hh
    refine le_antisymm (le_of_not_gt ?_) hl
    intro hlt
    linarith only [hh,mul_pos g.margin (sub_pos.mpr hlt)]

end Kirchhoff.Unified.Stage.Loss
