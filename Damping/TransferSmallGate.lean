module

public import Damping.TransferOverlap
public import Damping.ArcsActive
public import Damping.ArcsProfile

@[expose] public section

/-!
# Choosing the tame budget before choosing a large scale

Only the two fixed gate widths and the comparison constants enter.
The moving gate and the fixed gate may have different speed margins.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Set Metric Filter
open scoped Topology

variable {T τ τ₀ δ d σ m ν ρ t u C J κ : ℝ} {x v : ℝ → ℝ}

theorem same_broad (h : Hit T τ δ σ m ρ x v t) (h₀ : Hit T τ₀ d σ ν ρ x v u)
    (hu : |τ-τ₀| ≤ d/4) (ht : |t-τ| < d/4) : Hit T τ δ σ m ρ x v u := by
  have he : t ∈ Icc (τ₀-d) (τ₀+d) := by
    have hp := h₀.width
    obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    obtain ⟨h₃,h₄⟩ := abs_lt.mp ht
    exact ⟨by linarith,by linarith⟩
  rwa [← h₀.unique t he h.zero]

def Tiny (C T J m δ d κ : ℝ) : Prop :=
  ∀ x ∈ Icc 0 κ, activePair (Arcs.ceiling C) T * (J*x) < m*δ ∧
    speedError (Arcs.ceiling C) T * (J*x) ≤ m ∧
    activePair (Arcs.ceiling C) T * (J*x)/m < d/4

theorem tiny (C T J : ℝ) (hm : 0 < m) (hδ : 0 < δ) (hd : 0 < d) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, Tiny C T J m δ d κ := by
  have h : ∀ᶠ x : ℝ in 𝓝 0, activePair (Arcs.ceiling C) T * (J*x) < m*δ ∧
      speedError (Arcs.ceiling C) T * (J*x) ≤ m ∧
      activePair (Arcs.ceiling C) T * (J*x)/m < d/4 := by
    have h₁ := (continuousAt_const.mul (continuousAt_const.mul continuousAt_id) :
      ContinuousAt (fun x : ℝ => activePair (Arcs.ceiling C) T * (J*x)) 0)
    have h₂ := (continuousAt_const.mul (continuousAt_const.mul continuousAt_id) :
      ContinuousAt (fun x : ℝ => speedError (Arcs.ceiling C) T * (J*x)) 0)

    have hp := mul_pos hm hδ
    have h₃ : 0 < d/4 := by positivity
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact h₁.tendsto.eventually_lt_const (show activePair (Arcs.ceiling C) T * (J*0) < m*δ by
        simpa only [mul_zero] using hp)
    · exact h₂.tendsto.eventually_le_const (show speedError (Arcs.ceiling C) T * (J*0) < m by
        simpa only [mul_zero] using hm)
    · exact (h₁.div_const m).tendsto.eventually_lt_const
        (show activePair (Arcs.ceiling C) T * (J*0)/m < d/4 by
          simpa only [mul_zero,zero_div] using h₃)
  obtain ⟨r,hr,h₀⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with κ hk x hx
  apply h₀
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
  exact hx.2.trans_lt hk

end Damping.Transfer.Modal

