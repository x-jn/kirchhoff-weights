module

public import Damping.SparseValid
public import Damping.TransferConstants
public import Damping.TransferSmall
public import Unified.StagePassiveReady

@[expose] public section

/-!
# A common transfer budget at a fixed tame tolerance

The tolerance is selected before the large scale. This permits the
same positive number in the comparison windows, in the trial estimate
and in the two remote product estimates.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Unified.Stage Filter Set
open scoped Topology

variable {a μ C T m J Y Z : ℝ}

theorem fixed_budgets (hc : Transfer.Constants C T m J Y Z) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧
      ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
      ∀ α : ℝ, 0 < α → ∀ B r : ℝ, ∀ W : ℕ,
      ∀ᶠ R : ℝ in atTop,
        Transfer.Budget a R α B C T m J Y Z r κ (𝒰 R) (𝒮 R) (ℋ R) W := by
  have small (b : ℝ) : ∀ᶠ x : ℝ in 𝓝[>] 0, b*x ≤ 1 := by
    have h : ContinuousAt (fun x : ℝ => b*x) 0 := continuousAt_const.mul continuousAt_id
    exact (h.tendsto.eventually_le_const (show b*0 < 1 by simp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, small (2*Y^2),
    small (Transfer.junctionPrice C (Transfer.Modal.Guide.chartPrice C J T m) Z)]
    with κ hk hd hj
  refine ⟨hk,?_⟩
  intro 𝒰 𝒮 ℋ h α hα B r W
  filter_upwards [Transfer.large_scale h hα hc.pos r B W] with R hR
  exact ⟨hR.1,hR.2.2,hR.2.1,hd,hj⟩

theorem common_budgets (hc : Transfer.Constants C T m J Y Z) (hμ : 0 < μ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ∈ Icc (0 : ℝ) 1 ∧ C*ε ≤ 1 ∧
      Arcs.boost C T * (Arcs.ceiling C * ε) ≤ 1 ∧
      ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧
        ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
        ∀ B r : ℝ, ∀ (q : Passive.Constants) (K W : ℕ), ∀ᶠ R : ℝ in atTop,
          Transfer.Budget a R (μ/4) B C T m J Y Z r κ (𝒰 R) (𝒮 R) (ℋ R) W ∧
          FourthBound a R (μ/4) ε (𝒮 R) ∧
          Passive.Uniform q a R (μ/4) μ (𝒰 R) (𝒮 R) (ℋ R) K W := by
  obtain ⟨ε,hε,h₁,h₂,h₃⟩ := Transfer.Modal.initial_size (T := T) hc.one
  refine ⟨ε,hε,⟨hε.le,h₁⟩,h₂,h₃,?_⟩
  filter_upwards [fixed_budgets (a := a) hc] with κ hk
  refine ⟨hk.1,?_⟩
  intro 𝒰 𝒮 ℋ h B r q K W
  have hα : 0 < μ/4 := by positivity
  exact (hk.2 h _ hα B r W).and
    ((eventually_fourth h hα hε).and (h.passive_ready hμ rfl q K W))

end Damping.Sparse
