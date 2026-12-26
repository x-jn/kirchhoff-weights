module

public import Weights.DomainEvaluation

/-!
# A regularization operator from compatible finite-order evaluations
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set
open scoped Topology ContDiff

variable {d : ℕ} {ν : Measure (Space d)} {U : Set (Space d)}

theorem eqOn_of_local_ae (ho : IsOpen U)
    (hpos : ∀ W, IsOpen W → W.Nonempty → W ⊆ U → 0 < ν W)
    {f g : Space d → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ᵐ x ∂ν, x ∈ U → f x = g x) : EqOn f g U := by
  let W := U ∩ {x | f x ≠ g x}
  have hw : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (ho.mem_nhds hx.1) ?_
    have hh : (f x,g x) ∈ (diagonal ℝ)ᶜ := hx.2
    exact (hf.continuousAt (ho.mem_nhds hx.1)).prodMk_nhds
      (hg.continuousAt (ho.mem_nhds hx.1)) (isClosed_diagonal.isOpen_compl.mem_nhds hh)
  have hz : ν W = 0 := by
    simp only [ae_iff, Classical.not_imp] at h
    exact h
  intro x hx
  by_contra hne
  exact (hpos W hw ⟨x,hx,hne⟩ inter_subset_left).ne' hz

/-- A single linear prescription for all orders. Its input at a fixed time
is the sequence of iterated operator values. -/
structure Regularizer (ν : Measure (Space d)) (U : Set (Space d))
    (Q : (ℕ → Lp ℝ 2 ν) → Prop) where
  value : (ℕ → Lp ℝ 2 ν) → Space d → ℝ
  ae : ∀ u, Q u → ∀ᵐ x ∂ν, x ∈ U → value u x = u 0 x
  smooth : ∀ {J : Set ℝ} (u : ℕ → ℝ → Lp ℝ 2 ν),
    (∀ t ∈ J, Q (fun j => u j t)) → (∀ j, ContDiffOn ℝ ∞ (u j) J) →
    ContDiffOn ℝ ∞ (fun p : ℝ × Space d => value (fun j => u j p.1) p.2) (J ×ˢ U)
  deriv : ∀ {J : Set ℝ} {t : ℝ} {u : ℕ → ℝ → Lp ℝ 2 ν} {v : ℕ → Lp ℝ 2 ν},
    (∀ j, HasDerivWithinAt (u j) (v j) J t) → ∀ x : Space d,
    HasDerivWithinAt (fun s => value (fun j => u j s) x) (value v x) J t

namespace Regularizer

variable {Q : (ℕ → Lp ℝ 2 ν) → Prop}

def of_evaluations (ho : IsOpen U)
    (hpos : ∀ W, IsOpen W → W.Nonempty → W ⊆ U → 0 < ν W)
    (H : (k : ℕ) → Evaluation ν k) (v : ℕ → Lp ℝ 2 ν)
    (hv : ∀ k, ∀ x ∈ U, 0 < (H k).value v x)
    (hae : ∀ k u, Q u → ∀ᵐ x ∂ν, x ∈ U → (H k).value u x / (H k).value v x = u 0 x) :
    Regularizer ν U Q where
  value u x := (H 0).value u x / (H 0).value v x
  ae := hae 0
  smooth := by
    intro J u hu hs p hp
    rw [contDiffWithinAt_infty]
    intro k
    have hc : ContDiffOn ℝ k (fun p : ℝ × Space d =>
        (H k).value (fun j => u j p.1) p.2 / (H k).value v p.2) (J ×ˢ U) := by
      have hf := (H k).smooth u (J := J) (fun j => (hs j).of_le (by simp))
      have hg : ContDiff ℝ k (fun p : ℝ × Space d => (H k).value v p.2) :=
        ((H k).smooth_space v).comp contDiff_snd
      exact (hf.mono (show J ×ˢ U ⊆ J ×ˢ univ from fun _ hy => ⟨hy.1,mem_univ _⟩)).div hg.contDiffOn
        (fun y hy => (hv _ _ hy.2).ne')
    refine hc.congr ?_ p hp
    intro y hy
    have hn (n : ℕ) : ContinuousOn (fun x => (H n).value (fun j => u j y.1) x /
        (H n).value v x) U := ((H n).smooth_space _).continuous.continuousOn.div
      ((H n).smooth_space v).continuous.continuousOn (fun x hx => (hv n x hx).ne')
    apply eqOn_of_local_ae ho hpos (hn 0) (hn k) _ hy.2
    filter_upwards [hae 0 _ (hu y.1 hy.1),hae k _ (hu y.1 hy.1)] with x h₁ h₂ hx
    exact (h₁ hx).trans (h₂ hx).symm
  deriv := fun hu x => ((H 0).deriv hu x).div_const _

end Regularizer

end Kirchhoff.Weights.Domains.Chart
