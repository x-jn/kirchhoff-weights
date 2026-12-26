module

public import Damping.LocalLinear
public import Damping.ModalGrowth
public import Mathlib.Tactic.Module

@[expose] public section

/-! # Pointwise stability and low order difference bounds -/

noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace Damping.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b ω g μ : ℝ} {c d : ℝ → ℝ} {u₀ v₀ : E} {u v w z : ℝ → E}

namespace IsModal

theorem right (h : IsModal (Icc a b) a ω g c u₀ v₀ u v) (t : ℝ) (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun s => ω • u s) (ω • v t) (Ici t) t ∧
    HasDerivWithinAt v ((-(ω * c t)) • (ω • u t) - (2 * g) • v t) (Ici t) t :=
  ⟨(right_deriv (h.du t (Ico_subset_Icc_self ht)) ht).const_smul ω,
    right_deriv (h.dv t (Ico_subset_Icc_self ht)) ht⟩

theorem sub_right (h : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (h' : IsModal (Icc a b) a ω g d u₀ v₀ w z) (t : ℝ) (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun s => ω • u s - ω • w s) (ω • (v t - z t)) (Ici t) t ∧
    HasDerivWithinAt (fun s => v s - z s)
      ((-(ω * c t)) • (ω • u t - ω • w t) - (2 * g) • (v t - z t) +
       (-(ω * (c t - d t))) • (ω • w t)) (Ici t) t := by
  obtain ⟨hu, hv⟩ := h.right t ht
  obtain ⟨hw, hz⟩ := h'.right t ht
  refine ⟨by rw [smul_sub]; exact hu.sub hw, ?_⟩
  convert hv.sub hz using 1
  module

theorem growth (h : IsModal (Icc a b) a ω g c u₀ v₀ u v) {k : ℝ≥0}
    (hab : a ≤ b) (hμ : 0 < μ) (hg : 0 ≤ g)
    (hc : LipschitzOnWith k c (Icc a b)) (hcμ : ∀ t ∈ Icc a b, μ ≤ c t) :
    Modal.energy (c b) (ω • u b) (v b) ≤
      Modal.energy (c a) (ω • u₀) v₀ * Real.exp ((k : ℝ) / μ * (b - a)) := by
  have hu := HasDerivWithinAt.continuousOn h.du
  have hv := HasDerivWithinAt.continuousOn h.dv
  rw [← h.initialU, ← h.initialV]
  exact Modal.energy_growth (x := fun s => ω • u s) (v := v) (ω := ω)
    (k := k) hab hμ k.2 hg hc.continuousOn hcμ
    (Modal.increment_le_of_lipschitzOnWith hc) (continuousOn_const.smul hu) hv h.right

end IsModal

end Damping.Local
