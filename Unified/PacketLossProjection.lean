module

public import Unified.PacketLossMode

@[expose] public section

/-!
# Rates expressed directly on the two coordinates

The second projection is taken inside the continuous function before
computing the mean. These statements allow the pointwise estimates
to be supplied on the original pair functions.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Weights.Cluster (Pair second)
open MeasureTheory (Measure IsProbabilityMeasure)
open Set

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (p : C(Ω, Pair))
    {M s : ℝ}

theorem rate_bound_pair (v : C(Ω, Pair))
    (h : ∀ᵐ x ∂ν, |density ((p x).2/2) (v x).2| ≤ M) :
    |rate ν p (second v)| ≤ M :=
  rate_bound ν p (second v) h

theorem rate_center_pair (v : C(Ω, Pair))
    (h : ∀ᵐ x ∂ν, |density ((p x).2/2) (v x).2 - s| ≤ M) :
    |rate ν p (second v) - s| ≤ M :=
  rate_center ν p (second v) h

theorem retained_pair (v w : ℝ → C(Ω, Pair))
    {κ : Loss.Compact} {D E e q ε : ℝ}
    (hq : 0 ≤ q) (hε : 0 ≤ ε) (h₁ : ε ≤ 1)
    (hd : ∀ᵐ x ∂ν, |(p x).2/2| ≤ q*κ.U)
    (hv : ∀ t ∈ Icc 0 D, ∀ᵐ x ∂ν, |(v t x).2| ≤ κ.U * ε)
    (hw : ∀ t ∈ Icc 0 E, ∀ᵐ x ∂ν, |(w t x).2| ≤ κ.U * ε)
    (hc : ∀ t, t ∈ Icc 0 D → t ∈ Icc 0 E → ∀ᵐ x ∂ν,
      |(v t x).2 - (w t x).2| ≤ 2 * (Loss.variation κ.U κ.T * e)) :
    RateBounds κ q e D E ε 0 (fun t => rate ν p (second (v t)))
      (fun t => rate ν p (second (w t))) :=
  retained ν p (fun t => second (v t)) (fun t => second (w t)) hq hε h₁ hd hv hw hc

end Kirchhoff.Unified.Stage.PacketLoss
