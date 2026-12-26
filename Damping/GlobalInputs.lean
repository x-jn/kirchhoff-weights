module

public import Damping.EnergyDefs
public import Damping.RegularityStrain
public import Damping.ModalVariation

@[expose] public section

/-!
# Estimates before applying the Osgood criterion

The constants here are fixed on a forward time interval. In particular
there is no bound on the integral of the strain rate in these hypotheses.
The estimates are derived in `Damping.ModalEstimates`.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Damping

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Y]

structure ForwardBounds (ν : Measure Y) (ω g : Y → ℝ) (m : ℝ → ℝ) (J : Set ℝ)
    (u₀ v₀ : Y → E) (u v : ℝ → Y → E) (K : ℝ≥0) (μ k : ℝ) : Prop where
  one_le : 1 ≤ K
  pos : 0 < k
  lip : LipschitzOnWith K m ((fun t => Local.strain ν ω (u t)) '' J)
  one_frequency : ∀ᵐ y ∂ν, 1 ≤ ω y → ∀ t ∈ J,
    Modal.energy (m (Local.strain ν ω (u t))) (ω y • u t y) (v t y) ≤
      3 * Modal.energy (m (Local.strain ν ω (u 0))) (ω y • u₀ y) (v₀ y) *
        Real.exp (2 / μ * Modal.variation K 0 (fun s => Local.strainRate ν ω (u s) (v s)) t -
          k * g y * t)
  integrable : ∀ t ∈ J,
    Integrable (fun y => Modal.energy (m (Local.strain ν ω (u t))) (ω y • u t y) (v t y)) ν ∧
    Integrable (fun y => ω y * Modal.energy (m (Local.strain ν ω (u t)))
      (ω y • u t y) (v t y)) ν ∧
    IntegrableOn (fun y => g y * Modal.energy (m (Local.strain ν ω (u t)))
      (ω y • u t y) (v t y)) {y | 1 ≤ ω y} ν
  rate : ∀ t ∈ J, (K : ℝ) * |Local.strainRate ν ω (u t) (v t)| ≤
    (K : ℝ) / Real.sqrt μ * (∫ y, ω y * Modal.energy (m (Local.strain ν ω (u t)))
      (ω y • u t y) (v t y) ∂ν)
  bounds : ∃ B > (0 : ℝ), ∀ t ∈ J,
    (∫ y, Modal.energy (m (Local.strain ν ω (u t))) (ω y • u t y) (v t y) ∂ν) ≤ B ∧
    ∀ a ∈ Icc (0 : ℝ) t, IntervalIntegrable
      (fun s => Energy.dissipation ν ω g (m (Local.strain ν ω (u s))) (u s) (v s)) volume a t ∧
      (∫ s in a..t, Energy.dissipation ν ω g (m (Local.strain ν ω (u s))) (u s) (v s)) ≤ B

end Damping
