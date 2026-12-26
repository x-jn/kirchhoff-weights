module

public import Weights.ClusterOrbit
public import Weights.ClusterBalance
public import Weights.ClusterLoss

@[expose] public section

/-!
# From central pairs and deviations to actual packet states

This identifies the integrated position, kinetic and damping moments
on the product of compact spectral sets. The last coordinate of the
phase parameter carries the full factor of two in the equation.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Set Finset

variable {ι : Type*} {Ω : ι → Type*} [∀ j, TopologicalSpace (Ω j)]

def assemble (z : ι → Pair) (h : Curves Ω) : Curves Ω :=
  fun j => ContinuousMap.const _ (z j) + h j

@[simp] theorem assemble_apply (z : ι → Pair) (h : Curves Ω) (j : ι) (q : Ω j) :
    assemble z h j q = z j + h j q := rfl

variable [∀ j, CompactSpace (Ω j)]

theorem assemble_continuous {X : Type*} [TopologicalSpace X]
    {z : X → ι → Pair} {h : X → Curves Ω}
    (hz : ∀ j, Continuous (fun x => z x j)) (hh : Continuous h) :
    Continuous (fun x => assemble (z x) (h x)) := by
  refine continuous_pi ?_
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((hz j).comp continuous_fst).add
    ((((continuous_apply j).comp hh).comp continuous_fst).eval continuous_snd)

section Integrated

variable [Fintype ι] [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]

@[simp] theorem strain_assemble (z : ι → Pair) (h : Curves Ω) :
    strain ν 0 (assemble z h) = strain ν z h := by
  simp [strain_integral]

@[simp] theorem kinetic_assemble (z : ι → Pair) (h : Curves Ω) :
    kinetic ν 0 (assemble z h) = kinetic ν z h := by
  simp [kinetic_integral]

@[simp] theorem energy_assemble (β : ℝ) (z : ι → Pair) (h : Curves Ω) :
    energy ν β 0 (assemble z h) = energy ν β z h := by
  rw [energy, energy, strain_assemble, kinetic_assemble]

theorem dissipation_integral (p h : Curves Ω) :
    dissipation ν p h = 2 * ∑ j, ∫ q, (p j q).2 * (h j q).2 ^ 2 ∂ν j := by
  unfold dissipation
  congr 1
  apply sum_congr rfl
  intro j _
  rw [average_apply]
  simp only [sq]
  rfl

theorem dissipation_assemble (p : Curves Ω) (z : ι → Pair) (h : Curves Ω) :
    dissipation ν p (assemble z h) =
      2 * ∑ j, weightedMoment (ν j) (second (p j)) (z j).2 (second (h j)) := by
  rw [dissipation_integral]
  congr 1

end Integrated

/-- Select the values at the marked parameter in each packet. -/
def centre (σ : ι → Param) (r : ι → ℝ) (j : ι) : Band (σ j) (r j) :=
  ⟨σ j,centre_mem_interval (σ j) (r j)⟩

variable {σ : ι → Param} {r : ι → ℝ}

def central (Z : Packets σ r) (j : ι) : Pair := Z j (centre σ r j)

def oscillation (Z : Packets σ r) : Packets σ r :=
  fun j => Z j - ContinuousMap.const _ (central Z j)

theorem assemble_central (Z : Packets σ r) :
    assemble (central Z) (oscillation Z) = Z := by
  funext j
  change ContinuousMap.const _ (central Z j) + (Z j - ContinuousMap.const _ (central Z j)) = Z j
  abel

theorem central_reconstructed {K : Kernel Pair} (hK : Regular K) (z w : ι → Pair) (i : ℕ) :
    central (assemble z (reconstructed hK σ r w i)) = z := by
  funext j
  rw [central, assemble_apply, centre, reconstructed_centre, add_zero]

/-- The time unit multiplies both coordinates. The order of the
factors agrees with the scaled physical oscillator. -/
def phase (σ : ι → Param) (r : ι → ℝ) (ρ : ℝ) : Packets σ r :=
  fun _ => ⟨fun q => (q.val.1*ρ,q.val.2*ρ),
    (continuous_subtypeVal.fst.mul continuous_const).prodMk
      (continuous_subtypeVal.snd.mul continuous_const)⟩

theorem phase_dissipative (ν : ∀ j, Measure (Band (σ j) (r j)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ j, ∀ᵐ q ∂ν j, 0 ≤ q.val.2) :
    dissipative ν (phase σ r ρ) :=
  fun j => (h j).mono fun _ hu => mul_nonneg hu hρ

theorem phase_oscillation (σ : ι → Param) (r : ι → ℝ) (ρ : ℝ) (j : ι)
    (q : Band (σ j) (r j)) :
    ‖phase σ r ρ j q - central (phase σ r ρ) j‖ ≤ radius (r j) * |ρ| := by
  have e : phase σ r ρ j q - central (phase σ r ρ) j = ρ • (q.val - σ j) := by
    apply Prod.ext <;> simp [phase,central,centre,smul_eq_mul] <;> ring
  rw [e, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (mem_interval_iff.mp q.property) (abs_nonneg _)

end Kirchhoff.Weights.Cluster
