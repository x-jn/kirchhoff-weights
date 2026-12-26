module

import Solution
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for uniqueness, the zero mode and the terminal argument

The rotation is a closed nonlinear test with a nonsmooth coefficient
at the attained strain. The high-frequency test is conditional on mass
throughout entire physical intervals.
-/

noncomputable section
open Set MeasureTheory Filter Damping.Local Damping.SpectralTail Damping.Spectral
open scoped Topology

namespace Verification.Uniqueness

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u₀ v₀ p q : Y → E} {u v w z : ℝ → Y → E} {J : Set ℝ} {T : ℝ}

/-- A global representative agrees at all nonnegative times of any
competing solution. Even the initial representatives may differ on a null set. -/
theorem common_ae
    (hu : IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v)
    (hw : IsSolution ν ω g m J 0 p q w z) (hJ : J.OrdConnected)
    (hp : u₀ =ᵐ[ν] p) (hq : v₀ =ᵐ[ν] q)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hg₀ : ∀ y, 0 ≤ g y)
    (hm : Damping.KirchhoffLaw m) :
    ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → u t y = w t y ∧ v t y = z t y := by
  obtain ⟨hm, μ, hμ, hmμ⟩ := hm
  filter_upwards [hu.unique_ae_data hw hp hq hω hω₀ hg₀ hm hμ hmμ ordConnected_Ici hJ]
    with y hy t ht ht₀
  exact hy t ⟨ht₀, ht⟩ ht₀

/-- A circular orbit for which the coefficient law fails to be differentiable
at the strain attained at every time. -/
def orbitU (t : ℝ) : Bool → ℝ
  | true => Real.sin t
  | false => Real.cos t

def orbitV (t : ℝ) : Bool → ℝ
  | true => Real.cos t
  | false => -Real.sin t

def corner (s : ℝ) := 1 + |s - 1|

private theorem unit_strain (t : ℝ) :
    strain Measure.count (fun _ => 1) (orbitU t) = 1 := by
  simp only [strain, integral_count, Fintype.sum_bool, one_smul, orbitU, Real.norm_eq_abs, sq_abs]
  exact Real.sin_sq_add_cos_sq t

private def shift (x : ℝ) := x + 1

private theorem corner_shift : (fun x => (corner ∘ shift) x - 1) = (abs : ℝ → ℝ) := by
  funext x
  simp only [Function.comp_apply,corner,shift,add_sub_cancel_right,add_sub_cancel_left]

private theorem nondiff_shift : ¬ DifferentiableAt ℝ corner (shift 0) := by
  intro h
  have hs : DifferentiableAt ℝ shift 0 := differentiableAt_id.add_const 1
  have hd := (DifferentiableAt.comp (f := shift) 0 h hs).sub_const 1
  rw [corner_shift] at hd
  exact not_differentiableAt_abs_zero hd

theorem attained_nonsmooth (t : ℝ) :
    ¬ DifferentiableAt ℝ corner (strain Measure.count (fun _ => 1) (orbitU t)) := by
  have he : strain Measure.count (fun _ => 1) (orbitU t) = shift 0 :=
    (unit_strain t).trans (zero_add 1).symm
  rw [he]
  exact nondiff_shift

theorem rotation : IsSolution Measure.count (fun _ => 1) (fun _ => 0) corner (Ici 0) 0
    (orbitU 0) (orbitV 0) orbitU orbitV := by
  refine ⟨mem_Ici.mpr le_rfl, ?_, ?_, ?_⟩
  · intro t _
    exact ⟨(measurable_of_countable _).aestronglyMeasurable,
      (measurable_of_countable _).aestronglyMeasurable,
      integrable_count_iff.mpr (hasSum_fintype _).summable,
      integrable_count_iff.mpr (hasSum_fintype _).summable⟩
  · intro t _
    let D := fun s => ∫ i, ‖orbitU s i - orbitU t i‖ ^ 2 +
      density 1 (orbitU s i - orbitU t i) (orbitV s i - orbitV t i) ∂Measure.count
    have hD : D t = 0 := by simp [D, density]
    have hc : Continuous D := by
      simp only [D, integral_count, Fintype.sum_bool, orbitU, orbitV, density]
      fun_prop
    have h := (hc.continuousWithinAt (x := t) (s := Ici 0)).tendsto
    rw [hD] at h
    exact h
  · refine Eventually.of_forall fun i => ⟨rfl, rfl, ?_, ?_⟩
    · intro t _
      cases i
      · exact (Real.hasDerivAt_cos t).hasDerivWithinAt
      · exact (Real.hasDerivAt_sin t).hasDerivWithinAt
    · intro t _
      cases i
      · simpa [corner, unit_strain, orbitU, orbitV] using!
          (Real.hasDerivAt_sin t).neg.hasDerivWithinAt (s := Ici 0)
      · simpa [corner, unit_strain, orbitU, orbitV] using
          (Real.hasDerivAt_cos t).hasDerivWithinAt (s := Ici 0)

/-- The existence and uniqueness statement for one explicit nonlinear
example is closed, without using existence as an assumption. -/
theorem unique_rotation : Damping.GloballySolvable Measure.count (fun _ => 1)
    (fun _ => 0) corner (orbitU 0) (orbitV 0) := by
  have hl : LipschitzWith 1 corner := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [corner, Real.dist_eq, Real.norm_eq_abs] using abs_norm_sub_norm_le (x - 1) (y - 1)
  have hLaw : Damping.KirchhoffLaw corner :=
    ⟨hl.locallyLipschitz.locallyLipschitzOn, 1, zero_lt_one,
      fun _ _ => le_add_of_nonneg_right (abs_nonneg _)⟩
  refine ⟨orbitU, orbitV, rotation, ?_⟩
  intro J hJ w z hw
  exact common_ae rotation hw hJ (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
    measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) hLaw

/-- In particular the displacement is affine on the undamped kernel. -/
theorem zero_frequency
    (hu : IsSolution ν ω g m J 0 u₀ v₀ u v) (hJ : J.OrdConnected) :
    ∀ᵐ y ∂ν, ω y = 0 → g y = 0 → ∀ t ∈ J, 0 ≤ t →
      u t y = u₀ y + t • v₀ y ∧ v t y = v₀ y := by
  filter_upwards [hu.kernel hJ] with y hy hω hg t ht ht₀
  simpa [hg] using hy hω t ht ht₀

/-- Escape forbids an extension in the same graph class. -/
theorem no_global_match
    (hu : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hg₀ : ∀ y, 0 ≤ g y)
    (hm : Damping.KirchhoffLaw m)
    (he : Escapes ν ω T (fun t y => ω y • u t y) v) :
    ¬ ∃ U V, IsSolution ν ω g m (Ici 0) 0 u₀ v₀ U V := by
  obtain ⟨hm, μ, hμ, hmμ⟩ := hm
  rintro ⟨U,V,h⟩
  exact hu.no_extension_of_escape hω hω₀ hg₀ hm hμ hmμ he
    (EventuallyEq.refl _ _) (EventuallyEq.refl _ _) ordConnected_Ici hu.start.2.le h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H}
  {U V : ℝ → H} {d : ℝ} {τ r : ℕ → ℝ}

/-- A whole interval above r j is sufficient as active spectral set.
The power graphs and the limiting statements use the original Hilbert norm. -/
theorem high_intervals (hA : Represents A F ω)
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hd : 0 < d) (hr : Tendsto r atTop atTop)
    (hpow : ∀ b : ℝ, 0 ≤ b → ∀ t ∈ Ico 0 T,
      InPower F ω b (U t) ∧ InPower F ω b (V t))
    (hmass : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)),
      d ≤ ∫ y in {y | r j ≤ ω y}, mass (fun z => ω z • F (U t) z) (F (V t)) y ∂ν) :
    0 < T ∧ (∃ X : ℝ → H, (∀ t ∈ Ico 0 T, Multiplies F ω (U t) (X t)) ∧
      ∀ P Q, ¬ (Tendsto X (𝓝[<] T) (𝓝 P) ∧ Tendsto V (𝓝[<] T) (𝓝 Q))) ∧
    ∀ b : ℝ, 0 < b → ∃ Y Z : ℝ → H,
      (∀ t ∈ Ico 0 T, Multiplies F (fun y => (ω y) ^ (2 * (1 / 2 + b))) (U t) (Y t) ∧
        Multiplies F (fun y => (ω y) ^ (2 * b)) (V t) (Z t)) ∧
      Tendsto (fun t => ‖Y t‖ ^ 2 + ‖Z t‖ ^ 2) (𝓝[<] T) atTop :=
  terminal_operator (B := fun j _ => {y | r j ≤ ω y}) hA hτ h₀ hlim hd hr hpow
    (fun _ _ _ => Eventually.of_forall fun _ hy => hy) hmass

/-- An undamped extension cannot use a different unitary representation
to avoid divergence. -/
theorem no_undamped_extension [CompleteSpace H] {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {G : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ξ : Z → ℝ}
    (hF : Represents A F ω) (hG : Represents A G ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hm : Damping.KirchhoffLaw m)
    (hs : Evolution F ω (fun _ => 0) m (Ico 0 T) (U 0) (V 0) U V)
    (hb : OperatorBlowup F ω T U V) :
    ¬ ∃ W R, Evolution G ξ (fun _ => 0) m (Ici 0) (U 0) (V 0) W R :=
  hb.no_evolution (γ := fun _ => 0) hs hF hG hA hnn measurable_const
    (fun _ _ => le_rfl) hm ordConnected_Ici hb.1.le

theorem numerical_budget :
    (1/4 : ℝ) ≤ (1001/2000 : ℝ) / 2 ∧
      2 * (1/5 : ℝ) ^ 2 ≤ retained (1001/2000) (1/2000) / 2 :=
  paper_budgets le_rfl ⟨by norm_num, le_rfl⟩

/-- When the entire space is the kernel, the law can even be negative
and the measurable damping rate can be unbounded. -/
theorem nullspace_negative_law (h : InDomain ν (fun _ => 0) u₀ v₀)
    (hg : Measurable g) (hp : ∀ y, 0 ≤ g y) :
    Damping.GloballySolvable ν (fun _ => 0) g (fun _ => -1) u₀ v₀ :=
  Damping.Local.NullFlow.globally h hg hp _

section Finite
open Damping.Clusters Damping.Clusters.Narrow Kirchhoff.Weights Kirchhoff.Weights.Cluster

/-- Zero damping eliminates the drop for every finite physical packet family.
A frequency ball need not reduce to a point. -/
theorem zero_drop {ι : Type*} {c r d : ι → ℝ} {β : ℝ}
    (N : Narrow ι F ω (fun _ => 0) c r) (hβ : β ≤ 1)
    (hd : ∀ i, d i ∈ phaseWindow (fun _ => 0) (c i) (r i))
    (K : Finset ι) (ρ : ℝ) {S E₀ : ℝ}
    {W : ℝ → partialCurves β (fun _ => 0) d r K}
    (hW : OnArc (N.truncatedLaw hβ hd K) β
      (phase (centres β (fun _ => 0) d K) (fun i => r i.val) ρ) W (Icc 0 S))
    (h₀ : energy (N.truncatedLaw hβ hd K) β 0 (W 0) = E₀) :
    ∀ t ∈ Icc 0 S, energy (N.truncatedLaw hβ hd K) β 0 (W t) = E₀ := by
  intro t ht
  exact (N.undamped_arc_energy hβ hd K ρ (fun _ _ => rfl) ht.1
    (hW.mono (Icc_subset_Icc_right ht.2))).trans h₀

end Finite

#print axioms Damping.Local.IsSolution.unique
#print axioms Damping.Local.IsSolution.unique_ae_data
#print axioms Damping.Local.uniqueClosed_of_equation
#print axioms Damping.Local.IsSolution.kernel
#print axioms Damping.Local.IsSolution.no_extension_of_escape
#print axioms Damping.SpectralTail.terminal_of_active
#print axioms Damping.SpectralTail.terminal_operator
#print axioms Damping.Local.IsSolution.unique_hilbert
#print axioms Damping.Local.IsSolution.no_extension_hilbert
#print axioms Damping.SpectralTail.terminal_of_centres
#print axioms Damping.SpectralTail.terminal_of_loss
#print axioms Damping.SpectralTail.packet_centre_mass
#print axioms Damping.SpectralTail.low_bound_of_packets
#print axioms Damping.SpectralTail.OperatorBlowup.normalization
#print axioms Damping.SpectralTail.affine_energy
#print axioms Damping.Local.IsSolution.normalization
#print axioms Damping.SpectralTail.retained_solution
#print axioms Damping.Local.IsSolution.normalized_no_extension
#print axioms Damping.SpectralTail.OperatorBlowup.divergence
#print axioms Damping.SpectralTail.OperatorBlowup.no_limit
#print axioms Damping.SpectralTail.normalized_packets
#print axioms Damping.SpectralTail.normalized_windows
#print axioms Damping.SpectralTail.retention_of_packets
#print axioms Damping.SpectralTail.passive_limit
#print axioms Damping.SpectralTail.physical_retention
#print axioms Damping.SpectralTail.OperatorBlowup.change_model
#print axioms Damping.SpectralTail.OperatorBlowup.no_evolution
#print axioms Damping.SpectralTail.physical_windows
#print axioms Damping.SpectralTail.finite_window_bounds
#print axioms Damping.SpectralTail.finite_packet_passage
#print axioms Damping.SpectralTail.undamped_windows
#print axioms Damping.SpectralTail.paper_budgets
#print axioms Damping.SpectralTail.eventual_budgets
#print axioms Damping.SpectralTail.controlled_of_approximants
#print axioms Damping.SpectralTail.deriv_of_prefix
#print axioms no_undamped_extension
#print axioms numerical_budget
#print axioms Damping.Clusters.Narrow.motion_of_approximants
#print axioms Damping.Clusters.Narrow.passage
#print axioms Damping.Clusters.concatenate_arcs
#print axioms Damping.Clusters.Narrow.dissipative_truncated
#print axioms Damping.Clusters.Narrow.undamped_arc_energy
#print axioms Damping.Clusters.extract_clocks
#print axioms Damping.Clusters.response_bounds
#print axioms Damping.Clusters.finite_response
#print axioms Damping.Clusters.extract_packets
#print axioms Damping.Clusters.Narrow.extract_stopped
#print axioms Damping.Clusters.Narrow.extract_chains
#print axioms Damping.Local.NullFlow.globally
#print axioms zero_drop
#print axioms nullspace_negative_law
#print axioms attained_nonsmooth
#print axioms unique_rotation
#print axioms common_ae
#print axioms zero_frequency
#print axioms no_global_match
#print axioms high_intervals

end Verification.Uniqueness
