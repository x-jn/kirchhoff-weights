module

public import Damping.UniquenessOperator
public import Damping.ClustersProjection

@[expose] public section

/-!
# From a cluster centre to the full spectral mass on the active edges

The centre need not be an eigenfrequency or bear any measure. The
comparison uses the norm of the projected pair and an error measured
against the centre times a unit spectral vector.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Spectral Damping.Clusters

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H}
  {u v : ℝ → H} {T d : ℝ} {τ p : ℕ → ℝ} {C : Set ℝ}

omit [InnerProductSpace ℝ H] in
private theorem split_pair (U X : H) :
    ‖X‖ ^ 2 ≤ 2 * ‖U‖ ^ 2 + 2 * ‖U - X‖ ^ 2 := by
  have h : ‖X‖ ≤ ‖U‖ + ‖U - X‖ := by simpa using norm_sub_le U (U - X)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖U‖ - ‖U - X‖)]

theorem centre_mass {P X V : H} {a b : ℝ}
    (hp : ‖P‖ = 1) (hc : d ≤ a ^ 2 + b ^ 2)
    (herr : ‖X - a • P‖ ^ 2 + ‖V - b • P‖ ^ 2 ≤ d / 4) :
    d / 4 ≤ ‖X‖ ^ 2 + ‖V‖ ^ 2 := by
  have hx := split_pair X (a • P)
  have hv := split_pair V (b • P)
  simp only [norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs] at hx hv
  linarith only [hx, hv, hc, herr]

/-- The two Borel projections give the actual integral over the window,
including any atoms at its endpoints. -/
theorem projection_mass (F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν)
    (hω : Measurable ω) (hC : MeasurableSet C) (X V : H) :
    ‖projection F ω hω C X‖ ^ 2 + ‖projection F ω hω C V‖ ^ 2 =
      ∫ y in ω ⁻¹' C, mass (F X) (F V) y ∂ν := by
  have hx := projection_ae F ω hω hC X
  have hv := projection_ae F ω hω hC V
  have he := mass_isometry F.toLinearIsometry
    (X := projection F ω hω C X) (V := projection F ω hω C V) hx hv
  rw [← he.2, ← integral_indicator (hω hC)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ ω ⁻¹' C <;> simp [mass, hy]

theorem active_mass_of_centre (hω : Measurable ω) (hC : MeasurableSet C)
    {X U V P : H} (hx : Multiplies F ω U X) {a b : ℝ}
    (hp : ‖P‖ = 1) (hc : d ≤ a ^ 2 + b ^ 2)
    (herr : ‖projection F ω hω C X - a • P‖ ^ 2 +
      ‖projection F ω hω C V - b • P‖ ^ 2 ≤ d / 4) :
    d / 4 ≤ ∫ y in ω ⁻¹' C, mass (fun z => ω z • F U z) (F V) y ∂ν := by
  have hmass := centre_mass hp hc herr
  rw [projection_mass F hω hC] at hmass
  refine hmass.trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae hx] with y hy
  simp only [mass, hy]

/-- At each time one may choose any active cluster with a positive
central energy. The index and the cluster may vary with time. -/
theorem terminal_of_centres (hA : Represents A F ω)
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hd : 0 < d) (hdiv : Tendsto p atTop atTop)
    (hpow : ∀ q : ℝ, 0 ≤ q → ∀ t ∈ Ico 0 T,
      InPower F ω q (u t) ∧ InPower F ω q (v t))
    (hc : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), ∃ (C : Set ℝ) (X P : H) (a b : ℝ),
      MeasurableSet C ∧ C ⊆ Ici (p j) ∧ Multiplies F ω (u t) X ∧ ‖P‖ = 1 ∧
      d ≤ a ^ 2 + b ^ 2 ∧ ‖projection F ω hA.1 C X - a • P‖ ^ 2 +
      ‖projection F ω hA.1 C (v t) - b • P‖ ^ 2 ≤ d / 4) :
    0 < T ∧ (∃ X : ℝ → H, (∀ t ∈ Ico 0 T, Multiplies F ω (u t) (X t)) ∧
      ∀ P Q, ¬ (Tendsto X (𝓝[<] T) (𝓝 P) ∧ Tendsto v (𝓝[<] T) (𝓝 Q))) ∧
    ∀ b : ℝ, 0 < b → ∃ U V : ℝ → H,
      (∀ t ∈ Ico 0 T, Multiplies F (fun y => (ω y) ^ (2 * (1 / 2 + b))) (u t) (U t) ∧
        Multiplies F (fun y => (ω y) ^ (2 * b)) (v t) (V t)) ∧
      Tendsto (fun t => ‖U t‖ ^ 2 + ‖V t‖ ^ 2) (𝓝[<] T) atTop := by
  classical
  let W := fun (j : ℕ) (t : ℝ) =>
    if ht : t ∈ Ico (τ j) (τ (j + 1)) then (hc j t ht).choose else ∅
  refine terminal_operator (B := fun j t => ω ⁻¹' W j t) hA hτ h₀ hlim
    (show 0 < d / 4 by positivity) hdiv hpow ?_ ?_
  · intro j t ht
    obtain ⟨_, _, _, _, _, hs, _⟩ := (hc j t ht).choose_spec
    rw [show W j t = (hc j t ht).choose from dite_eq_left ht]
    exact Eventually.of_forall fun _ hy => hs hy
  · intro j t ht
    obtain ⟨X, P, a, b, hS, _, hx, hp, hcent, herr⟩ := (hc j t ht).choose_spec
    rw [show W j t = (hc j t ht).choose from dite_eq_left ht]
    exact active_mass_of_centre hA.1 hS hx hp hcent herr

end Damping.SpectralTail
