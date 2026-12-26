module

public import Damping.TerminalFamilyMaximal
public import Damping.TerminalFamilyRate
public import Damping.TerminalFamilyProjection
public import Damping.TerminalFamilyObstruction

@[expose] public section

/-!
# One Dirichlet trajectory for all representations

The wave, all its graph powers, and the actual damping vector are
chosen before the spectral representation. In every representation,
the solution is maximal, has the same sparse data, and loses exactly
the energy computed by the physical Fourier series.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Unified.Stage Damping.String
open Damping.Spectral Damping.Clusters MeasureTheory Set Filter
open scoped RealInnerProductSpace

universe v

def AllModels (ω : Label → ℕ) (μ C : ℝ) (H : ℕ → ℝ) (g : ℝ → ℝ)
    (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ U V W D : OperatorPath, StrongWave g u T U V W D ∧
  (∀ t ∈ Ico 0 T, ⟪D t 0,V t 0⟫ = coefficientLoss g u t) ∧
  ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
    (F : Dirichlet.H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ)
    (hF : Represents (Friction.powerOperator 1) F ξ),
  ModelSingularity F ξ g T (fun t => U t 0) (fun t => V t 0) ∧
  (∀ t ∈ Ico 0 T, ∀ᵐ y ∂ν, ξ y ∉ range (fun i => (ω i : ℝ)) →
    F (U t 0) y = 0 ∧ F (V t 0) y = 0) ∧
  (∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) →
    ‖projection F ξ hF.1 {(ω i : ℝ)} (U 0 0)‖ + ‖projection F ξ hF.1 {(ω i : ℝ)} (V 0 0)‖ ≤
      C * Real.exp (-μ * H (i.1-1))) ∧
  (∀ φ : ℝ → ℝ, AllWeights φ (sineCoefficient (u 0)) (sineCoefficient (velocity u 0)) →
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
    (∫⁻ r, ENNReal.ofReal (Real.exp (Θ * φ r) * r ^ q)
      ∂(scalarMeasure F ξ (U 0 0) + scalarMeasure F ξ (V 0 0))) < ⊤) ∧
  (∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → Multiplies F (g ∘ ξ) (V t q) (D t q)) ∧
  (∀ t ∈ Ico 0 T, Integrable (fun y => g (ξ y) * ‖F (V t 0) y‖^2) ν ∧
    (∫ y, g (ξ y) * ‖F (V t 0) y‖^2 ∂ν) = ⟪D t 0,V t 0⟫) ∧
  IntegrableOn (fun t => ∫ y, g (ξ y) * ‖F (V t 0) y‖^2 ∂ν) (Ico 0 T) ∧
  (∫ t in Ico 0 T, ∫ y, g (ξ y) * ‖F (V t 0) y‖^2 ∂ν) =
    ∫ t in Ico 0 T, coefficientLoss g u t

namespace FamilySolution

variable {R a L A μ C T c : ℝ} {ω : Label → ℕ} {H : ℕ → ℝ}
    {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

theorem all_models (h : FamilySolution ω R a L A μ C H g T c u)
    (hg : ∀ n : ℕ, 0 ≤ g n) : AllModels.{v} ω μ C H g T u := by
  obtain ⟨U,V,W,D,hw,hno,hdiv⟩ := h.operator
  have h₁ (n : ℕ) : 0 ≤ g (freq n) := by rw [← freq_cast n]; exact hg _
  have hT := h.physical.time_pos
  have hrate (t : ℝ) (ht : t ∈ Ico 0 T) : ⟪D t 0,V t 0⟫ = coefficientLoss g u t := by
    rw [(h.coefficient_loss ht).2,(h.physical.loss t ht).2.2.1,hw.power_eq_inner ht]
  refine ⟨U,V,W,D,hw,hrate,?_⟩
  intro Y inst ν F ξ hF
  have hr (t : ℝ) (ht : t ∈ Ico 0 T) := (hw.damping_in_model hF ht (q := 0) le_rfl).rate
    EventuallyEq.rfl
  have he : EqOn (fun t => ∫ y, g (ξ y) * ‖F (V t 0) y‖^2 ∂ν)
      (coefficientLoss g u) (Ico 0 T) :=
    fun t ht => (hr t ht).2.trans (hrate t ht)
  refine ⟨model_singularity hF h₁ (hw.classical_sine hT) (hw.blowup hT hno hdiv),
    fun _ ht => h.projected_support hF hw hg ht,h.projected_estimate hF hw,
    fun _ hd _ hΘ _ hq => all_weights_in_model hF hw hT hd hΘ hq,
    fun _ ht _ hq => hw.damping_in_model hF ht hq,hr,
    h.integrated_loss.1.congr_fun he.symm measurableSet_Ico,
    setIntegral_congr_fun measurableSet_Ico he⟩

theorem models_of_waits {θ : ℝ} {M S B : ℝ → ℕ → ℝ}
    (h : FamilySolution ω R a L A μ C H g T c u)
    (w : WaitFamily a A θ g M S B) : AllModels.{v} ω μ C H g T u :=
  h.all_models (fun n => w.nonneg _ (Nat.cast_nonneg n))

end FamilySolution
end Damping.Terminal
