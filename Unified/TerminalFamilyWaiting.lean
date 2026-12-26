module

public import Unified.WaitTheorem
public import Damping.TerminalFamilyUniversal
public import Damping.TerminalFamilyWeighted
public import Mathlib.Data.EReal.Basic

@[expose] public section

/-!
# The fixed-family construction in every spectral model of the string

The starting scale may depend on the prescribed family and accuracy.
It is independent of the choice of spectral representation. The original
damping function is retained everywhere, including the graph equations
and the integral budget computed from the differentiated Fourier series.
-/

noncomputable section
namespace Kirchhoff.Threshold

open Cascade Unified Damping.Clusters Damping.Terminal Damping.String
open MeasureTheory Set Filter
open scoped Topology

universe v

/-- An exact expansion of H1–H3. The supremum is extended-real so that
a multiplier unbounded on the test interval cannot pass the bound.
Summability is stated separately from the large-scale limit. -/
theorem waiting_conditions {a A ϑ : ℝ} {g : ℝ → ℝ} {V S H : ℝ → ℕ → ℝ} (ha : 1 < a) :
    Stage.WaitFamily a A ϑ g V S H ↔
    (∀ x ≥ 0, 0 ≤ g x) ∧ 0 < ϑ ∧ ϑ < 1 ∧
    (∀ᶠ R : ℝ in atTop, ∀ j,
      (1 ≤ V R j ∧ 1 ≤ S R j ∧ 1 ≤ H R j) ∧
      (V R j ≤ V R (j+1) ∧ V R (j+1) ≤ a * V R j) ∧
      (S R j ≤ S R (j+1) ∧ S R (j+1) ≤ a^ϑ * S R j) ∧
      (S R j ≤ H R j ∧ H R j ≤ H R (j+1))) ∧
    (∀ᶠ R : ℝ in atTop, ∀ j,
      (⨆ x : Icc (0:ℝ) (A * Damping.Waits.freq R a j), (g x : EReal)) ≤
        ((V R j - 1 : ℝ) : EReal) ∧
      V R j + Real.log (Damping.Waits.freq R a j)^2 ≤ S R j) ∧
    (∀ᶠ R : ℝ in atTop, Summable (fun j => H R j * V R j / Damping.Waits.freq R a j)) ∧
    Tendsto (fun R => ∑' j, H R j * V R j / Damping.Waits.freq R a j) atTop (𝓝 0) := by
  constructor
  · intro w
    refine ⟨w.nonneg,w.positive,w.exponent,?_,?_,w.schedules.mono fun _ h => h.finite,w.small⟩
    · filter_upwards [w.schedules,w.short] with R h hS
      intro j
      exact ⟨⟨h.one j,h.Sle j,h.Hle j⟩,⟨h.Umono (Nat.le_succ j),h.step j⟩,
        ⟨h.Smono (Nat.le_succ j),hS j⟩,h.upper j,h.Hmono (Nat.le_succ j)⟩
    filter_upwards [w.schedules,w.majorant] with R h hm
    intro j
    refine ⟨iSup_le fun x => EReal.coe_le_coe_iff.mpr ?_,h.lower j⟩
    rw [le_sub_iff_add_le,add_comm]
    exact hm j _ x.2.1 x.2.2
  rintro ⟨hg,hθ,hθ',h₁,h₂,h₃,h₄⟩
  refine ⟨⟨ha,?_,h₄⟩,hg,hθ,hθ',?_,?_⟩
  · filter_upwards [h₁,h₂,h₃,eventually_ge_atTop (1:ℝ)] with R h k hs hR
    exact ⟨ha,hR,fun j => (h j).1.1,monotone_nat_of_le_succ fun j => (h j).2.1.1,
      fun j => (h j).2.1.2,monotone_nat_of_le_succ fun j => (h j).2.2.1.1,
      monotone_nat_of_le_succ fun j => (h j).2.2.2.2,fun j => (k j).2,
      fun j => (h j).2.2.2.1,hs⟩
  · exact h₁.mono fun _ h j => (h j).2.2.1.2
  filter_upwards [h₂] with R k
  intro j x hx he
  have h := (le_iSup (fun y : Icc (0:ℝ) (A * Damping.Waits.freq R a j) => (g y : EReal))
    ⟨x,hx,he⟩).trans (k j).1
  rw [add_comm,← le_sub_iff_add_le]
  exact EReal.coe_le_coe_iff.mp h

structure WaitingWave (a L A μ : ℝ) (Ω₀ : Label → ℝ) (g : ℝ → ℝ) (H : ℕ → ℝ)
    (ε R : ℝ) (ω : Label → ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  rounding : ∀ i, |(ω i : ℝ) - R * Ω₀ i| ≤ 1/2
  active : ∀ m i, i ∈ activeAt m → (ω i : ℝ) ≤ A * Damping.Waits.freq R a (m/4)
  wave : FamilySolution ω R a L A μ 16000 H g T (1001/2) u
  duration : T ∈ Ioo 0 ε
  initial : doubledEnergy u 0 = 2002000
  retained : ∀ t ∈ Ico 0 T, 2002000 - ε ≤ doubledEnergy u t
  spatial : 4 * (∫ t in Ico 0 T, spatialPower g u t) < ε
  coefficients : ∀ t ∈ Ico 0 T,
    (∀ n, HasDerivWithinAt (fun r => coeff (u r) n) (coeff (velocity u t) n) (Ici 0) t) ∧
    Summable (fun n => g (freq n) * derivWithin (fun r => coeff (u r) n) (Ici 0) t ^ 2)
  integrable : IntegrableOn (coefficientLoss g u) (Ico 0 T)
  loss : 4 * (∫ t in Ico 0 T, coefficientLoss g u t) < ε
  support : ∀ t ∈ Ico 0 T, ∀ n ∉ range ω,
    sineCoefficient (u t) n = 0 ∧ sineCoefficient (velocity u t) n = 0
  maximal : ∀ T' > T, ∀ z : ℝ → ℝ → ℝ,
    z 0 =ᵐ[stringMeasure] u 0 → velocity z 0 =ᵐ[stringMeasure] velocity u 0 →
    ¬ ∃ U V W D, StrongWave g z T' U V W D
  models : AllModels.{v} ω μ 16000 H g T u

def SpectralWaitingConclusion (a L A μ : ℝ) (Ω₀ : Label → ℝ)
    (g : ℝ → ℝ) (H : ℝ → ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R₀ ≥ (1 : ℝ), ∀ R ≥ R₀,
    ∃ (ω : Label → ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ),
      WaitingWave.{v} a L A μ Ω₀ g (H R) ε R ω T u

theorem WaitingConclusion.spectral {a L A μ : ℝ} {Ω₀ : Label → ℝ}
    {g : ℝ → ℝ} {H : ℝ → ℕ → ℝ}
    (h : WaitingConclusion a L A μ Ω₀ g H) (hg : ∀ n : ℕ, 0 ≤ g n) :
    SpectralWaitingConclusion.{v} a L A μ Ω₀ g H := by
  intro ε hε
  obtain ⟨R₀,hR,hall⟩ := h ε hε
  refine ⟨R₀,hR,?_⟩
  intro R hR'
  obtain ⟨ω,T,u,hr,ha,hw,ht,hi,hb,hs⟩ := hall R hR'
  obtain ⟨hI,he⟩ := hw.integrated_loss
  refine ⟨ω,T,u,hr,ha,hw,⟨hw.physical.time_pos,ht⟩,hi,hb,hs,
    fun _ h' => ⟨hw.coefficient_derivative h',(hw.coefficient_loss h').1⟩,
    hI,?_,fun _ h' => hw.support hg h',?_,hw.all_models hg⟩
  · rwa [he]
  rintro T' hT' z hx hy ⟨U,V,W,D,hz⟩
  exact hw.no_strong_extension hg hT' hx hy hz

/-- The same quantifier order as the fixed-family theorem. No monotonicity,
measurability or scaling assumption is added to the damping function. -/
theorem fixed_family_models :
    ∃ a L U A μ : ℝ, 1 < a ∧ a < 2 ∧ 0 < L ∧ L < U ∧ 2 + a * U ≤ A ∧ 0 < μ ∧
      ∀ ϑ : ℝ, ϑ < 1 → ∃ Ω₀ : Label → ℝ,
        (∀ i, L * a^i.1 ≤ Ω₀ i ∧ Ω₀ i ≤ U * a^i.1) ∧
        ∀ (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ), Stage.WaitFamily a A ϑ g V S H →
          SpectralWaitingConclusion.{v} a L A μ Ω₀ g H := by
  obtain ⟨a,L,U,A,μ,h₁,h₂,h₃,h₄,h₅,h₆,h⟩ := fixed_family
  refine ⟨a,L,U,A,μ,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  intro ϑ hϑ
  obtain ⟨Ω₀,hΩ,hall⟩ := h ϑ hϑ
  exact ⟨Ω₀,hΩ,fun g V S H w =>
    (hall g V S H w).spectral (fun n => w.nonneg _ (Nat.cast_nonneg n))⟩

theorem square_root_waits_models :
    ∃ a L A μ : ℝ, 1 < a ∧ 0 < L ∧ L < A ∧ 0 < μ ∧
      ∃ Ω₀ : Label → ℝ, ∀ H : ℝ → ℕ → ℝ,
      (∀ᶠ R : ℝ in atTop, ∀ j, Real.sqrt (Damping.Waits.freq R a j) ≤ H R j ∧
        H R j ≤ H R (j+1)) →
      (∀ᶠ R : ℝ in atTop, Summable (fun j => H R j / Damping.Waits.freq R a j)) →
      Tendsto (fun R => ∑' j, H R j / Damping.Waits.freq R a j) atTop (𝓝 0) →
      SpectralWaitingConclusion.{v} a L A μ Ω₀ (fun _ => 0) H := by
  obtain ⟨a,L,A,μ,h₁,h₂,h₃,h₄,Ω₀,h⟩ := square_root_waits
  exact ⟨a,L,A,μ,h₁,h₂,h₃,h₄,Ω₀,fun H k₁ k₂ k₃ => (h H k₁ k₂ k₃).spectral (fun _ => le_rfl)⟩

theorem WaitingWave.undamped {a L A μ ε R T : ℝ} {Ω₀ : Label → ℝ} {ω : Label → ℕ}
    {H : ℕ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : WaitingWave.{v} a L A μ Ω₀ (fun _ => 0) H ε R ω T u) :
    SmoothSolution u T (u 0) (velocity u 0) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = 2002000) ∧
    ∀ t, coefficientLoss (fun _ => 0) u t = 0 :=
  ⟨h.wave.physical.equation.undamped,fun _ ht => (h.wave.conserved ht).trans h.initial,
    fun _ => by simp [coefficientLoss]⟩

end Kirchhoff.Threshold
