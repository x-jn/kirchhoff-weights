module

public import Kirchhoff.Gevrey.Specification
public import Kirchhoff.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

namespace Kirchhoff
open Filter Set
open scoped Topology

section
attribute [local instance] Kirchhoff.numeralTwo

def GevreyData (s r : ℝ) (u₀ u₁ : ℝ → ℝ) : Prop :=
  Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) *
    ((freq n)^2 * (coeff u₀ n)^2 + (coeff u₁ n)^2))

end

structure SmoothBreakdown (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  positive : 0 < T
  data : ∀ k : ℕ, InDomain k u₀ ∧ InDomain k u₁
  smooth : SmoothSolution u T u₀ u₁
  domains : ∀ t ∈ Ico 0 T, ∀ b : ℝ, InDomain b (u t) ∧ InDomain b (velocity u t)
  conserved : ∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0
  noTrace : NoStrongTrace u T
  diverges : ∀ σ : ℝ, 0 < σ →
    Tendsto (fun t => normSq (1/2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop
  unique : ∀ (S : ℝ) (v : ℝ → ℝ → ℝ), SmoothSolution v S u₀ u₁ →
    ∀ t ∈ Ico 0 T, t ∈ Ico 0 S → ∀ y ∈ Icc 0 Real.pi,
      u t y = v t y ∧ velocity u t y = velocity v t y
  maximal : IsGreatest {S | 0 < S ∧ ∃ v, SmoothSolution v S u₀ u₁} T

def GevreyBreakdown (s : ℝ) : Prop :=
  ∃ T u₀ u₁ u, SmoothBreakdown T u₀ u₁ u ∧ ∃ r : ℝ, 0 < r ∧ GevreyData s r u₀ u₁

def G1 : Prop := ∀ s : ℝ, 1 < s → GevreyBreakdown s

def G2 : Prop :=
  ∃ T u₀ u₁ u, SmoothBreakdown T u₀ u₁ u ∧
    ∀ s : ℝ, 1 < s → ∃ r : ℝ, 0 < r ∧ GevreyData s r u₀ u₁

theorem G2.g1 (h : G2) : G1 := by
  obtain ⟨T, u₀, u₁, u, hw, hd⟩ := h
  exact fun s hs => ⟨T, u₀, u₁, u, hw, hd s hs⟩

theorem GevreyData.mono {s t r : ℝ} {u₀ u₁ : ℝ → ℝ}
    (h : GevreyData s r u₀ u₁) (hs : 0 < s) (hst : s ≤ t) (hr : 0 ≤ r) :
    GevreyData t r u₀ u₁ := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ freq n from le_add_of_nonneg_left (Nat.cast_nonneg _))
    (one_div_le_one_div_of_le hs hst)) (by positivity)

theorem GevreyBreakdown.mono {s t : ℝ} (h : GevreyBreakdown s) (hs : 0 < s) (hst : s ≤ t) :
    GevreyBreakdown t := by
  obtain ⟨T, u₀, u₁, u, hw, r, hr, hd⟩ := h
  exact ⟨T, u₀, u₁, u, hw, r, hr, hd.mono hs hst hr.le⟩

theorem g1_of_sequence {s : ℕ → ℝ} (hs : ∀ k, 1 < s k) (ht : Tendsto s atTop (𝓝 1))
    (h : ∀ k, GevreyBreakdown (s k)) : G1 := by
  intro x hx
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hx).exists
  exact (h k).mono (zero_lt_one.trans (hs k)) hk.le

end Kirchhoff
