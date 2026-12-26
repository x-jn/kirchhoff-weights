module

public import Damping.LocalDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Count

@[expose] public section

/-!
# Real Dirichlet data and the blow-up topology
Coefficients use the orthonormal sine basis. Slot zero is fixed to zero.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Damping.String

def higherTerm (b : ℝ) (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (4*b) * (((n : ℝ)*u n)^2 + (v n)^2)

def HigherEnergy (b : ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑' n, higherTerm b u v n

/-- The series must converge at every time before the full left limit. -/
def Blowup (T : ℝ) (u v : ℝ → ℕ → ℝ) : Prop :=
  0 < T ∧ ∀ b : ℝ, 0 < b →
    (∀ t ∈ Ico 0 T, Summable (higherTerm b (u t) (v t))) ∧
    Tendsto (fun t => HigherEnergy b (u t) (v t)) (𝓝[<] T) atTop

def AllWeights (φ : ℝ → ℝ) (u₀ v₀ : ℕ → ℝ) : Prop :=
  ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
    Summable (fun n : ℕ => Real.exp (Θ * φ (n : ℝ)) * (n : ℝ)^q *
      ((u₀ n)^2 + (v₀ n)^2))

def Gevrey (s : ℝ) (u₀ : ℕ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Summable (fun n : ℕ => Real.exp (2*r*(n : ℝ)^(1/s)) * (u₀ n)^2)

def SmoothData (u₀ : ℕ → ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → Summable (fun n : ℕ => (n : ℝ)^(4*q) * (u₀ n)^2)

def basis (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x)

def Solves (γ : ℝ → ℝ) (J : Set ℝ) (u₀ v₀ : ℕ → ℝ) (u v : ℝ → ℕ → ℝ) : Prop :=
  u₀ 0 = 0 ∧ v₀ 0 = 0 ∧
  Local.IsSolution Measure.count (fun n : ℕ => (n : ℝ)) (fun n : ℕ => γ (n : ℝ))
    (fun s => 1 + s) J 0 u₀ v₀ u v

def SmoothRealization (T : ℝ) (u v : ℝ → ℕ → ℝ) : Prop :=
  ∃ U V : ℝ × ℝ → ℝ,
    ContDiffOn ℝ ∞ U (Ico 0 T ×ˢ Icc 0 Real.pi) ∧
    ContDiffOn ℝ ∞ V (Ico 0 T ×ˢ Icc 0 Real.pi) ∧
    ∀ t ∈ Ico 0 T, U (t,0) = 0 ∧ U (t,Real.pi) = 0 ∧
      ∀ x ∈ Icc 0 Real.pi,
        HasDerivWithinAt (fun a => U (a,x)) (V (t,x)) (Ico 0 T) t ∧
        HasSum (fun n => u t n * basis n x) (U (t,x)) ∧
        HasSum (fun n => v t n * basis n x) (V (t,x))

def Counterexample (γ φ : ℝ → ℝ) : Prop :=
  ∃ (u₀ v₀ : ℕ → ℝ) (T : ℝ) (u v : ℝ → ℕ → ℝ),
    AllWeights φ u₀ v₀ ∧ Solves γ (Ico 0 T) u₀ v₀ u v ∧
    SmoothRealization T u v ∧ Blowup T u v

end Damping.String
