module

public import Kirchhoff.Statement
public import Weights.GlobalDefs

@[expose] public section

/-! The divergent case is failure of integrability for a measurable
nonnegative density, never the value of a divergent real integral. -/

noncomputable section
namespace Kirchhoff.Weights
open Set Filter MeasureTheory
open scoped Topology

def IsWeight (φ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x) ∧ MonotoneOn φ (Ici 1)

def FiniteWeight (φ : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x => φ x / x^2) (Ici 1)

def InitialEnergy (φ : ℝ → ℝ) (r : ℝ) (f g : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) ∧
  MemLp g 2 (volume.restrict (Ioo 0 Real.pi)) ∧
  Summable (fun n => Real.exp (r * φ (freq n)) * freq n *
    (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2))

def AllData (φ : ℝ → ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ Θ q : ℝ, 0 < Θ → 0 < q →
    Summable (fun n => Real.exp (Θ * φ (freq n)) * freq n ^ q *
      (coeff f n ^ 2 + coeff g n ^ 2))

/-- One time, two data, one smooth trajectory and the full one-sided limit. -/
def Breakdown (φ : ℝ → ℝ) : Prop :=
  ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    0 < T ∧ AllData φ f g ∧ SmoothSolution u T f g ∧
    (∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → InDomain q (u t) ∧ InDomain q (velocity u t)) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0) ∧
    NoStrongTrace u T ∧
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop

def FiniteDirection : Prop :=
  ∀ φ : ℝ → ℝ, IsWeight φ → FiniteWeight φ → Breakdown φ

/-- The equation in the Dirichlet basis, including the initial time. -/
def StringEvolution (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, Continuous (u t) ∧ u t 0 = 0 ∧ u t Real.pi = 0 ∧
    MemLp (u t) 2 (volume.restrict (Ioo 0 Real.pi)) ∧
    MemLp (v t) 2 (volume.restrict (Ioo 0 Real.pi)) ∧
    Summable (fun n => (freq n * coeff (u t) n) ^ 2) ∧
    ∀ n : ℕ,
      HasDerivWithinAt (fun s => coeff (u s) n) (coeff (v t) n) (Ici 0) t ∧
      HasDerivWithinAt (fun s => coeff (v s) n)
        (-(1 + ∑' j, (freq j * coeff (u t) j)^2) * freq n ^ 2 * coeff (u t) n) (Ici 0) t

end Kirchhoff.Weights
