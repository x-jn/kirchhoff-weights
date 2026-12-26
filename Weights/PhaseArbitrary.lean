module

public import Weights.PhaseCertified

@[expose] public section

/-!
# Finite correction on arbitrary waiting arrays

The certificate supplies the geometric construction. The damping
and the three actual waiting arrays are independent arguments.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping.Clusters

variable {γ φ : ℝ → ℝ} {p : ℕ} [NeZero p]

def ArbitrarySolverAt (s : Certified γ φ) (μ : ℝ) (K : ℕ) (z : Param p)
    (d T R : ℝ) (g : ℝ → ℝ) (V S H : ℕ → ℝ) : Prop :=
  ∃ (b : Unified.Select.Levels) (θ δ ν Z N B Y : ℝ) (q : Stage.Passive.Constants),
    Unified.Select.Known s.X K z b θ μ δ ν (μ/4) 1 B R V S H s.A s.L Z N Y q s.δ s.J g ∧
    ∀ c : Label → ℝ, (∀ i, |c i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
      History.Continues Bool p s.X K z b θ μ δ ν (μ/4) B Z N Y s.δ d T R V S H q g c

theorem canonical_solver_iff {s : Certified γ φ} {μ d T R : ℝ} {K : ℕ} {z : Param p} :
    SolverAt s μ K z d T R ↔
      ArbitrarySolverAt s μ K z d T R γ
        (Damping.Waits.ups γ R s.a s.A) (Damping.Waits.short γ R s.a s.A)
        (Damping.Waits.long γ φ (Damping.Waits.tail γ φ) R s.a s.A s.k) := Iff.rfl

end Kirchhoff.Weights.Phase.Atomic
