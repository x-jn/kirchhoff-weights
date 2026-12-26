module

public import Weights.PhaseScalar
public import Damping.SpectralCertifiedReady

@[expose] public section

/-!
# Finite correction at one certified choice

The width and the array are existential. All constants on which
these choices depend may be fixed first. The output must use the
same array, duration bounds and preparation rate at every large
scale and the same actual frequencies in the model and correction.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Filter Set
open Damping.Clusters Damping
open Damping.Waits (ups short long)

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {μ d T : ℝ}
    {p K : ℕ} [NeZero p] {z : Param p}

def SolverAt (s : Certified γ φ) (μ : ℝ) (K : ℕ) (z : Param p) (d T R : ℝ) : Prop :=
  ∃ (b : Unified.Select.Levels) (θ δ ν Z N B Y : ℝ) (q : Stage.Passive.Constants),
    s.KnownAt Z N μ K z b θ δ ν B Y q R ∧
    ∀ c : Label → ℝ, (∀ i, |c i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
      History.Continues Bool p s.X K z b θ μ δ ν (μ/4) B Z N Y s.δ d T R
        (ups γ R s.a s.A) (short γ R s.a s.A)
        (long γ φ (Damping.Waits.tail γ φ) R s.a s.A s.k) q γ c

def FiniteSteps (γ φ : ℝ → ℝ) : Prop :=
  ∀ s : Certified γ φ, s.Available →
    ∃ μ : ℝ, 0 < μ ∧ ∃ K p : ℕ, ∃ _hp : NeZero p, ∃ z : Param p,
      s.Selected μ K z ∧ ∃ d T : ℝ, 0 < d ∧ 0 < T ∧
        ∀ᶠ R : ℝ in atTop, SolverAt s μ K z d T R

theorem solvers (h : ∀ᶠ R : ℝ in atTop, SolverAt s μ K z d T R) :
    Solvers s.X z γ φ K s.k s.A s.L (μ/4) μ d T := by
  apply Eventually.frequently
  filter_upwards [h] with R hR
  obtain ⟨b,θ,δ,ν,Z,N,B,Y,q,hk,hc⟩ := hR
  exact ⟨b,θ,δ,ν,B,Z,N,Y,s.δ,s.J,q,hk,hc⟩

theorem scalar (hμ : 0 < μ) (h : ∀ᶠ R : ℝ in atTop, SolverAt s μ K z d T R) :
    ScalarConstruction γ φ s.a s.A (1/2000) (1001/2000) (μ/4) μ d T K s.k
      (Ω s.a 1 (18/5) (factors z)) :=
  construction_of_solver s.grows (by norm_num) s.cap
    (zero_lt_one.trans_le (le_max_left _ _)) (by positivity) s.schedule (solvers h)

theorem FiniteSteps.scalar (h : FiniteSteps γ φ) (s : Certified γ φ) (hs : s.Available) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ K p : ℕ, ∃ _hp : NeZero p, ∃ z : Param p,
      s.Selected μ K z ∧ ∃ d T : ℝ, 0 < d ∧ 0 < T ∧
        ScalarConstruction γ φ s.a s.A (1/2000) (1001/2000) (μ/4) μ d T K s.k
          (Ω s.a 1 (18/5) (factors z)) := by
  obtain ⟨μ,hμ,K,p,hp,z,hz,d,T,hd,hT,hR⟩ := h s hs
  exact ⟨μ,hμ,K,p,hp,z,hz,d,T,hd,hT,Atomic.scalar hμ hR⟩

end Kirchhoff.Weights.Phase.Atomic
