module

public import Damping.LocalModes

@[expose] public section

/-!
# Measurable fundamental matrix for a prescribed coefficient

Two real scalar columns propagate data in any real Hilbert space,
including the underlying real space of a complex Hilbert space. The
columns are Borel functions of the frequency for every fixed time.
-/

noncomputable section
open Set MeasureTheory Filter
namespace Damping.Spectral.Fundamental

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} {c γ : ℝ → ℝ}

def column (hT : 0 ≤ T) (hc : ContinuousOn c (Icc 0 T))
    (γ : ℝ → ℝ) (i j r : ℝ) : ℝ → ℝ × ℝ :=
  Local.Linear.flow hT hc (r^2, 2 * γ r, i, j)

theorem measurable (hT : 0 ≤ T) (hc : ContinuousOn c (Icc 0 T))
    (hγ : Measurable γ) (i j : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measurable (fun r => column hT hc γ i j r t) := by
  have hp : Measurable (fun r : ℝ => (r^2, 2 * γ r, i, j)) :=
    (measurable_id.pow_const 2).prodMk
      ((measurable_const.mul hγ).prodMk measurable_const)
  exact (Local.Linear.continuous_flow_apply (E := ℝ) hT hc t ht).measurable.comp hp

def position (hT : 0 ≤ T) (hc : ContinuousOn c (Icc 0 T))
    (γ : ℝ → ℝ) (r : ℝ) (x y : E) (t : ℝ) : E :=
  (column hT hc γ 1 0 r t).1 • x + (column hT hc γ 0 1 r t).1 • y

def velocity (hT : 0 ≤ T) (hc : ContinuousOn c (Icc 0 T))
    (γ : ℝ → ℝ) (r : ℝ) (x y : E) (t : ℝ) : E :=
  (column hT hc γ 1 0 r t).2 • x + (column hT hc γ 0 1 r t).2 • y

private theorem linear_acc (a b d i j k l : ℝ) (x y : E) :
    (a • (b • i) - d • j) • x + (a • (b • k) - d • l) • y =
      a • (b • (i • x + k • y)) - d • (j • x + l • y) := by
  simp only [smul_eq_mul, sub_smul, smul_add, smul_smul]
  abel

theorem modal (hT : 0 ≤ T) (hc : ContinuousOn c (Icc 0 T))
    (γ : ℝ → ℝ) (r : ℝ) (x y : E) :
    Local.IsModal (Icc 0 T) 0 r (γ r) c x y
      (position hT hc γ r x y) (velocity hT hc γ r x y) := by
  have h₁ := Local.Linear.flow_modal hT hc r (γ r) (1 : ℝ) 0
  have h₂ := Local.Linear.flow_modal hT hc r (γ r) (0 : ℝ) 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [position, column, Local.Linear.flow_initial]
  · simp [velocity, column, Local.Linear.flow_initial]
  · intro t ht
    exact ((h₁.du t ht).smul_const x).add ((h₂.du t ht).smul_const y)
  · intro t ht
    have hh := ((h₁.dv t ht).smul_const x).add ((h₂.dv t ht).smul_const y)
    rw [linear_acc] at hh
    exact hh

end Damping.Spectral.Fundamental
