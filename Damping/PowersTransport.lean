module

public import Damping.PowersIntegral
public import Weights.Statement
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Transferring a weight to a subcritical damping power

Changing frequency to x^(1−2σ) transports the scalar test for an
arbitrary weight, including a discontinuous one. This is a change of
variables in the integral only. No solutions are transferred.
-/

noncomputable section

open Set Real MeasureTheory

namespace Damping.Powers

variable {δ σ d : ℝ} {ψ : ℝ → ℝ}

theorem pullback_weight (hd : 0 < d) (hψ : Weight ψ) :
    Weight (fun x : ℝ => ψ (x^d)) := by
  have hhi (x : ℝ) (hx : 1 ≤ x) := Real.one_le_rpow hx hd.le
  exact ⟨fun _ hx _ hy hxy => hψ.1 (hhi _ hx) (hhi _ hy)
    (rpow_le_rpow (zero_le_one.trans hx) hxy hd.le),
    fun _ hx => hψ.2 _ (hhi _ hx)⟩

theorem pullback_tail (hd : 0 < d) (ψ : ℝ → ℝ) :
    IntegrableOn (fun y => ψ y / y^2) (Ioi 1) ↔
    IntegrableOn (fun x : ℝ => ψ (x^d) * x^(-1-d)) (Ioi 1) := by
  have him : (fun x : ℝ => x^d) '' Ioi 1 = Ioi 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Real.one_lt_rpow hx hd
    · intro hy
      refine ⟨y^(d⁻¹), Real.one_lt_rpow hy (inv_pos.mpr hd), ?_⟩
      dsimp only
      rw [← rpow_mul (zero_le_one.trans (mem_Ioi.mp hy).le), inv_mul_cancel₀ hd.ne',rpow_one]
  have hm : MonotoneOn (fun x : ℝ => x^d) (Ioi 1) :=
    fun x hx _ _ hxy => rpow_le_rpow (zero_le_one.trans (mem_Ioi.mp hx).le) hxy hd.le
  have hf : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun t => t^d) (d * x^(d-1)) (Ioi 1) x :=
    fun x hx => (Real.hasDerivAt_rpow_const (Or.inl
      (zero_lt_one.trans (mem_Ioi.mp hx)).ne')).hasDerivWithinAt
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi hf hm (fun y => ψ y / y^2)
  rw [him] at h
  refine h.trans (Iff.trans (integrableOn_congr_fun ?_ measurableSet_Ioi)
    (integrable_const_mul_iff (c := d) (μ := volume.restrict (Ioi (1 : ℝ)))
      (isUnit_iff_ne_zero.mpr hd.ne') (fun x : ℝ => ψ (x^d) * x^(-1-d))))
  intro x hx
  have hx0 := zero_lt_one.trans (mem_Ioi.mp hx)
  have hp := rpow_pos_of_pos hx0 d
  have hpow : x^(d-1) = x^(-1-d) * (x^d)^2 := by
    rw [sq, ← rpow_add hx0, ← rpow_add hx0]
    ring_nf
  simp only [smul_eq_mul,hpow]
  field_simp

/-- The exact bridge to the undamped finite-weight property on the
closed ray, with the harmless endpoint at one kept explicit. -/
theorem power_finite_iff_finiteWeight (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hψ : Weight ψ) :
    Waits.criterion (power δ σ) (fun x : ℝ => ψ (x^(1-2*σ))) < ⊤ ↔
      Kirchhoff.Weights.FiniteWeight ψ := by
  have hd : 0 < 1-2*σ := by linarith
  rw [integral_finite_iff hδ hσ (pullback_weight hd hψ), and_iff_right hlt,
    Kirchhoff.Weights.FiniteWeight,
    integrableOn_Ici_iff_integrableOn_Ioi (by finiteness),
    pullback_tail hd, show -1 - (1-2*σ) = 2*σ-2 by ring]

theorem pullback_criterion (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hψ : Weight ψ) :
    Waits.criterion (power δ σ) (fun x : ℝ => ψ (x^(1-2*σ))) < ⊤ ↔
    Waits.criterion (fun _ => 0) ψ < ⊤ := by
  rw [power_finite_iff_finiteWeight hδ hσ hlt hψ,
    ← Waits.finite_iff monotoneOn_const (fun _ _ => le_rfl) hψ.1 hψ.2,
    undamped_iff, Kirchhoff.Weights.FiniteWeight,
    integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)]

end Damping.Powers
