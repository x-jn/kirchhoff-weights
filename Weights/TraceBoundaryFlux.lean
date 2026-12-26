module

public import Weights.TraceBoundaryWeak
public import Weights.TraceBoundaryCut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# A common weak flux identity

For a field F and source g, the integral of F·∇ψ − gψ vanishes for
every ambient test. We compare the expression with a constant vertical
derivative, applying the identity first to a cutoff vanishing on the
exterior side of the boundary.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.TraceBoundary

open Set MeasureTheory Filter Function Real
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}
  {F : Fin d → Space d → ℝ} {g ρ ψ : Space d → ℝ}

def flux (F : Fin d → Space d → ℝ) (ρ : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i, F i x * partialD i ρ x

def residual (F : Fin d → Space d → ℝ) (g ψ : Space d → ℝ) (x : Space d) : ℝ :=
  flux F ψ x - ψ x * g x

def Balanced (Ω : Set (Space d)) (F : Fin d → Space d → ℝ) (g : Space d → ℝ) : Prop :=
  ∀ φ : Probe d, Integrable (residual F g φ.f) (μ Ω) ∧
    (∫ x, residual F g φ.f x ∂μ Ω) = 0

/-- The natural pairing on the gradient space is the weak flux identity
for any family of representatives. -/
theorem balanced_of_pairing {v : Fin d → H Ω} {w : H Ω} (he : ∀ i, F i =ᵐ[μ Ω] v i)
    (h : ∀ φ : Probe d, ∑ i, ⟪v i,value Ω (φ.der i)⟫ = ⟪w,value Ω φ⟫) :
    Balanced Ω F w := by
  intro φ
  have hi : ∀ i ∈ Finset.univ,
      Integrable (fun x => F i x * partialD i φ.f x) (μ Ω) := by
    intro i _
    exact ((memLp_congr_ae (he i)).2 (Lp.memLp (v i))).integrable_mul (mem Ω (φ.der i))
  have hj : Integrable (fun x => φ.f x * w x) (μ Ω) :=
    (mem Ω φ).integrable_mul (Lp.memLp w)
  have hf : Integrable (flux F φ.f) (μ Ω) := integrable_finsetSum _ hi
  refine ⟨hf.sub hj,?_⟩
  unfold residual
  rw [integral_sub hf hj,sub_eq_zero,← inner_value,← h φ]
  unfold flux
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_value]
  apply integral_congr_ae
  filter_upwards [he i] with x hx
  change F i x * partialD i φ.f x = partialD i φ.f x * v i x
  rw [hx,mul_comm]

def adjusted (F : Fin d → Space d → ℝ) (g : Space d → ℝ) (s a : ℝ)
    (j : Fin d) (ψ : Space d → ℝ) (x : Space d) : ℝ :=
  s * residual F g ψ x - a * partialD j ψ x

theorem derivative_integrable (Ω : Set (Space d)) (φ : Probe d) (j : Fin d) :
    Integrable (partialD j φ.f) (μ Ω) :=
  ((φ.der j).smooth.continuous.integrable_of_hasCompactSupport
    (μ := volume) (φ.der j).compact).restrict

theorem Balanced.adjusted_integrable (h : Balanced Ω F g) (s a : ℝ) (j : Fin d) (φ : Probe d) :
    Integrable (adjusted F g s a j φ.f) (μ Ω) :=
  ((h φ).1.const_mul s).sub ((derivative_integrable Ω φ j).const_mul a)

theorem Balanced.adjusted_integral (h : Balanced Ω F g) (s a : ℝ) (j : Fin d) (φ : Probe d) :
    (∫ x, adjusted F g s a j φ.f x ∂μ Ω) = -a * ∫ x, partialD j φ.f x ∂μ Ω := by
  unfold adjusted
  rw [integral_sub ((h φ).1.const_mul s) ((derivative_integrable Ω φ j).const_mul a),
    integral_const_mul,integral_const_mul,(h φ).2,mul_zero,zero_sub,neg_mul]

theorem adjusted_cut (hρ : ContDiff ℝ ∞ ρ) (hψ : ContDiff ℝ ∞ ψ)
    {s a : ℝ} {j : Fin d} {x : Space d} (hψx : 0 ≤ ψ x)
    (hx : ψ x ≠ 0 → a * partialD j ρ x ≤ s * flux F ρ x) (m : ℕ) :
    cut ρ m x * adjusted F g s a j ψ x ≤ adjusted F g s a j (cut ρ m * ψ) x := by
  obtain ⟨r,hr,hd⟩ := cut_direction hρ m x
  have hf : flux F (cut ρ m * ψ) x =
      cut ρ m x * flux F ψ x + ψ x * r * flux F ρ x := by
    unfold flux
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [partial_mul (cut_smooth hρ m) hψ,hd]
    ring
  have hb : 0 ≤ ψ x * r * (s * flux F ρ x - a * partialD j ρ x) := by
    by_cases hz : ψ x = 0
    · simp only [hz,zero_mul,le_refl]
    exact mul_nonneg (mul_nonneg hψx hr) (sub_nonneg.mpr (hx hz))
  apply (le_add_of_nonneg_right hb).trans_eq
  unfold adjusted residual
  rw [hf,partial_mul (cut_smooth hρ m) hψ,hd,Pi.mul_apply]
  ring

end Kirchhoff.Weights.Domains.TraceBoundary
