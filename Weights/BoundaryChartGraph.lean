module

public import Weights.DomainLocalCutoff
public import Weights.BoundaryChartCone
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Abel

/-!
# Smooth boundary as a local graph

At each boundary point one coordinate is the vertical coordinate. A
smooth function restricted to the horizontal hyperplane gives the height
of the graph. Both choices of the interior side are allowed. No common
radius, derivative bounds, or global defining function are required.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains

open Set Filter Metric Function
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {x₀ : Space d}

namespace BoundaryChart

/-- Projection to the coordinate hyperplane through the centre. -/
def horizontal (x₀ : Space d) (n : Fin d) (x : Space d) : Space d :=
  x + (x₀ n - x n) • dir n

theorem horizontal_smooth (x₀ : Space d) (n : Fin d) :
    ContDiff ℝ ∞ (horizontal x₀ n) :=
  contDiff_id.add ((contDiff_const.sub
    (EuclideanSpace.proj (𝕜 := ℝ) n).contDiff).smul contDiff_const)

@[simp] theorem horizontal_self (x₀ : Space d) (n : Fin d) :
    horizontal x₀ n x₀ = x₀ := by simp [horizontal]

theorem horizontal_shift (x₀ : Space d) (n : Fin d) (x : Space d) (s : ℝ) :
    horizontal x₀ n (x + s • dir n) = horizontal x₀ n x := by
  have he : (x + s • dir n) n = x n + s := by simp [dir]
  unfold horizontal
  rw [he, add_assoc, ← add_smul]
  congr 2
  abel

end BoundaryChart

/-- Standard local graph condition for a smooth boundary. The function
is evaluated after deleting the normal displacement from the centre, so
only its restriction to the coordinate hyperplane enters the condition. -/
def SmoothBoundary (Ω : Set (Space d)) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ (n : Fin d) (σ : ℝ) (W : Set (Space d)) (g : Space d → ℝ),
    (σ = 1 ∨ σ = -1) ∧ IsOpen W ∧ x₀ ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
    ∀ x ∈ W, x ∈ Ω ↔ 0 < σ * (x n - g (BoundaryChart.horizontal x₀ n x))

/-- A smaller patch admits a globally smooth height function constant
along vertical lines. The cutoff is made before horizontal projection. -/
theorem SmoothBoundary.graph (hs : SmoothBoundary Ω) (hx : x₀ ∈ frontier Ω) :
    ∃ (n : Fin d) (σ : ℝ) (g : Space d → ℝ), (σ = 1 ∨ σ = -1) ∧
      ContDiff ℝ ∞ g ∧ (∀ x (t : ℝ), g (x + t • dir n) = g x) ∧
      (∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < σ * (x n - g x)) := by
  obtain ⟨n,σ,W,g,hσ,ho,hxW,hg,hlocal⟩ := hs x₀ hx
  obtain ⟨φ, hφ⟩ := exists_local_test ho hg hxW
  have hπ := BoundaryChart.horizontal_smooth x₀ n
  refine ⟨n,σ,φ.f ∘ BoundaryChart.horizontal x₀ n, hσ,φ.smooth.comp hπ, ?_, ?_⟩
  · intro x t
    simp only [comp_apply, BoundaryChart.horizontal_shift]
  · have ht : Tendsto (BoundaryChart.horizontal x₀ n) (𝓝 x₀) (𝓝 x₀) := by
      simpa only [BoundaryChart.horizontal_self] using hπ.continuous.tendsto x₀
    filter_upwards [ho.eventually_mem hxW, ht.eventually hφ] with x hx he
    rw [comp_apply, he]
    exact hlocal x hx

namespace BoundaryChart

variable {n : Fin d} {g χ : Space d → ℝ}

/-- Tangential translation of the base followed by restoration of the
signed vertical distance to the graph. Outside the cutoff it fixes x. -/
def shift (n : Fin d) (g χ : Space d → ℝ) (p x : Space d) : Space d :=
  let y := x + χ x • p
  y + (g y - g x - χ x * p n) • dir n

theorem shift_smooth (n : Fin d) (hg : ContDiff ℝ ∞ g) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (uncurry (shift n g χ)) := by
  have hχ' : ContDiff ℝ ∞ (fun z : Space d × Space d => χ z.2) :=
    hχ.comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun z : Space d × Space d => z.2 + χ z.2 • z.1) :=
    contDiff_snd.add (hχ'.smul contDiff_fst)
  have hn : ContDiff ℝ ∞ (fun z : Space d × Space d => z.1 n) :=
    (EuclideanSpace.proj (𝕜 := ℝ) n).contDiff.comp contDiff_fst
  exact hy.add ((((hg.comp hy).sub (hg.comp contDiff_snd)).sub
    (hχ'.mul hn)).smul contDiff_const)

theorem shift_zero (n : Fin d) (g χ : Space d → ℝ) : shift n g χ 0 = id := by
  funext x
  simp [shift]

theorem shift_fixed (n : Fin d) (g : Space d → ℝ) (p x : Space d)
    (hx : χ x = 0) : shift n g χ p x = x := by simp [shift, hx]

theorem shift_height (hg : ∀ x (t : ℝ), g (x + t • dir n) = g x) (χ : Space d → ℝ)
    (p x : Space d) : shift n g χ p x n - g (shift n g χ p x) = x n - g x := by
  have he (y : Space d) (s : ℝ) : (y + s • dir n) n = y n + s := by simp [dir]
  let y := x + χ x • p
  let z := g y - g x - χ x * p n
  change (y + z • dir n) n - g (y + z • dir n) = _
  rw [he, hg]
  simp only [z, y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  abel

/-- The tangential coefficient on the patch where the cutoff is one. -/
def coeff (n : Fin d) (g : Space d → ℝ) (i : Fin d) (p x : Space d) : ℝ :=
  partialD i g (x + p) - dir i n

theorem coeff_smooth (hg : ContDiff ℝ ∞ g) (n i : Fin d) :
    ContDiff ℝ ∞ (uncurry (coeff n g i)) := by
  have hd : ContDiff ℝ ∞ (partialD i g) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (hd.comp (contDiff_snd.add contDiff_fst)).sub contDiff_const

variable {σ : ℝ}

/-- Constancy along normal lines annihilates the derivative in that
coordinate, including in dimension one. -/
theorem vertical_deriv (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x) (x : Space d) :
    partialD n g x = 0 := by
  have h : HasDerivAt (fun t : ℝ => g (x + t • dir n)) (partialD n g x) 0 :=
    (hg.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (line_deriv x (dir n) 0) (by simp)
  simp_rw [hv] at h
  exact h.unique (hasDerivAt_const _ _)

theorem coeff_normal (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x) (p x : Space d) :
    coeff n g n p x = -1 := by
  simp [coeff, vertical_deriv hg hv, dir]

theorem inward (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x) (hσ : σ = 1 ∨ σ = -1) (x : Space d) :
    0 < fderiv ℝ (fun y : Space d => σ * (y n - g y)) x (σ • dir n) := by
  have h := (((EuclideanSpace.proj (𝕜 := ℝ) n).hasFDerivAt (x := x)).sub
    (hg.differentiable (by simp) x).hasFDerivAt).const_mul σ
  rw [map_smul]
  have hh : fderiv ℝ (fun y : Space d => σ * (y n - g y)) x (dir n) =
      σ * (dir n n - partialD n g x) :=
    congrArg (fun D : Space d →L[ℝ] ℝ => D (dir n)) h.fderiv
  rw [hh, vertical_deriv hg hv]
  rcases hσ with rfl | rfl <;> simp [dir]

theorem tangent (hg : ContDiff ℝ ∞ g) (n i : Fin d) (p x : Space d)
    (hx : χ x = 1) :
    HasDerivAt (fun r : ℝ => shift n g χ (p + r • dir i) x)
      (dir i + coeff n g i p x • dir n) 0 := by
  have hp := line_deriv p (dir i) 0
  have hy := hp.const_add x
  have h₁ : HasDerivAt (fun r : ℝ => g (x + (p + r • dir i)))
      (partialD i g (x + p)) 0 :=
    (hg.differentiable (by simp) (x+p)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hy (by simp)
  have h₂ : HasDerivAt (fun r : ℝ => (p + r • dir i) n) (dir i n) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) n).hasFDerivAt.comp_hasDerivAt 0 hp
  simp only [shift, coeff, hx, one_smul, one_mul]
  exact hy.fun_add (((h₁.sub_const (g x)).fun_sub h₂).smul_const (dir n))

theorem maps_iff (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x)
    {K : Set (Space d)} (hK : ∀ x ∈ K, x ∈ Ω ↔ 0 < σ * (x n - g x))
    (hχ : ∀ x, x ∉ K → χ x = 0) {p : Space d}
    (hi : Injective (shift n g χ p)) (x : Space d) :
    shift n g χ p x ∈ Ω ↔ x ∈ Ω := by
  by_cases hx : x ∈ K
  · have hy : shift n g χ p x ∈ K := by
      by_contra hy
      have he := hi (shift_fixed n g p _ (hχ _ hy))
      exact hy (he.symm ▸ hx)
    rw [hK _ hy, hK _ hx, shift_height hv]
  · rw [shift_fixed n g p x (hχ x hx)]

end BoundaryChart

end Kirchhoff.Weights.Domains
