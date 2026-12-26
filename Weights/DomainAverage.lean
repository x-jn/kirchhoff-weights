module

public import Weights.DomainLaplacian
public import Weights.DomainRadialDerivative
public import Weights.DomainTelescope
public import Weights.KernelSmoothRadius
public import Weights.KernelRecovery

/-!
# Radial averages of successive images of the Euclidean Laplacian
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open MeasureTheory Filter Set Metric
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary}
  {x : Space d} {r : ℝ}

theorem hasDerivAt_average (ho : IsOpen Ω) {u f : H Ω}
    (hf : (u, f) ∈ (laplacian Ω b).graph) (θ : Profile)
    (hr : 0 < r) (hx : closedBall x r ⊆ Ω) :
    HasDerivAt (fun s => average θ s x u) (-(r/2) * average θ.primitive r x f) r := by
  have h := hasDerivAt_kernelPair x u (fun s => kernel θ s x)
    (fun s => scaleDerivative θ s x) (continuousOn_kernel θ x)
    (continuousOn_scaleDerivative θ x) (fun _ hs y => hasDerivAt_kernel θ x y hs)
    (fun _ hs y => kernel_zero θ hs x y) hr
  let φ := test θ.primitive hr hx
  have hi : average θ.primitive r x f = ∫ y, negLap (kernel θ.primitive r x) y * u y ∂μ Ω :=
    (φ.inner_val f).symm.trans ((distributional_laplacian ho hf φ).trans
      (φ.laplacian.inner_val u))
  rw [hi, ← integral_const_mul]
  convert h using 1
  · rfl
  apply integral_congr_ae
  filter_upwards with y
  rw [scaleDerivative_eq, mul_assoc]

def jet (u : ℕ → H Ω) (n : ℕ) (x : Space d) : ℝ → ℝ :=
  telescope (fun j s => average (profile j) s x (u j)) n

theorem hasDerivAt_jet (ho : IsOpen Ω) {u : ℕ → H Ω}
    (hu : ∀ n, (u n, u (n+1)) ∈ (laplacian Ω b).graph)
    (n : ℕ) (hr : 0 < r) (hx : closedBall x r ⊆ Ω) :
    HasDerivAt (jet u n x)
      (-(coefficient n / 2) * r ^ (2*n+1) * average (profile (n+1)) r x (u (n+1))) r :=
  hasDerivAt_telescope (a := fun j s => average (profile j) s x (u j))
    (fun j => hasDerivAt_average ho (hu j) (profile j) hr hx) n

theorem ae_tendsto_jet (ho : IsOpen Ω) (u : ℕ → H Ω) :
    ∀ᵐ x ∂μ Ω, ∀ n, Tendsto (jet u n x) (𝓝[>] 0) (𝓝 (mass d base * u 0 x)) := by
  filter_upwards [ae_all_iff.mpr (fun j => average_ae_tendsto (profile j) ho (u j))]
    with x hx n
  exact tendsto_telescope (a := fun j s => average (profile j) s x (u j))
    (b := fun j => mass d (profile j) * u j x) hx n

end Kirchhoff.Weights.Domains.Radial
