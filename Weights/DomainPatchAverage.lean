module

public import Weights.DomainPatchWeights
public import Weights.ChartConeRadius
public import Weights.ChartConePair

/-!
# Pairing chart kernels with square-integrable data
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENat

variable {d k m : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a x : Space d} {R : Radial G V a} (P : Patch R)
  {A : Space d × Space d → ℝ} {r : ℝ} {ν : Measure (Space d)}

def avg (A : Space d × Space d → ℝ) (θ : Shape) (u : Lp ℝ 2 ν) (x : Space d) (r : ℝ) : ℝ :=
  ∫ y, P.kernel A θ r x y * u y ∂ν

def avgDerivative (A : Space d × Space d → ℝ) (θ : Shape)
    (u : Lp ℝ 2 ν) (x : Space d) (r : ℝ) : ℝ :=
  ∫ y, P.kernelDerivative A θ r x y * u y ∂ν

theorem integrable_pair (hν : ν P.K ≠ ⊤) (u : Lp ℝ 2 ν) {f : Space d → ℝ}
    (hc : Continuous f) (hz : ∀ y ∉ P.K, f y = 0) :
    Integrable (fun y => f y * u y) ν := by
  have hsup : tsupport f ⊆ P.K :=
    closure_minimal (support_subset_iff'.mpr hz) P.compact_K.isClosed
  have hf : MemLp f 2 ν := (hc.memLp_top_of_hasCompactSupport
    (P.compact_K.of_isClosed_subset (isClosed_tsupport _) hsup) ν
    ).mono_exponent_of_measure_support_ne_top hz hν le_top
  exact hf.integrable_mul (Lp.memLp u)

theorem integrable_kernel (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (θ : Shape) (hr : 0 < r) (x : Space d) (u : Lp ℝ 2 ν) :
    Integrable (fun y => P.kernel A θ r x y * u y) ν :=
  P.integrable_pair hν u (P.test ha θ hr x).smooth.continuous (P.kernel_zero A θ r x)

theorem integrable_kernelDerivative (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (θ : Shape) (hr : 0 < r) (x : Space d) (u : Lp ℝ 2 ν) :
    Integrable (fun y => P.kernelDerivative A θ r x y * u y) ν := by
  refine P.integrable_pair hν u ?_ ?_
  · exact continuousOn_univ.mp ((P.smooth_kernelDerivative ha θ).continuousOn.comp
      (f := fun y => (r,x,y)) (continuousOn_const.prodMk
        (continuousOn_const.prodMk continuousOn_id)) (fun _ _ => ⟨hr,mem_univ _⟩))
  · exact fun y hy => by rw [kernelDerivative, P.truncate_zero _ _ _ hy, zero_mul]

private theorem restrict_center {K : ℝ → Space d → Space d → ℝ}
    (h : ContinuousOn (fun p : ℝ × Space d × Space d => K p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (x : Space d) : ContinuousOn (uncurry (fun r => K r x)) (Ioi 0 ×ˢ univ) :=
  h.comp (f := fun p : ℝ × Space d => (p.1,x,p.2))
    (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
    (fun _ h => ⟨h.1,mem_univ _⟩)

theorem kernel_hasDerivAt (A : Space d × Space d → ℝ) (θ : Shape) (x y : Space d)
    (hr : 0 < r) :
    HasDerivAt (fun s => P.kernel A θ s x y) (P.kernelDerivative A θ r x y) r :=
  (hasDerivAt_core (fun w => R.q (x,w)) θ hr y).const_mul (P.truncate A (x,y))

theorem hasDerivAt_avg (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (θ : Shape) (u : Lp ℝ 2 ν) (x : Space d) (hr : 0 < r) :
    HasDerivAt (P.avg A θ u x) (P.avgDerivative A θ u x r) r := by
  unfold avg avgDerivative
  refine Chart.hasDerivAt_kernelPair P.compact_K hν u
    (fun s => P.kernel A θ s x) (fun s => P.kernelDerivative A θ s x) ?_ ?_ ?_ ?_ hr
  · exact restrict_center (K := P.kernel A θ) (P.smooth_kernel ha θ).continuousOn x
  · exact restrict_center (K := P.kernelDerivative A θ)
      (P.smooth_kernelDerivative ha θ).continuousOn x
  · exact fun _ hs y => P.kernel_hasDerivAt A θ x y hs
  · exact fun s _ => P.kernel_zero A θ s x

theorem smooth_avg (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (θ : Shape) (hr : 0 < r) :
    ContDiff ℝ ∞ (fun p : Lp ℝ 2 ν × Space d => P.avg A θ p.1 p.2 r) := by
  let ι : (Lp ℝ 2 ν × Space d) × Space d → Space d × Space d := fun p => (p.1.2,p.2)
  have hi : ContDiff ℝ ∞ ι := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  refine KernelSmooth.contDiff_pair (n := ⊤) (ν := ν)
    (u := fun p : Lp ℝ 2 ν × Space d => p.1) ((P.kernel_smooth ha θ hr).comp hi)
    contDiff_fst ?_
  exact fun _ => ⟨P.K, P.compact_K, hν,
    Eventually.of_forall fun p => P.kernel_zero A θ r p.2⟩

def scaledAvg (m : ℕ) (A : Space d × Space d → ℝ) (θ : Shape)
    (u : Lp ℝ 2 ν) (x : Space d) (r : ℝ) : ℝ :=
  ∫ y, P.truncate A (x,y) * scaled R.q θ m (r,x,y) * u y ∂ν

theorem scaledAvg_eq (A : Space d × Space d → ℝ) (θ : Shape) {j : ℕ}
    (hj : d ≤ j) (u : Lp ℝ 2 ν) (x : Space d) (hr : 0 < r) :
    P.scaledAvg (j-d) A θ u x r = r ^ j * P.avg A θ u x r := by
  rw [scaledAvg, avg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [scaled, ite_eq_left hr, kernel, core, pow_sub₀ _ hr.ne' hj]
  ring

theorem smooth_scaledAvg (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (hg : ContDiffOn ℝ ∞ G V) (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫)
    (θ : Shape) (hk : k < m) :
    ContDiff ℝ k (fun p : (Lp ℝ 2 ν × Space d) × ℝ =>
      P.scaledAvg m A θ p.1.1 p.1.2 p.2) :=
  R.contDiff_scaledPair hg hp θ hk ((P.truncate_smooth ha).of_le (by simp))
    (P.truncate_support A) P.compact_K hν (P.truncate_zero A)

theorem continuous_scaledAvg (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (hg : ContDiffOn ℝ ∞ G V) (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫)
    (θ : Shape) (hm : 0 < m) (u : Lp ℝ 2 ν) (x : Space d) :
    Continuous (P.scaledAvg m A θ u x) :=
  (P.smooth_scaledAvg hν ha hg hp θ hm).continuous.comp
    (f := fun s : ℝ => ((u,x),s)) (continuous_const.prodMk continuous_id)

theorem smooth_integral (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (hg : ContDiffOn ℝ ∞ G V) (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫)
    (θ : Shape) (hk : k < m) :
    ContDiff ℝ k (fun p : Lp ℝ 2 ν × Space d =>
      ∫ r in (0 : ℝ)..P.radius, P.scaledAvg m A θ p.1 p.2 r) :=
  R.contDiff_scaledIntegral hg hp θ hk ((P.truncate_smooth ha).of_le (by simp))
    (P.truncate_support A) P.compact_K hν (P.truncate_zero A) _

end Kirchhoff.Weights.Domains.Chart.Patch
