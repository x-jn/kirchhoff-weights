module

public import Weights.DomainPatch
public import Weights.ChartBounds
public import Weights.DomainChartChain
import Mathlib.Tactic.Ring

/-!
# Localized tests at a positive scale
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open Set Filter Function Metric
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a : Space d} {R : Radial G V a} (P : Patch R)
  {A : Space d × Space d → ℝ} {r : ℝ}

theorem exists_patch (R : Radial G V a) (hg : ContDiffOn ℝ ∞ G V)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u,u⟫) : Nonempty (Patch R) := by
  obtain ⟨ε,c,C,hε,hc,hC,hD,_,hb⟩ := R.local_bounds hg hp
  exact ⟨⟨ε,c,C,hε,hc,hC,hD,hb⟩⟩

def truncate (A : Space d × Space d → ℝ) (z : Space d × Space d) : ℝ :=
  P.cut z.1 * P.cut z.2 * A z

theorem truncate_smooth (ha : ContDiffOn ℝ ∞ A R.D) :
    ContDiffOn ℝ ∞ (P.truncate A) R.D :=
  (((P.cut.contDiff.comp contDiff_fst).mul
    (P.cut.contDiff.comp contDiff_snd)).contDiffOn).mul ha

theorem truncate_support (A : Space d × Space d → ℝ) : tsupport (P.truncate A) ⊆ R.D := by
  refine Subset.trans ?_ P.inside
  refine closure_minimal (support_subset_iff'.mpr ?_)
    (P.compact_K.isClosed.prod P.compact_K.isClosed)
  intro z hz
  by_cases h₁ : z.1 ∈ P.K
  · have h₂ : z.2 ∉ P.K := fun h => hz ⟨h₁,h⟩
    simp [truncate, P.cut_zero h₂]
  · simp [truncate, P.cut_zero h₁]

theorem truncate_zero (A : Space d × Space d → ℝ) (x y : Space d) (hy : y ∉ P.K) :
    P.truncate A (x,y) = 0 := by simp [truncate, P.cut_zero hy]

def kernel (A : Space d × Space d → ℝ) (θ : Shape) (r : ℝ) (x y : Space d) : ℝ :=
  P.truncate A (x,y) * core (fun w => R.q (x,w)) θ r y

def kernelDerivative (A : Space d × Space d → ℝ) (θ : Shape) (r : ℝ)
    (x y : Space d) : ℝ :=
  P.truncate A (x,y) * coreDerivative (fun w => R.q (x,w)) θ r y

theorem smooth_kernel (ha : ContDiffOn ℝ ∞ A R.D) (θ : Shape) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × Space d × Space d => P.kernel A θ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ) := by
  let S : Set (ℝ × Space d × Space d) := Ioi 0 ×ˢ R.D
  have hr : ContDiffOn ℝ ∞ (fun p => p.1) S := contDiffOn_fst
  have hA : ContDiffOn ℝ ∞ (fun p => A p.2) S :=
    ha.comp contDiffOn_snd (fun _ h => h.2)
  have hq : ContDiffOn ℝ ∞ (fun p => R.q p.2) S :=
    R.smooth_q.comp contDiffOn_snd (fun _ h => h.2)
  have hb : ContDiffOn ℝ ∞ (fun p => (p.1 ^ d)⁻¹ * θ.f (R.q p.2 / p.1 ^ 2)) S :=
    ((hr.pow _).inv (fun _ h => pow_ne_zero _ (ne_of_gt h.1))).mul
      (θ.smooth.fun_comp_contDiffOn (hq.div (hr.pow _) (fun _ h => pow_ne_zero _ (ne_of_gt h.1))))
  have h := P.lift_smooth isOpen_Ioi (hA.mul hb)
  refine h.congr ?_
  intro p _
  simp only [kernel, truncate, core, lift]
  ring

theorem smooth_kernelDerivative (ha : ContDiffOn ℝ ∞ A R.D) (θ : Shape) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × Space d × Space d => P.kernelDerivative A θ p.1 p.2.1 p.2.2)
        (Ioi 0 ×ˢ univ) := by
  let S : Set (ℝ × Space d × Space d) := Ioi 0 ×ˢ R.D
  have hr : ContDiffOn ℝ ∞ (fun p => p.1) S := contDiffOn_fst
  have hA : ContDiffOn ℝ ∞ (fun p => A p.2) S :=
    ha.comp contDiffOn_snd (fun _ h => h.2)
  have hq : ContDiffOn ℝ ∞ (fun p => R.q p.2) S :=
    R.smooth_q.comp contDiffOn_snd (fun _ h => h.2)
  have hval := hq.div (hr.pow 2) (fun _ h => pow_ne_zero _ (ne_of_gt h.1))
  have hscale := (hr.pow d).inv (fun _ h => pow_ne_zero _ (ne_of_gt h.1))
  have hb := hscale.mul (θ.smooth.fun_comp_contDiffOn hval)
  have hb' := hscale.mul ((contDiff_infty_iff_deriv.mp θ.smooth).2.fun_comp_contDiffOn hval)
  have h₂ := (hr.pow 2).inv (fun _ h => pow_ne_zero _ (ne_of_gt h.1))
  have hc := (hr.inv (fun _ h => ne_of_gt h.1)).mul
    (((contDiffOn_const (c := (d : ℝ))).mul hb).add
      ((((contDiffOn_const (c := (2 : ℝ))).mul hq).mul h₂).mul hb'))
  have h := P.lift_smooth isOpen_Ioi (hA.mul hc.neg)
  refine h.congr ?_
  intro p _
  simp only [kernelDerivative, truncate, coreDerivative, core, corePrime, lift, Pi.inv_apply, Pi.div_apply, mul_assoc]

theorem kernel_smooth (ha : ContDiffOn ℝ ∞ A R.D) (θ : Shape) (hr : 0 < r) :
    ContDiff ℝ ∞ (fun z : Space d × Space d => P.kernel A θ r z.1 z.2) :=
  contDiffOn_univ.mp ((P.smooth_kernel ha θ).comp (f := fun z => (r,z))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ⟨hr, mem_univ _⟩))

theorem kernel_zero (A : Space d × Space d → ℝ) (θ : Shape) (r : ℝ) (x y : Space d)
    (hy : y ∉ P.K) : P.kernel A θ r x y = 0 := by rw [kernel, P.truncate_zero _ _ _ hy, zero_mul]

theorem kernel_support (A : Space d × Space d → ℝ) (θ : Shape) (r : ℝ) (x : Space d) :
    tsupport (P.kernel A θ r x) ⊆ P.K :=
  closure_minimal (support_subset_iff'.mpr (P.kernel_zero A θ r x)) P.compact_K.isClosed

def test (ha : ContDiffOn ℝ ∞ A R.D) (θ : Shape) (hr : 0 < r) (x : Space d) : Test V where
  f := P.kernel A θ r x
  smooth := (P.kernel_smooth ha θ hr).comp (f := fun y => (x,y))
    (contDiff_const.prodMk contDiff_id)
  compact := P.compact_K.of_isClosed_subset (isClosed_tsupport _) (P.kernel_support _ _ _ _)
  inside := (P.kernel_support _ _ _ _).trans P.K_subset

end Kirchhoff.Weights.Domains.Chart.Patch
