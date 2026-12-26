module

public import Weights.DomainMetric
public import Weights.ChartRadialDefs
import Mathlib.Tactic.Ring

/-!
# Coordinate differential identities for a local Laplace expression
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

variable {d : ℕ} {W : Set (Space d × Space d)} {V : Set (Space d)}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}
  {A : Space d × Space d → ℝ} {z : Space d × Space d}

/-- Partial coordinate derivative in the second point. -/
def dy (i : Fin d) (A : Space d × Space d → ℝ) (z : Space d × Space d) : ℝ :=
  partialD i (fun y => A (z.1,y)) z.2

def applyY (G : Space d → Space d →L[ℝ] Space d) (b : Space d → Space d)
    (A : Space d × Space d → ℝ) (z : Space d × Space d) : ℝ :=
  expression G b (fun y => A (z.1,y)) z.2

def flowY (G : Space d → Space d →L[ℝ] Space d) (q A : Space d × Space d → ℝ)
    (z : Space d × Space d) : ℝ :=
  fderiv ℝ A z (0,G z.2 (grad₂ q z))

theorem slice_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Space d × Space d → F} (ha : DifferentiableAt ℝ A z) (w : Space d) :
    fderiv ℝ (fun y => A (z.1,y)) z.2 w = fderiv ℝ A z (0,w) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have he := (ha.hasFDerivAt.comp z.2 h).fderiv
  exact congrArg (fun L : Space d →L[ℝ] F => L w) he

theorem dy_fderiv (ha : DifferentiableAt ℝ A z) (i : Fin d) :
    dy i A z = fderiv ℝ A z (0,dir i) := slice_fderiv ha _

theorem smooth_dy (ho : IsOpen W) (ha : ContDiffOn ℝ ∞ A W) (i : Fin d) :
    ContDiffOn ℝ ∞ (dy i A) W := by
  refine ((ha.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((0 : Space d),dir i)))).congr ?_
  intro z hz
  exact dy_fderiv ((ha.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) i

theorem applyY_eq (G : Space d → Space d →L[ℝ] Space d) (b : Space d → Space d)
    (A : Space d × Space d → ℝ) (z : Space d × Space d) :
    applyY G b A z =
      -(∑ i, ∑ j, G z.2 (dir j) i * dy j (dy i A) z) - ∑ i, b z.2 i * dy i A z := rfl

theorem smooth_applyY (ho : IsOpen W) (hi : W ⊆ V ×ˢ V)
    (hg : ContDiffOn ℝ ∞ G V) (hb : ContDiffOn ℝ ∞ b V) (ha : ContDiffOn ℝ ∞ A W) :
    ContDiffOn ℝ ∞ (applyY G b A) W := by
  have hg' : ContDiffOn ℝ ∞ (fun z : Space d × Space d => G z.2) W :=
    hg.comp (f := Prod.snd) contDiffOn_snd (fun _ h => (hi h).2)
  have hb' : ContDiffOn ℝ ∞ (fun z : Space d × Space d => b z.2) W :=
    hb.comp (f := Prod.snd) contDiffOn_snd (fun _ h => (hi h).2)
  have h₁ : ContDiffOn ℝ ∞
      (fun z : Space d × Space d => ∑ i, ∑ j, G z.2 (dir j) i * dy j (dy i A) z) W := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.fun_comp_contDiffOn
      (hg'.clm_apply (contDiffOn_const (c := dir j)))).mul
        (smooth_dy ho (smooth_dy ho ha i) j)
  have h₂ : ContDiffOn ℝ ∞
      (fun z : Space d × Space d => ∑ i, b z.2 i * dy i A z) W := by
    refine ContDiffOn.sum fun i _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.fun_comp_contDiffOn hb').mul
      (smooth_dy ho ha i)
  exact h₁.neg.sub h₂

theorem grad₂_repr (A : Space d × Space d → ℝ) (z : Space d × Space d) :
    grad₂ A z = ∑ i, dy i A z • dir i := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hc (i : Fin d) : ⟪e i, grad₂ A z⟫ = dy i A z := by
    rw [real_inner_comm, grad₂, inner_gradient_left]
    simp only [e, EuclideanSpace.basisFun_apply, dy, partialD, dir]
  have he := (e.sum_repr' (grad₂ A z)).symm
  simp only [hc] at he
  simpa only [e, EuclideanSpace.basisFun_apply, dir] using he

theorem cometric_pair (G : Space d → Space d →L[ℝ] Space d)
    (q A : Space d × Space d → ℝ) (z : Space d × Space d) :
    ⟪G z.2 (grad₂ q z), grad₂ A z⟫ =
      ∑ i, ∑ j, G z.2 (dir j) i * dy i A z * dy j q z := by
  rw [grad₂_repr q, grad₂_repr A, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  simp [dir, EuclideanSpace.inner_single_right]
  ring

theorem flowY_eq (G : Space d → Space d →L[ℝ] Space d)
    (q : Space d × Space d → ℝ) (ha : DifferentiableAt ℝ A z) :
    flowY G q A z = ∑ i, ∑ j, G z.2 (dir j) i * dy i A z * dy j q z := by
  rw [← cometric_pair, real_inner_comm, grad₂, inner_gradient_left, slice_fderiv ha]
  rfl

end Kirchhoff.Weights.Domains.Chart
