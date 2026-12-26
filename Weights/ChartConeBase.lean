module

public import Weights.ChartRadialDefs
public import Weights.DomainCone
public import Weights.DomainProfile
import Mathlib.Tactic.Ring

/-!
# Finite smoothness of radial kernels with a moving centre

In the positive half-space the parameter x is inserted in the ordinary
cone as the vector r • x. The cone dilation cancels this factor, so
the cometric is evaluated at x. A cutoff in x and an ellipticity bound
give compact support in the two variables (x,v) simultaneously.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Set Metric Filter Function
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a : Space d}

/-- A radial kernel of degree m, extended by zero on nonpositive radii. -/
def scaled (q : Space d × Space d → ℝ) (θ : Domains.Radial.Profile)
    (m : ℕ) (p : ℝ × Space d × Space d) : ℝ :=
  if 0 < p.1 then p.1 ^ m * θ.f (q p.2 / p.1 ^ 2) else 0

private def localized (G : Space d → Space d →L[ℝ] Space d)
    (θ : Domains.Radial.Profile) (χ : ContDiffBump a) (z : Space d × Space d) : ℝ :=
  χ z.1 * θ.f ⟪G z.1 z.2, z.2⟫

private theorem smooth_localized (θ : Domains.Radial.Profile) (χ : ContDiffBump a)
    (hg : ContDiffOn ℝ ∞ G V) (hi : closedBall a χ.rOut ⊆ interior V) :
    ContDiff ℝ ∞ (localized G θ χ) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hx : z.1 ∈ closedBall a χ.rOut
  · have hg' : ContDiffAt ℝ ∞ G z.1 := hg.contDiffAt (mem_interior_iff_mem_nhds.mp (hi hx))
    have hq : ContDiffAt ℝ ∞ (fun p : Space d × Space d => ⟪G p.1 p.2, p.2⟫) z :=
      ((hg'.comp z contDiffAt_fst).clm_apply contDiffAt_snd).inner ℝ contDiffAt_snd
    exact (χ.contDiffAt.comp z contDiffAt_fst).mul (θ.smooth.contDiffAt.comp z hq)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hx)]
      with p hp
    have hp' : χ.rOut < dist p.1 a := lt_of_not_ge hp
    rw [localized, χ.zero_of_le_dist hp'.le, zero_mul]

private theorem compact_localized (θ : Domains.Radial.Profile) (χ : ContDiffBump a)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ closedBall a χ.rOut, ∀ u, c * ‖u‖ ^ 2 ≤ ⟪G x u, u⟫) :
    HasCompactSupport (localized G θ χ) := by
  let B := closedBall a χ.rOut ×ˢ closedBall (0 : Space d) (Real.sqrt (1 / c))
  have hb : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine hb.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hb.isClosed)
  intro z hz
  have hh : χ z.1 * θ.f ⟪G z.1 z.2, z.2⟫ ≠ 0 := hz
  obtain ⟨hχ,hθ⟩ := mul_ne_zero_iff.mp hh
  have hx : z.1 ∈ closedBall a χ.rOut :=
    ball_subset_closedBall (χ.support_eq ▸ (show z.1 ∈ support χ from hχ))
  refine ⟨hx, ?_⟩
  rw [mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀' hc).mpr
  exact (hl _ hx _).trans (le_of_not_gt fun hs => hθ (θ.vanish _ hs.le))

private theorem scaled_eq_cone (θ : Domains.Radial.Profile) (χ : ContDiffBump a)
    (m : ℕ) (G : Space d → Space d →L[ℝ] Space d) (L : Space d × Space d → Space d)
    (p : ℝ × Space d × Space d) (hχ : χ p.2.1 = 1) :
    scaled (radialSquare G L) θ m p =
      Domains.Radial.cone m (localized G θ χ) (p.1,p.1 • p.2.1,L p.2) := by
  by_cases hr : 0 < p.1
  · rw [scaled, Domains.Radial.cone, ite_eq_left hr, ite_eq_left hr]
    let x := p.2.1
    let v := L p.2
    change p.1 ^ m * θ.f (⟪G x v, v⟫ / p.1 ^ 2) =
      p.1 ^ m • localized G θ χ (p.1⁻¹ • p.1 • x, p.1⁻¹ • v)
    rw [inv_smul_smul₀ hr.ne', localized, smul_eq_mul]
    change χ x = 1 at hχ
    simp only [hχ, one_mul, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [div_eq_mul_inv, ← inv_pow]
    congr 2
    ring
  · simp [scaled, Domains.Radial.cone, hr]

/-- Smoothness near a point where the cometric has a uniform lower bound. -/
theorem contDiffAt_scaled_of_bounds {L : Space d × Space d → Space d}
    {p : ℝ × Space d × Space d} (hg : ContDiffOn ℝ ∞ G V)
    (hL : ContDiffAt ℝ ∞ L p.2) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hi : closedBall p.2.1 ε ⊆ V)
    (hl : ∀ x ∈ closedBall p.2.1 ε, ∀ u, c * ‖u‖ ^ 2 ≤ ⟪G x u, u⟫)
    (θ : Domains.Radial.Profile) {k m : ℕ} (hk : k < m) :
    ContDiffAt ℝ k (scaled (radialSquare G L) θ m) p := by
  let χ : ContDiffBump p.2.1 :=
    ⟨ε / 2 / 2, ε / 2, half_pos (half_pos hε), half_lt_self (half_pos hε)⟩
  have hχ : closedBall p.2.1 χ.rOut ⊆ interior V :=
    (closedBall_subset_ball (half_lt_self hε)).trans
      (interior_maximal (ball_subset_closedBall.trans hi) isOpen_ball)
  have hη := smooth_localized θ χ hg hχ
  have hco := compact_localized (G := G) θ χ hc
    (fun x hx => hl x (closedBall_subset_closedBall (half_lt_self hε).le hx))
  have hf := Domains.Radial.contDiff_cone hk hη hco
  have hφ : ContDiffAt ℝ k (fun z : ℝ × Space d × Space d =>
      (z.1,z.1 • z.2.1,L z.2)) p :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.smul (contDiffAt_fst.comp p contDiffAt_snd)).prodMk
      ((hL.of_le (by simp)).comp p contDiffAt_snd))
  refine (hf.contDiffAt.comp p hφ).congr_of_eventuallyEq ?_
  have hx : ContinuousAt (fun z : ℝ × Space d × Space d => z.2.1) p := by fun_prop
  filter_upwards [hx.eventually (closedBall_mem_nhds p.2.1 χ.rIn_pos)] with z hz
  exact scaled_eq_cone θ χ m G L z (χ.one_of_mem_closedBall hz)

end Kirchhoff.Weights.Domains.Chart
