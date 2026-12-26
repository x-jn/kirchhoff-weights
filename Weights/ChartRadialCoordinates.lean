module

public import Weights.ChartRadialInverse
public import Weights.ChartRadialFlow

/-!
# Squared radial coordinate and its transport equation

The initial momentum and its endpoint are local coordinates on the space
of pairs of chart points near the diagonal. The generating function of
this change of variables is half the squared radial coordinate. Its
first variation in both endpoints recovers the two momenta.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights.Domains.Chart.Characteristics

variable {d : ℕ}

namespace Spray

variable {G : Space d → Space d →L[ℝ] Space d} {V : Set (Space d)}
  {a : Space d} (S : Spray G a)

/-- All the identities required of trajectories in the restricted chart. -/
structure Valid (z : Phase d) : Prop where
  regular : Regular G S.F z
  diag : ∀ v : Phase d, fderiv ℝ S.X (z.1,0) v = v.1 + G z.1 v.2
  vertical : fderiv ℝ S.X z (0,z.2) = G (S.X z) (S.P z)
  conserved : ⟪G (S.X z) (S.P z),S.P z⟫ = ⟪G z.1 z.2,z.2⟫
  action : ∀ v : Phase d,
    ⟪S.P z, fderiv ℝ S.X z v⟫ - ⟪z.2,v.1⟫ = fderiv ℝ (kinetic G) z v

/-- Positivity eliminates the kernel of the differential of the endpoint
map (x,p) ↦ (x,X(x,p)) at the zero section. -/
theorem endpoint_injective (hp : ∀ u, u ≠ 0 → 0 < ⟪G a u, u⟫)
    (v : Phase d) (h1 : v.1 = 0) (h2 : fderiv ℝ S.X (a,0) v = 0) : v = 0 := by
  rw [S.dX_zero.self_of_nhds v, h1, zero_add] at h2
  apply Prod.ext h1
  change v.2 = 0
  by_contra hn
  have h := hp v.2 hn
  rw [h2, inner_zero_left] at h
  exact lt_irrefl _ h

/-- Differentiate with respect to both endpoints before restricting the
initial endpoint to the centre of a radial slice. -/
theorem square_variation (B : InversePatch S.X V a) (hb : ∀ z ∈ B.T, S.Valid z)
    {y : Phase d} (hy : y ∈ B.D) (w : Phase d) :
    fderiv ℝ (radialSquare G B.L) y w =
      2 * (⟪S.P (y.1,B.L y),w.2⟫ - ⟪B.L y,w.1⟫) := by
  let Ψ : Phase d → Phase d := fun u => (u.1,B.L u)
  have hv := hb _ (B.map_L _ hy)
  have hL := B.smooth_L.contDiffAt (B.open_D.mem_nhds hy)
  have hΨ := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk
    (hL.differentiableAt (by simp)).hasFDerivAt
  have he : radialSquare G B.L = fun u => 2 * (kinetic G ∘ Ψ) u := by
    funext u
    simp only [radialSquare, Function.comp_apply, Ψ, kinetic]
    ring
  have hd := (hv.regular.diff.hasFDerivAt.comp y hΨ).const_mul (2:ℝ)
  rw [he, hd.fderiv]
  change 2 * fderiv ℝ (kinetic G) (y.1,B.L y) (w.1, fderiv ℝ B.L y w) = _
  rw [← hv.action, B.d_right S.smooth_X hy w]

/-- The two radial identities follow from the first variation of the action,
conservation of energy, and homogeneity in the initial momentum. -/
theorem radial_of_patch (B : InversePatch S.X V a) (hb : ∀ z ∈ B.T, S.Valid z) :
    Nonempty (Radial G V a) := by
  let moment : Phase d → Space d := fun y => S.P (y.1,B.L y)
  have hexp (x : Space d) (hx : (x,0) ∈ B.T) : S.X (x,0) = x :=
    S.X_zero (hb _ hx).regular
  have hdiag {x : Space d} (hx : (x,x) ∈ B.D) : (x,(0:Space d)) ∈ B.T := by
    simpa only [zero_smul] using B.star _ (B.map_L _ hx) 0 (left_mem_Icc.mpr zero_le_one)
  have hq (y : Phase d) (hy : y ∈ B.D) : ContDiffAt ℝ ∞ (radialSquare G B.L) y := by
    have hg := (hb _ (B.map_L _ hy)).regular.smooth
    have hL := B.smooth_L.contDiffAt (B.open_D.mem_nhds hy)
    exact ((hg.comp y contDiffAt_fst).clm_apply hL).inner ℝ hL
  have hgrad (y : Phase d) (hy : y ∈ B.D) :
      grad₂ (radialSquare G B.L) y = (2:ℝ) • moment y := by
    apply ext_inner_right ℝ
    intro w
    have hd := ((hq y hy).differentiableAt (by simp)).hasFDerivAt.comp y.2
      (hasFDerivAt_prodMk_right y.1 y.2)
    rw [grad₂, inner_gradient_left, real_inner_smul_left]
    change fderiv ℝ (radialSquare G B.L ∘ fun t => (y.1,t)) y.2 w = _
    rw [hd.fderiv]
    change fderiv ℝ (radialSquare G B.L) y (0,w) = _
    rw [S.square_variation B hb hy, inner_zero_right, sub_zero]
  refine ⟨{
    D := B.D
    T := B.T
    exp := S.X
    log := B.L
    moment := moment
    open_D := B.open_D
    open_T := B.open_T
    mem_D := ?_
    mem_T := B.mem_T
    sub_D := B.sub_D
    sub_T := fun z hz => ⟨(B.sub_D (B.map_X _ hz)).1, mem_univ _⟩
    star := B.star
    smooth_exp := S.smooth_X.contDiffOn
    smooth_log := B.smooth_L
    smooth_moment := ?_
    map_exp := B.map_X
    map_log := B.map_L
    log_exp := B.left
    exp_log := B.right
    exp_zero := hexp
    log_diag := ?_
    smooth_q := fun y hy => (hq y hy).contDiffWithinAt
    d_q := fun _ hy => S.square_variation B hb hy
    grad_eq := hgrad
    eikonal := ?_
    radial := ?_
    d_log_diag := ?_ }⟩
  · simpa only [hexp a B.mem_T] using B.map_X _ B.mem_T
  · exact S.smooth_P.comp_contDiffOn (contDiffOn_fst.prodMk B.smooth_L)
  · intro x hx
    have h := B.left _ (hdiag hx)
    rw [hexp _ (hdiag hx)] at h
    exact h
  · intro y hy
    have h := (hb _ (B.map_L _ hy)).conserved
    rw [B.right _ hy] at h
    rw [hgrad _ hy, map_smul, real_inner_smul_left, real_inner_smul_right]
    change 2 * (2 * ⟪G y.2 (S.P (y.1,B.L y)),S.P (y.1,B.L y)⟫) = _
    rw [h, radialSquare]
    ring
  · intro y hy
    have hz := B.map_L _ hy
    have h := B.d_left S.smooth_X hz (0,B.L y)
    rw [(hb _ hz).vertical, B.right _ hy] at h
    rw [hgrad _ hy, map_smul, show ((0 : Space d),(2:ℝ) • G y.2 (moment y)) =
      (2:ℝ) • ((0 : Space d),G y.2 (moment y)) by simp, map_smul]
    exact congrArg (fun u : Space d => (2:ℝ) • u) h
  · intro x hx w
    have hz := hdiag hx
    have h := B.d_left S.smooth_X hz (0,w)
    rw [(hb _ hz).diag, hexp _ hz, zero_add] at h
    exact h

end Spray

end Kirchhoff.Weights.Domains.Chart.Characteristics
