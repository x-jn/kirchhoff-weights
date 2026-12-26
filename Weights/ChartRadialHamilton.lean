module

public import Weights.ChartRadialDefs
public import Weights.EikonalFlow
public import Weights.EikonalHamilton

/-!
# Quadratic Hamiltonian of a cometric

A quadratic Hamiltonian is smooth even at zero momentum. Its flow has two
useful identities, scaling of the fibre and first variation of the action.
They will be used only where the cutoff is identically one.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights.Domains.Chart.Characteristics

variable {d : ℕ}

abbrev Phase (d : ℕ) := Space d × Space d

def kinetic (G : Space d → Space d →L[ℝ] Space d) (z : Phase d) : ℝ :=
  (1/2 : ℝ) * ⟪G z.1 z.2, z.2⟫

def scale (r : ℝ) : Phase d →L[ℝ] Phase d :=
  (ContinuousLinearMap.fst ℝ (Space d) (Space d)).prod
    (r • ContinuousLinearMap.snd ℝ (Space d) (Space d))

theorem scale_apply (r : ℝ) (z : Phase d) : scale r z = (z.1,r • z.2) := rfl

variable {G : Space d → Space d →L[ℝ] Space d} {z : Phase d}

theorem smooth_kinetic (hg : ContDiffAt ℝ ∞ G z.1) :
    ContDiffAt ℝ ∞ (kinetic G) z :=
  contDiffAt_const.mul
    (((hg.comp z contDiffAt_fst).clm_apply contDiffAt_snd).inner ℝ contDiffAt_snd)

theorem d_kinetic (hg : DifferentiableAt ℝ G z.1)
    (hs : ∀ u v, ⟪G z.1 u, v⟫ = ⟪u, G z.1 v⟫) (v : Phase d) :
    fderiv ℝ (kinetic G) z v =
      ⟪G z.1 z.2,v.2⟫ + (1/2 : ℝ) * ⟪fderiv ℝ G z.1 v.1 z.2, z.2⟫ := by
  have h := (((hg.hasFDerivAt.comp z hasFDerivAt_fst).clm_apply hasFDerivAt_snd).inner ℝ
    hasFDerivAt_snd).const_mul (1/2 : ℝ)
  have hv := DFunLike.congr_fun h.fderiv v
  change fderiv ℝ (kinetic G) z v =
    (1/2 : ℝ) * (⟪G z.1 z.2,v.2⟫ +
      ⟪G z.1 v.2 + fderiv ℝ G z.1 v.1 z.2, z.2⟫) at hv
  rw [hv, inner_add_left, hs v.2 z.2, real_inner_comm (G z.1 z.2) v.2]
  ring

theorem velocity (hg : DifferentiableAt ℝ G z.1)
    (hs : ∀ u v, ⟪G z.1 u, v⟫ = ⟪u, G z.1 v⟫) :
    (Eikonal.field (kinetic G) z).1 = G z.1 z.2 := by
  apply ext_inner_right ℝ
  intro w
  have h := d_kinetic hg hs (0,w)
  rw [Eikonal.field_pairing] at h
  simpa using h

theorem force_pairing (hg : DifferentiableAt ℝ G z.1)
    (hs : ∀ u v, ⟪G z.1 u, v⟫ = ⟪u, G z.1 v⟫) (u : Space d) :
    ⟪(Eikonal.field (kinetic G) z).2, u⟫ =
      -((1/2 : ℝ) * ⟪fderiv ℝ G z.1 u z.2, z.2⟫) := by
  have h := d_kinetic hg hs (u,0)
  rw [Eikonal.field_pairing] at h
  simp only [inner_zero_right, zero_sub, zero_add] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Quadratic homogeneity multiplies the velocity by r and the force by r². -/
theorem field_scale (hg : DifferentiableAt ℝ G z.1)
    (hs : ∀ u v, ⟪G z.1 u, v⟫ = ⟪u, G z.1 v⟫) (r : ℝ) :
    Eikonal.field (kinetic G) (scale r z) =
      r • scale r (Eikonal.field (kinetic G) z) := by
  apply Prod.ext
  · rw [velocity (z := scale r z) hg hs]
    change G z.1 (r • z.2) = r • (Eikonal.field (kinetic G) z).1
    rw [velocity hg hs, map_smul]
  · apply ext_inner_right ℝ
    intro w
    change ⟪(Eikonal.field (kinetic G) (scale r z)).2, w⟫ =
      ⟪r • r • (Eikonal.field (kinetic G) z).2, w⟫
    rw [force_pairing (z := scale r z) hg hs, real_inner_smul_left, real_inner_smul_left,
      force_pairing hg hs]
    simp only [scale_apply, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring

theorem field_rest {x : Space d} (hg : DifferentiableAt ℝ G x)
    (hs : ∀ u v, ⟪G x u, v⟫ = ⟪u, G x v⟫) :
    Eikonal.field (kinetic G) (x,0) = 0 := by
  simpa [scale_apply] using field_scale (z := (x,0)) hg hs 0

/-- Infinitesimal change of the canonical one-form along the quadratic
flow is the differential of the kinetic energy. -/
theorem action_derivative {F : Phase d → Phase d} (hF : DifferentiableAt ℝ F z)
    (hH : DifferentiableAt ℝ (kinetic G) z) (hf : F z = Eikonal.field (kinetic G) z)
    (he : ∀ᶠ w in 𝓝 z, ⟪w.2,(F w).1⟫ = 2 * kinetic G w) (v : Phase d) :
    ⟪z.2,(fderiv ℝ F z v).1⟫ + ⟪(F z).2,v.1⟫ = fderiv ℝ (kinetic G) z v := by
  have hp := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).inner ℝ
    (hasFDerivAt_fst.comp z hF.hasFDerivAt)
  have h := DFunLike.congr_fun
    (hp.unique ((hH.hasFDerivAt.const_mul 2).congr_of_eventuallyEq he)) v
  change ⟪z.2,(fderiv ℝ F z v).1⟫ + ⟪v.2,(F z).1⟫ = 2 * fderiv ℝ (kinetic G) z v at h
  have hq := Eikonal.field_pairing (kinetic G) z v
  rw [← hf] at hq
  rw [real_inner_comm (F z).1 v.2] at h
  linarith only [h, hq]

end Kirchhoff.Weights.Domains.Chart.Characteristics
