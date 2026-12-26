module

public import Weights.ChartRadialFlow

/-!
# Energy conservation and first variation

Differentiating the conserved energy with respect to both initial
coordinates identifies the derivative of the action, including the
contribution from a moving initial point.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights.Domains.Chart.Characteristics

variable {d : ℕ}

namespace Spray

variable {G : Space d → Space d →L[ℝ] Space d} {a : Space d} (S : Spray G a)

theorem energy :
    ∀ᶠ z in 𝓝 (a,(0 : Space d)), ∀ t ∈ Ioo (-2 : ℝ) 2,
      kinetic G (S.Φ (z,t)) = kinetic G z := by
  filter_upwards [S.tube_path S.near] with z hz
  let H : ℝ → ℝ := fun s => kinetic G (S.Φ (z,s))
  have hd (s : ℝ) (hs : s ∈ Ioo (-2:ℝ) 2) : HasDerivAt H 0 s := by
    have h := hz _ (Ioo_subset_Icc_self hs)
    have hzero : fderiv ℝ (kinetic G) (S.Φ (z,s)) (S.F (S.Φ (z,s))) = 0 := by
      rw [Eikonal.field_pairing, ← h.field_eq, real_inner_comm, sub_self]
    exact (h.diff.hasFDerivAt.comp_hasDerivAt s (S.ode z s)).congr_deriv hzero
  intro t ht
  have he : H t = H 0 := isOpen_Ioo.is_const_of_deriv_eq_zero
    isPreconnected_Ioo (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun {_} hs => (hd _ hs).deriv) ht (by constructor <;> norm_num)
  simpa only [H, S.initial] using he

theorem first_variation :
    ∀ᶠ z in 𝓝 (a,(0 : Space d)), ∀ v : Phase d,
      ⟪S.P z, fderiv ℝ S.X z v⟫ - ⟪z.2,v.1⟫ = fderiv ℝ (kinetic G) z v := by
  have he : ∀ᶠ z in 𝓝 (a,(0 : Space d)), ⟪z.2,(S.F z).1⟫ = 2 * kinetic G z :=
    S.near.mono fun _ h => h.euler
  filter_upwards [S.near, S.tube_path S.near, S.tube_path (eventually_eventually_nhds.mpr he),
    eventually_eventually_nhds.mpr S.energy] with z hz hpath heuler henergy
  intro v
  let V : ℝ → Phase d := fun s => fderiv ℝ (fun y => S.Φ (y,s)) z v
  let b := fderiv ℝ (kinetic G) z v
  let q : ℝ → ℝ := fun s => ⟪(S.Φ (z,s)).2,(V s).1⟫ - s*b
  have hsmooth (s : ℝ) : ContDiff ℝ ∞ (fun y => S.Φ (y,s)) :=
    S.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hd (s : ℝ) (hs : s ∈ Ioo (-2:ℝ) 2) : HasDerivAt q 0 s := by
    have h := hpath s (Ioo_subset_Icc_self hs)
    have hp := action_derivative (S.smooth_F.differentiable (by simp) _) h.diff h.field_eq
      (heuler s (Ioo_subset_Icc_self hs)) (V s)
    have hcomp := h.diff.hasFDerivAt.comp z
      ((hsmooth s).differentiable (by simp) z).hasFDerivAt
    have heq : (kinetic G ∘ fun y => S.Φ (y,s)) =ᶠ[𝓝 z] kinetic G :=
      henergy.mono fun _ hu => hu s hs
    have hvar : fderiv ℝ (kinetic G) (S.Φ (z,s)) (V s) = b :=
      DFunLike.congr_fun (hcomp.unique (hz.diff.hasFDerivAt.congr_of_eventuallyEq heq)) v
    have hv : HasDerivAt V (fderiv ℝ S.F (S.Φ (z,s)) (V s)) s :=
      SmoothFlow.hasDerivAt_variation_of_contDiffAt (G := S.Φ) (F := S.F)
        (S.smooth.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
        (S.smooth_F.differentiable (by simp) _) (Eventually.of_forall fun y => S.ode y s) v
    have hpair := ((hasFDerivAt_snd (𝕜 := ℝ) (p := S.Φ (z,s))).comp_hasDerivAt s
      (S.ode z s)).inner ℝ ((hasFDerivAt_fst (𝕜 := ℝ) (p := V s)).comp_hasDerivAt s hv)
    have hpair' : HasDerivAt (fun t => ⟪(S.Φ (z,t)).2,(V t).1⟫) b s :=
      hpair.congr_deriv (hp.trans hvar)
    have hq := hpair'.sub ((hasDerivAt_id' s).mul_const b)
    rw [one_mul, sub_self] at hq
    exact hq
  have hconst : q 1 = q 0 := isOpen_Ioo.is_const_of_deriv_eq_zero
    isPreconnected_Ioo (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun {_} hs => (hd _ hs).deriv) (by constructor <;> norm_num) (by constructor <;> norm_num)
  have hinit : V 0 = v := by
    simp only [V, S.initial]
    exact DFunLike.congr_fun (hasFDerivAt_id (𝕜 := ℝ) z).fderiv v
  have hend : fderiv ℝ S.X z v = (V 1).1 :=
    DFunLike.congr_fun ((hsmooth 1).differentiable (by simp) z).hasFDerivAt.fst.fderiv v
  simp only [q, hinit, S.initial, one_mul, zero_mul, sub_zero] at hconst
  rw [hend]
  change ⟪(S.Φ (z,1)).2,(V 1).1⟫ - ⟪z.2,v.1⟫ = b
  linarith only [hconst]

end Spray

end Kirchhoff.Weights.Domains.Chart.Characteristics
