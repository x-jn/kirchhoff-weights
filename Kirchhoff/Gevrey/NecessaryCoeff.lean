module

public import Kirchhoff.Gevrey.NecessaryDefs

@[expose] public section

/-!
# Time derivatives of the physical stiffness

All identities follow from the smooth equation on the closed spatial interval.
The endpoint accelerations vanish by differentiating the velocity boundary
conditions. Thus Green's identity applied to the acceleration has no boundary
term. Parseval identifies both terms of the resulting second derivative.

The strip differentiations and spatial pairings use Jianuo Xu, PDE/Strip,
PDE/Uniqueness and PDE/Consequences, version
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Set Filter MeasureTheory Real Strip Comparison
open scoped Topology ContDiff

variable {T t : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem smooth_slice {v : ℝ → ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (rect T)) (ht : t ∈ Ico 0 T) :
    ContDiffOn ℝ ∞ (v t) (Icc 0 π) :=
  hv.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨ht, hx⟩)

private theorem acceleration_boundary (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    acceleration u t 0 = 0 ∧ acceleration u t π = 0 := by
  have hd (x : ℝ) (he : ∀ r ∈ Ico 0 T, velocity u r x = 0) : acceleration u t x = 0 := by
    have hd' : HasDerivWithinAt (fun r => velocity u r x) 0 (Ico 0 T) t :=
      (hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_mem he ht
    exact (hd'.mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2))).derivWithin
        (uniqueDiffOn_Ici 0 t ht.1)
  exact ⟨hd _ fun _ hr => (h.velocity_boundary hr).1, hd _ fun _ hr => (h.velocity_boundary hr).2⟩

theorem physical_K (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    (physical T u).K t = pair (dx T (velocity u) t) (dx T (velocity u) t) := by
  have hv : ContDiffOn ℝ 2 (velocity u t) (Icc 0 π) :=
    (smooth_slice (smooth_velocity h.smooth) ht).of_le (by simp)
  change normSq (1 / 2) (velocity u t) = _
  rw [← Dirichlet.strain_eq_normSq hv (h.velocity_boundary ht).1 (h.velocity_boundary ht).2,
    strain_eq_integral_dx_sq (smooth_velocity h.smooth) ht]
  simp only [pair, sq]

theorem physical_V_laplacian (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    (physical T u).V t = ∫ x in Ioo 0 π, laplacian (u t) x ^ 2 := by
  change normSq 1 (u t) = _
  rw [normSq, ← parseval (memLp_laplacian (h.spatial_C2 ht))]
  refine tsum_congr fun n => ?_
  rw [coeff_laplacian (h.spatial_C2 ht) (h.boundary _ ht).1 (h.boundary _ ht).2,
    mode, mul_one, Real.rpow_two]

theorem physical_V (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    (physical T u).V t = pair (dx T (dx T u) t) (dx T (dx T u) t) := by
  rw [physical_V_laplacian h ht, pair]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [laplacian_eq_neg_dx_dx h.smooth ht hx, neg_sq, sq]

private theorem pair_acceleration (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    pair (dx T u t) (dx T (acceleration u) t) =
      -(stiffness T u t) * (physical T u).V t := by
  have ha : ContDiffOn ℝ ∞ (Function.uncurry (acceleration u)) (rect T) :=
    smooth_velocity (smooth_velocity h.smooth)
  have hi := integral_mul_laplacian ((smooth_slice ha ht).of_le (by simp))
    (h.spatial_C2 ht) (acceleration_boundary h ht).1 (acceleration_boundary h ht).2
  calc
    _ = ∫ x in Ioo 0 π, deriv (acceleration u t) x * deriv (u t) x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [(hasDerivAt_space h.smooth ht hx).deriv, (hasDerivAt_space ha ht hx).deriv, mul_comm]
    _ = _ := by
      rw [← hi, physical_V_laplacian h ht, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [acceleration_eq h ht hx, laplacian_eq_neg_dx_dx h.smooth ht hx]
      ring

private theorem stiffness_second (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (stiffness' T u)
      (2 * (physical T u).K t - 2 * stiffness T u t * (physical T u).V t) (Ici 0) t := by
  have hu := continuousOn_dx h.smooth
  have hv := continuousOn_dx (smooth_velocity h.smooth)
  have ha : ContinuousOn (Function.uncurry (dx T (acceleration u))) (rect T) :=
    continuousOn_dx (smooth_velocity (smooth_velocity h.smooth))
  have hp := hasDerivWithinAt_spaceIntegral
    (u := fun r x => dx T u r x * dx T (velocity u) r x)
    (v := fun r x => dx T (velocity u) r x * dx T (velocity u) r x +
      dx T u r x * dx T (acceleration u) r x)
    (hu.fun_mul hv) ((hv.fun_mul hv).fun_add (hu.fun_mul ha))
    (fun _ hr _ hx => (hasDerivWithinAt_dx_time h.smooth hr (Ioo_subset_Icc_self hx)).fun_mul
      (hasDerivWithinAt_dx_time (smooth_velocity h.smooth) hr (Ioo_subset_Icc_self hx))) ht
  have hi := integrableOn_spaceSlice
    (u := fun r x => dx T (velocity u) r x * dx T (velocity u) r x) (hv.fun_mul hv) ht
  have hj := integrableOn_spaceSlice
    (u := fun r x => dx T u r x * dx T (acceleration u) r x) (hu.fun_mul ha) ht
  apply (hp.const_mul 2).congr_deriv
  rw [integral_add hi hj, physical_K h ht]
  change 2 * (pair _ _ + pair (dx T u t) (dx T (acceleration u) t)) = _
  rw [pair_acceleration h ht]
  ring

/-- The coefficient, its first two derivatives and the controlling norm
are obtained directly from the physical equation. -/
theorem physical_coefficient (h : SmoothSolution u T u₀ u₁) : (physical T u).Coefficient T where
  lower t _ := stiffness_ge_one T u t
  dc _ ht := stiffness_hasDeriv h ht
  dz _ ht := stiffness_second h ht
  grad t ht := by
    rw [physical_K h ht]
    have hs := pair_sq_le (continuousOn_spaceSlice (continuousOn_dx h.smooth) ht)
      (continuousOn_spaceSlice (continuousOn_dx (smooth_velocity h.smooth)) ht)
    change stiffness' T u t ^ 2 ≤ 4 * (stiffness T u t - 1) * _
    unfold stiffness' stiffness
    linarith only [hs]
  kn t ht := (physical_K h ht).symm ▸ pair_nonneg _
  vn t ht := (physical_V h ht).symm ▸ pair_nonneg _
  cont := by
    have hv := continuousOn_dx (smooth_velocity h.smooth)
    have hu := continuousOn_dx (smooth_diff h.smooth (0, 1))
    apply ((continuousOn_pair hv hv).fun_add (continuousOn_pair hu hu)).congr
    intro t ht
    rw [M2, physical_K h ht, physical_V h ht]

#print axioms physical_coefficient

end Kirchhoff.Necessary.Flow
