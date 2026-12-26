module

public import Damping.LocalLinear
public import Damping.ModalContinuation
public import Damping.ModalVariation

@[expose] public section

/-!
# Applying the modal estimates to a Kirchhoff trajectory

The scalar path S has a continuous derivative on a compact interval.
Only the restriction of m to the image of S has a prescribed Lipschitz
constant. Thus the estimates can be applied on an energy sublevel set.
-/

noncomputable section
open Set
open scoped NNReal

namespace Damping.Modal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b μ ω γ G κ : ℝ} {S S' m : ℝ → ℝ} {u v : ℝ → E} {u₀ v₀ : E} {K : ℝ≥0}

private theorem right_ode
    (hode : Local.IsModal (Icc a b) a ω γ (fun t => m (S t)) u₀ v₀ u v)
    (t : ℝ) (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun s => ω • u s) (ω • v t) (Ici t) t ∧
      HasDerivWithinAt v ((-(ω * m (S t))) • (ω • u t) - (2 * γ) • v t) (Ici t) t :=
  ⟨(Local.right_deriv (hode.du t (Ico_subset_Icc_self ht)) ht).const_smul ω,
    Local.right_deriv (hode.dv t (Ico_subset_Icc_self ht)) ht⟩

variable (hab : a ≤ b) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hm : LipschitzOnWith K m (S '' Icc a b))
    (hcμ : ∀ t ∈ Icc a b, μ ≤ m (S t))
    (hS' : ContinuousOn S' (Icc a b))
    (hSd : ∀ t ∈ Icc a b, HasDerivWithinAt S (S' t) (Icc a b) t)
    (hode : Local.IsModal (Icc a b) a ω γ (fun t => m (S t)) u₀ v₀ u v)

include hab hμ hγ hm hcμ hS' hSd hode

/-- The continuation estimate for all frequencies, in particular ω=0. -/
theorem energy_kirchhoff :
    energy (m (S b)) (ω • u b) (v b) ≤ energy (m (S a)) (ω • u₀) v₀ *
      Real.exp (variation K a S' b / μ) := by
  have hS := HasDerivWithinAt.continuousOn hSd
  have hc : ContinuousOn (fun t => m (S t)) (Icc a b) :=
    hm.continuousOn.comp hS (mapsTo_image _ _)
  have hx : ContinuousOn (fun t => ω • u t) (Icc a b) :=
    continuousOn_const.smul (HasDerivWithinAt.continuousOn hode.du)
  have hv := HasDerivWithinAt.continuousOn hode.dv
  have hy := continuousOn_variation (K : ℝ) hab hS'
  have hy' := fun t (ht : t ∈ Ico a b) => hasDerivWithinAt_variation (K : ℝ) hS' ht
  have hcy := increment_le_variation hS hS'
    (fun t ht => Local.right_deriv (hSd t (Ico_subset_Icc_self ht)) ht) hm
  have hE := energy_by_variation hab hμ hγ hc hcμ hy hy'
    (fun t _ => mul_nonneg K.coe_nonneg (abs_nonneg (S' t))) hcy hx hv (right_ode hode)
  simpa only [hode.initialU, hode.initialV, variation_initial, sub_zero] using hE

/-- The exact exponential estimate of §2 for all positive frequencies controlled by G. -/
theorem one_frequency_kirchhoff (hω : 0 < ω) (hG : γ / ω ≤ G)
    (hκ : 0 ≤ κ) (hsmall : κ * G ≤ Real.sqrt μ / 2)
    (hdamp : κ * (3 + 4 * G ^ 2 / μ) ≤ 4) :
    energy (m (S b)) (ω • u b) (v b) ≤ 3 * energy (m (S a)) (ω • u₀) v₀ *
      Real.exp (2 / μ * variation K a S' b - 2 * κ / 3 * γ * (b - a)) := by
  have hS := HasDerivWithinAt.continuousOn hSd
  have hc : ContinuousOn (fun t => m (S t)) (Icc a b) :=
    hm.continuousOn.comp hS (mapsTo_image _ _)
  have hx : ContinuousOn (fun t => ω • u t) (Icc a b) :=
    continuousOn_const.smul (HasDerivWithinAt.continuousOn hode.du)
  have hv := HasDerivWithinAt.continuousOn hode.dv
  have hy := continuousOn_variation (K : ℝ) hab hS'
  have hy' := fun t (ht : t ∈ Ico a b) => hasDerivWithinAt_variation (K : ℝ) hS' ht
  have hcy := increment_le_variation hS hS'
    (fun t ht => Local.right_deriv (hSd t (Ico_subset_Icc_self ht)) ht) hm
  have hE := one_frequency hab hμ hω hγ hG hκ hsmall hdamp hc hcμ hy hy'
    (fun t _ => mul_nonneg K.coe_nonneg (abs_nonneg (S' t))) hcy hx hv (right_ode hode)
  simpa only [hode.initialU, hode.initialV, variation_initial, sub_zero] using hE

end Damping.Modal
