module

public import Damping.SpectralMultiplier

@[expose] public section

/-!
# Strong acceleration of the full spectral sum

For the linear equation at a fixed time-dependent coefficient we
differentiate both Hilbert curves. The force is continuous because
the stiffness-weighted displacement and the damping-weighted velocity
are themselves uniformly summable packet families on compact times.
-/

noncomputable section
namespace Damping.Clusters.Windows
open MeasureTheory Set Filter

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} (S : Windows ι U ω)
  {J : Set ℝ} {γ c : ℝ → ℝ}

def force (hγ : RegularDamping γ) (a : ℝ) (f v : S.Profile) : H :=
  (-a) • S.powerTotal 1 f - (2 : ℝ) • S.total (S.scale (S.damp hγ) v)

variable {S} {u v : ℝ → S.Profile}

private theorem strong_of_coords {P Q : ℝ → H} {f g : ℝ → Y → ℝ}
    (hJ : J.OrdConnected) (hp : ∀ t ∈ J, ⇑(U (P t)) =ᵐ[ν] f t)
    (hq : ∀ t ∈ J, ⇑(U (Q t)) =ᵐ[ν] g t) (hQ : ContinuousOn Q J)
    (hd : ∀ᵐ y ∂ν, ∀ t ∈ J, HasDerivWithinAt (fun r => f r y) (g t y) J t)
    (hc : ∀ᵐ y ∂ν, ContinuousOn (fun t => g t y) J) (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt P (Q t) J t := by
  have h := Local.Lift.hasDerivWithinAt_L2 (U := fun t => U (P t)) (V := fun t => U (Q t))
    hJ hp hq (U.continuous.comp_continuousOn hQ) hd hc t ht
  have he : HasDerivWithinAt (fun s => U.symm (U (P s))) (U.symm (U (Q t))) J t :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h
  simpa only [U.symm_apply_apply] using he

variable [CompleteSpace H] [Countable ι]

theorem force_coord (hγ : RegularDamping γ) (hu : S.Rapid J u) (hv : S.Rapid J v)
    (a : ℝ) {t : ℝ} (ht : t ∈ J) :
    ⇑(U (S.force hγ a (u t) (v t))) =ᵐ[ν] fun y =>
      (-(ω y * a)) • (ω y • S.coord (u t) y) -
        (2 * γ (ω y)) • S.coord (v t) y := by
  have hu' := hu.coord_power zero_le_one ht
  have hv' := S.coe_total ((hv.damped hγ).summable ht)
  have hd := S.coord_scale (p := γ) (w := S.damp hγ) (fun _ _ => rfl) (v t)
  let A := U (S.powerTotal 1 (u t))
  let D := U (S.total (S.scale (S.damp hγ) (v t)))
  rw [force, map_sub, map_smul, map_smul]
  filter_upwards [Lp.coeFn_sub ((-a) • A) ((2 : ℝ) • D), Lp.coeFn_smul (-a) A,
    Lp.coeFn_smul (2 : ℝ) D, hu', hv'] with y hy h1 h2 h3 h4
  dsimp only [A,D] at hy h1 h2
  rw [hy, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, h3, h4, hd]
  simp only [Local.Graph.factor, mul_one, Real.rpow_two, smul_eq_mul]
  ring

theorem Solves.displacement_deriv (h : S.Solves J γ c u v) (hJ : J.OrdConnected)
    (hu : S.Rapid J u) (hv : S.Rapid J v) (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt (fun r => S.total (u r)) (S.total (v t)) J t := by
  refine strong_of_coords (U := U) (f := fun r => S.coord (u r))
    (g := fun r => S.coord (v r)) (Q := fun r => S.total (v r)) hJ
    (fun _ hr => S.coe_total (hu.summable hr)) (fun _ hr => S.coe_total (hv.summable hr))
    hv.continuous ?_ ?_ t ht
  · exact (h.modes (show EqOn c c J from fun _ _ => rfl)).mono fun _ hy => hy.du
  · exact (h.modes (show EqOn c c J from fun _ _ => rfl)).mono fun _ hy => HasDerivWithinAt.continuousOn hy.dv

theorem Solves.velocity_deriv (h : S.Solves J γ c u v) (hJ : J.OrdConnected)
    (hγ : RegularDamping γ) (hc : ContinuousOn c J) (hu : S.Rapid J u) (hv : S.Rapid J v)
    (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt (fun r => S.total (v r)) (S.force hγ (c t) (u t) (v t)) J t := by
  have hf : ContinuousOn (fun r => S.force hγ (c r) (u r) (v r)) J :=
    (hc.neg.smul (hu.power_continuous zero_le_one)).sub
      (continuousOn_const.smul (hv.damped hγ).continuous)
  refine strong_of_coords (U := U) (f := fun r => S.coord (v r))
    (g := fun r y => (-(ω y * c r)) • (ω y • S.coord (u r) y) -
      (2 * γ (ω y)) • S.coord (v r) y)
    (Q := fun r => S.force hγ (c r) (u r) (v r)) hJ
    (fun _ hr => S.coe_total (hv.summable hr)) (fun r hr => force_coord hγ hu hv (c r) hr)
    hf ?_ ?_ t ht
  · exact (h.modes (show EqOn c c J from fun _ _ => rfl)).mono fun _ hy => hy.dv
  · filter_upwards [h.modes (show EqOn c c J from fun _ _ => rfl)] with y hy
    have hx := HasDerivWithinAt.continuousOn hy.du
    have hz := HasDerivWithinAt.continuousOn hy.dv
    exact ((hc.const_mul (ω y)).neg.smul (hx.const_smul (ω y))).sub
      (hz.const_smul (2 * γ (ω y)))

end Damping.Clusters.Windows
