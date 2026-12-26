module

public import Damping.EnergyStrong
public import Damping.GlobalGraphLift

@[expose] public section

/-!
# The energy law of the Hilbert-space evolution

In the representation of the operator, X and W are its frequency applied
to the displacement and the square root of the damping applied to the
velocity. They are actual continuous curves in H. The statements apply
to the whole forward part of any solution interval.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [MeasurableSpace Y] {ν : Measure Y}
  {A : H →ₗ.[𝕜] H} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω g : Y → ℝ}
  {m : ℝ → ℝ} {p q : H} {P Q : ℝ → H} {J : Set ℝ} {G μ : ℝ}

/-- The first variation on the actual spectral coordinates. The rate
is continuous even if the Borel damping jumps at a frequency. -/
theorem Evolution.strain_derivative
    (hs : Evolution U ω g m J p q P Q) (hA : Represents A U ω)
    (hJ : J.OrdConnected) {X : ℝ → H} (hX : ∀ t ∈ J, Multiplies U ω (P t) (X t)) :
    ContinuousOn (fun t => Local.strainRate ν ω (U (P t)) (U (Q t))) J ∧
    ∀ t ∈ J, HasDerivWithinAt (fun r => ‖X r‖ ^ 2)
      (Local.strainRate ν ω (U (P t)) (U (Q t))) J t := by
  obtain ⟨u, v, h, huv⟩ := hs.modal
  have hS (t : ℝ) (ht : t ∈ J) : ‖X t‖ ^ 2 = Local.strain ν ω (u t) := by
    refine Energy.norm_sq_represented U.norm_map (p := fun y => ω y • u t y) ?_
    filter_upwards [hX t ht, (huv t ht).1] with y hy hu
    exact hy.trans (congrArg (fun z : 𝕜 => ω y • z) hu)
  have hR (t : ℝ) (ht : t ∈ J) : Local.strainRate ν ω (U (P t)) (U (Q t)) =
      Local.strainRate ν ω (u t) (v t) := by
    unfold Local.strainRate
    apply integral_congr_ae
    filter_upwards [(huv t ht).1, (huv t ht).2] with y hu hv
    rw [hu, hv]
  refine ⟨(h.continuousOn_strainRate hA.2.1 hA.1).congr hR, ?_⟩
  intro t ht
  rw [hR t ht]
  exact (h.hasDerivWithinAt_strain hJ hA.2.1 hA.1 ht).congr_of_mem hS ht

/-- At zero damping the scalar energy is constant throughout the
interval. The conservation law itself requires no coercivity. -/
theorem Evolution.conserved
    (hs : Evolution U ω (fun _ => 0) m J p q P Q) (hA : Represents A U ω)
    (hJ : J.OrdConnected) (hm : ContinuousOn m (Ici 0)) :
    ∃ X : ℝ → H, ContinuousOn X J ∧
      (∀ t ∈ J, Multiplies U ω (P t) (X t)) ∧
      ∀ t ∈ J, ‖Q t‖ ^ 2 + Energy.potential m (‖X t‖ ^ 2) =
        ‖q‖ ^ 2 + Energy.potential m (‖X 0‖ ^ 2) := by
  obtain ⟨u, v, h, huv⟩ := hs.modal
  have hV : ∀ t ∈ J, ⇑(U (Q t)) =ᵐ[ν] v t := fun t ht => (huv t ht).2
  obtain ⟨X, _, hX, _, h0, _⟩ := Energy.represented_balance h hJ
    hA.2.1 hA.1 (fun _ => le_rfl) measurable_const (G := 0) le_rfl (fun _ => by simp)
    hm U U.surjective U.norm_map Q hV
  rw [hs.initial.2] at h0
  refine ⟨X, Energy.continuousOn_strain_field h hA.2.1 hA.1 U.isometry hX, ?_, ?_⟩
  · intro t ht
    filter_upwards [hX t ht, (huv t ht).1] with y hy hu
    exact hy.trans (congrArg (fun z : 𝕜 => ω y • z) hu.symm)
  · intro t ht
    rw [h0, Energy.norm_sq_represented U.norm_map (hV t ht),
      Energy.norm_sq_represented U.norm_map (hX t ht)]
    exact Energy.conserved h hJ hA.2.1 hA.1 hm ht

/-- Specialization to the affine modulus used in the undamped cascade. -/
theorem Evolution.affine_conserved {β : ℝ}
    (hs : Evolution U ω (fun _ => 0) (fun s => β + s) J p q P Q) (hA : Represents A U ω)
    (hJ : J.OrdConnected) :
    ∃ X : ℝ → H, ContinuousOn X J ∧
      (∀ t ∈ J, Multiplies U ω (P t) (X t)) ∧
      ∀ t ∈ J, ‖Q t‖ ^ 2 + (β * ‖X t‖ ^ 2 + ‖X t‖ ^ 4 / 2) =
        ‖q‖ ^ 2 + (β * ‖X 0‖ ^ 2 + ‖X 0‖ ^ 4 / 2) := by
  obtain ⟨X, hc, hX, he⟩ := hs.conserved hA hJ (continuous_const.add continuous_id).continuousOn
  refine ⟨X, hc, hX, fun t ht => ?_⟩
  simpa only [Energy.potential_affine, ← pow_mul, show 2 * 2 = (4 : ℕ) by rfl] using he t ht

variable (hs : Evolution U ω g m J p q P Q) (hA : Represents A U ω)
  (hJ : J.OrdConnected) (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
  (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
  (hm : ContinuousOn m (Ici 0)) (hμ : 0 < μ) (hμm : ∀ S ≥ 0, μ ≤ m S)

include hs hA hJ hg hmg hG hgG hm hμ hμm

/-- Energy identity, separately stated with the norms in H. The terminal
energy limit uses no extension or convergence assumption on P and Q. -/
theorem Evolution.energy :
    ∃ X W : ℝ → H,
      ContinuousOn X J ∧ ContinuousOn W J ∧
      (∀ t ∈ J, Multiplies U ω (P t) (X t) ∧
        Multiplies U (fun y => Real.sqrt (g y)) (Q t) (W t)) ∧
      let F := fun t => ‖Q t‖ ^ 2 + Energy.potential m (‖X t‖ ^ 2)
      (∀ t ∈ J, HasDerivWithinAt F (-4 * ‖W t‖ ^ 2) J t) ∧
      (∀ s ∈ J, ∀ t ∈ J, s ≤ t → IntervalIntegrable (fun r => ‖W r‖ ^ 2) volume s t ∧
        F t + 4 * (∫ r in s..t, ‖W r‖ ^ 2) = F s) ∧
      MemLp W 2 (volume.restrict (J ∩ Ici 0)) ∧
      4 * (∫ r in J ∩ Ici 0, ‖W r‖ ^ 2) ≤ F 0 ∧
      Tendsto (fun t : ↥(J ∩ Ici 0) => F t) atTop
        (𝓝 (F 0 - 4 * (∫ r in J ∩ Ici 0, ‖W r‖ ^ 2))) := by
  obtain ⟨u, v, h, huv⟩ := hs.modal
  have hV : ∀ t ∈ J, ⇑(U (Q t)) =ᵐ[ν] v t := fun t ht => (huv t ht).2
  obtain ⟨X, W, hX, hW, h0, _, hd, hb⟩ := Energy.represented_balance h hJ
    hA.2.1 hA.1 hg hmg hG hgG hm U U.surjective U.norm_map Q hV
  have hcX := Energy.continuousOn_strain_field h hA.2.1 hA.1 U.isometry hX
  have hcW := Energy.continuousOn_sqrt_loss h hA.2.1 hA.1 hg hmg hG hgG U.isometry hW
  obtain ⟨hi, hl, ht⟩ := Energy.represented_lifetime h hJ hA.2.1 hA.1 hg hmg hG hgG hm
    hμ hμm U.isometry U.norm_map hV hX hW
  rw [← h0] at hl ht
  refine ⟨X, W, hcX, hcW, ?_, hd, hb, hi, hl, ht⟩
  intro t ht
  constructor
  · filter_upwards [hX t ht, (huv t ht).1] with y hy hu
    exact hy.trans (congrArg (fun z : 𝕜 => ω y • z) hu.symm)
  · filter_upwards [hW t ht, hV t ht] with y hy hv
    exact hy.trans (congrArg (fun z : 𝕜 => Real.sqrt (g y) • z) hv.symm)

/-- The weighted high-frequency estimate on actual spectral coordinates
of the Hilbert-space path. It includes the displacement contribution.
Changing the representatives separately at each time does not alter the
inner integral. -/
theorem Evolution.dissipation :
    let B := Energy.total ν ω m (U p) (U q)
    let D := fun t => Energy.dissipation ν ω g
      (m (Local.strain ν ω (U (P t)))) (U (P t)) (U (Q t))
    IntegrableOn D (J ∩ Ici 0) ∧
      (∫ r in J ∩ Ici 0, D r) ≤ (3 + 4 * (2 * G) ^ 2 / μ) * (B / 4) +
        4 * (2 * G * (B + B / μ)) := by
  obtain ⟨u, v, h, huv⟩ := hs.modal
  obtain ⟨hi, hb⟩ := Energy.lifetime_dissipation h hJ hA.2.1 hA.1 hg hmg hG hgG hm hμ hμm
  intro B D
  have he : (fun t => Energy.dissipation ν ω g (m (Local.strain ν ω (u t))) (u t) (v t))
      =ᵐ[volume.restrict (J ∩ Ici 0)] D := by
    refine ae_restrict_of_forall_mem (hJ.measurableSet.inter measurableSet_Ici) ?_
    intro t ht
    obtain ⟨hu, hv⟩ := huv t ht.1
    have hS : Local.strain ν ω (u t) = Local.strain ν ω (U (P t)) := by
      apply integral_congr_ae
      filter_upwards [hu] with y hy
      exact congrArg (fun z : 𝕜 => ‖ω y • z‖ ^ 2) hy.symm
    simp only [D, Energy.dissipation, hS]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hu, ae_restrict_of_ae hv] with y hy hz
    exact congrArg₂ (fun x z : 𝕜 => g y * Modal.energy
      (m (Local.strain ν ω (U (P t)))) (ω y • x) z) hy.symm hz.symm
  exact ⟨Integrable.congr hi he, (integral_congr_ae he).symm.le.trans hb⟩

end Damping.Spectral
