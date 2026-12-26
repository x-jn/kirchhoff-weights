module

public import Damping.EnergyLifetime
public import Damping.ModalDecay

@[expose] public section

/-!
# High-frequency dissipation in both physical coordinates

The velocity part of the energy identity does not by itself estimate
the displacement loss. We use the integrated cross-term estimate and
coercivity to control both components over the whole forward lifetime.
-/

noncomputable section

open Set MeasureTheory Filter

namespace Damping.Modal

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
    {J : Set ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {G μ a : ℝ}

/-- Dissipation in displacement-frequency and velocity coordinates. -/
def graphLoss (ν : Measure Y) (ω g : Y → ℝ) (u v : Y → E) : ℝ :=
  ∫ y in {y | 1 ≤ ω y}, g y * (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2) ∂ν

private theorem integrable_loss {p q : Y → E}
    (hd : Local.InDomain ν ω p q) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hgG : ∀ y, g y ≤ G * (1 + ω y)) :
    IntegrableOn (fun y => g y * (‖ω y • p y‖ ^ 2 + ‖q y‖ ^ 2)) {y | 1 ≤ ω y} ν := by
  have h := (Energy.integrable_genergy hd hmω hg hmg hgG 1).integrableOn
    (s := {y | 1 ≤ ω y})
  simpa only [energy, one_mul, add_comm] using h

private theorem continuous_loss (hs : Local.IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hG : 0 ≤ G)
    (hgG : ∀ y, g y ≤ G * (1 + ω y)) :
    ContinuousOn (fun t => graphLoss ν ω g (u t) (v t)) J := by
  let S := {y | 1 ≤ ω y}
  let w := S.indicator g
  have hS : MeasurableSet S := hmω measurableSet_Ici
  have hmw : Measurable w := hmg.indicator hS
  have hw : ∀ y, 0 ≤ w y := Set.indicator_nonneg fun y _ => hg y
  have hwG (y : Y) : w y ≤ G * (1 + ω y) := by
    by_cases h : y ∈ S
    · exact (indicator_of_mem h g).le.trans (hgG y)
    · rw [show w y = 0 from indicator_of_notMem h g]
      exact (hg y).trans (hgG y)
  have hwabs (y : Y) : |w y| ≤ G * (1 + ω y) := by
    rw [abs_of_nonneg (hw y)]
    exact hwG y
  have hx := hs.continuousOn_weighted_xsq hω hmω hmw hG hwabs
  have hv := hs.continuousOn_weighted_vsq hω hmω hmw hG hwabs
  refine (hx.add hv).congr ?_
  intro t ht
  have hd := hs.domain t ht
  change (∫ y in S, g y * (‖ω y • u t y‖ ^ 2 + ‖v t y‖ ^ 2) ∂ν) =
    (∫ y, w y * ‖ω y • u t y‖ ^ 2 ∂ν) + ∫ y, w y * ‖v t y‖ ^ 2 ∂ν
  rw [← integral_indicator hS,
    ← integral_add (Energy.integrable_gxsq hd hmω hw hmw hwG)
      (Energy.integrable_gvsq hd hw hmw hwG)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases h : y ∈ S <;> simp [w, h, mul_add]

private theorem graphLoss_le {p q : Y → E} {c : ℝ}
    (hd : Local.InDomain ν ω p q) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hμ : 0 < μ) (hc : μ ≤ c) :
    graphLoss ν ω g p q ≤ (1 + 1 / μ) * Energy.dissipation ν ω g c p q := by
  unfold graphLoss Energy.dissipation
  rw [← integral_const_mul]
  refine integral_mono (integrable_loss hd hmω hg hmg hgG)
    (Integrable.const_mul (Energy.integrable_genergy hd hmω hg hmg hgG c).integrableOn (1 + 1 / μ)) ?_
  intro y
  change g y * (‖ω y • p y‖ ^ 2 + ‖q y‖ ^ 2) ≤
    (1 + 1 / μ) * (g y * energy c (ω y • p y) (q y))
  rw [mul_left_comm (1 + 1 / μ)]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_energy hμ hc _ _) (hg y)

/-- The two dissipative terms have an integrable sum, with an explicit
bound independent of the length of the interval. -/
theorem graph_dissipation (hs : Local.IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hm : ContinuousOn m (Ici 0)) (hμ : 0 < μ) (hμm : ∀ s ≥ 0, μ ≤ m s) :
    let A := Energy.total ν ω m u₀ v₀
    (∀ t ∈ J, IntegrableOn (fun y => g y * (‖ω y • u t y‖ ^ 2 + ‖v t y‖ ^ 2))
      {y | 1 ≤ ω y} ν) ∧
    IntegrableOn (fun t => graphLoss ν ω g (u t) (v t)) (J ∩ Ici a) ∧
    (∫ t in J ∩ Ici a, graphLoss ν ω g (u t) (v t)) ≤
      (1 + 1 / μ) * ((3 + 4 * (2 * G) ^ 2 / μ) * (A / 4) +
        4 * (2 * G * (A + A / μ))) := by
  intro A
  let D := fun t => Energy.dissipation ν ω g (m (Local.strain ν ω (u t))) (u t) (v t)
  let L := fun t => graphLoss ν ω g (u t) (v t)
  have hpos (t : ℝ) : 0 ≤ L t :=
    integral_nonneg fun y => mul_nonneg (hg y) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmeas : MeasurableSet (J ∩ Ici a) := hJ.measurableSet.inter measurableSet_Ici
  have hL : ContinuousOn L (J ∩ Ici a) := (continuous_loss hs hω hmω hg hmg hG hgG).mono
    inter_subset_left
  have hle : ∀ᵐ t ∂volume.restrict (J ∩ Ici a), L t ≤ (1 + 1 / μ) * D t :=
    ae_restrict_of_forall_mem hmeas fun t ht =>
      graphLoss_le (hs.domain t ht.1) hmω hg hmg hgG hμ
        (hμm _ (Energy.strain_nonneg ν ω (u t)))
  obtain ⟨hDi, hDb⟩ := Energy.lifetime_dissipation hs hJ hω hmω hg hmg hG hgG hm hμ hμm
  have hi : IntegrableOn L (J ∩ Ici a) :=
    (Integrable.const_mul hDi (1 + 1 / μ)).mono_nonneg
      (hL.aestronglyMeasurable hmeas) (Eventually.of_forall hpos) hle
  have h := integral_mono_ae hi (Integrable.const_mul hDi (1 + 1 / μ)) hle
  rw [integral_const_mul] at h
  exact ⟨fun t ht => integrable_loss (hs.domain t ht) hmω hg hmg hgG,
    hi, h.trans (mul_le_mul_of_nonneg_left hDb (by positivity))⟩

end Damping.Modal
