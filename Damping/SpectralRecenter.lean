module

public import Damping.SpectralReconstruction

@[expose] public section

/-!
# Changing the marked point in a spectral cluster

All choices use the same scalar measure of the same projected vector.
Retraction to the frequency interval, followed by the second parameter
curve, gives a continuous transport between the compact balls. On the
actual law it preserves both physical coordinates.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Weights.Cluster

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d e : ι → ℝ}
    (F : Narrow ι U ω γ c r) {β : ℝ} (hβ : β ≤ 1)
    (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
    (he : ∀ i, e i ∈ phaseWindow γ (c i) (r i))

theorem curve_ae (i : ι) :
    ∀ᵐ q ∂F.windows.law (F.curve hβ hd) i, q ∈ range (F.curve hβ hd i) := by
  have hc := (F.curve hβ hd i).continuous
  apply (ae_map_iff hc.measurable.aemeasurable
    (isCompact_range hc).isClosed.measurableSet).mpr
  exact Eventually.of_forall fun x => mem_range_self x

/-- The exceptional set is independent of the choice of the comparison point. -/
theorem simultaneous_ae (i : ι) :
    ∀ᵐ q ∂F.windows.law (F.curve hβ hd) i,
      q.val.1 ∈ phaseWindow γ (c i) (r i) ∧
      q.val.2 = 2 * Real.sqrt β * γ q.val.1 ∧
      ∀ y ∈ phaseWindow γ (c i) (r i),
        |q.val.1 - y| ≤ Real.exp (-(r i ^ 2)) ∧
        |γ q.val.1 - γ y| ≤ Real.exp (-(r i ^ 2)) ∧
        ‖q.val - spectralParam β γ y‖ ≤ radius (r i) := by
  filter_upwards [F.curve_ae hβ hd i] with q hq
  obtain ⟨x,rfl⟩ := hq
  refine ⟨x.property,rfl,fun y hy => ?_⟩
  have h := (phaseWindow_bounds F.regular (F.high i)).2.2 x.val x.property y hy
  exact ⟨h.1,h.2,mem_interval_iff.mp (phaseWindow_close F.regular (F.high i) hβ hy x.property)⟩

def recenter (d : ι → ℝ) (i : ι) :
    C(Balls β γ d r i, Balls β γ e r i) :=
  (F.curve hβ he i).comp
    ⟨fun q => projIcc (F.windows.lo i) (F.windows.hi i) (F.windows.ordered i) q.val.1,
      continuous_projIcc.comp continuous_subtypeVal.fst⟩

theorem recenter_curve (i : ι) (x : ↥(F.windows.cell i)) :
    F.recenter hβ he d i (F.curve hβ hd i x) = F.curve hβ he i x := by
  change F.curve hβ he i (projIcc _ _ (F.windows.ordered i) x.val) = _
  rw [projIcc_of_mem _ x.property]

theorem recenter_ae (i : ι) :
    ∀ᵐ q ∂F.windows.law (F.curve hβ hd) i, (F.recenter hβ he d i q).val = q.val := by
  filter_upwards [F.curve_ae hβ hd i] with q hq
  obtain ⟨x,rfl⟩ := hq
  rw [F.recenter_curve hβ hd he]
  rfl

theorem law_recenter (i : ι) :
    (F.windows.law (F.curve hβ hd) i).map (F.recenter hβ he d i) =
      F.windows.law (F.curve hβ he) i := by
  unfold Windows.law curveMeasure
  rw [Measure.map_map (F.recenter hβ he d i).continuous.measurable
    (F.curve hβ hd i).continuous.measurable]
  exact congrArg (fun g => Measure.map g (packetMeasure U ω (F.g i) (F.windows.ordered i)))
    (funext (F.recenter_curve hβ hd he i))

theorem law_val_eq (i : ι) :
    (F.windows.law (F.curve hβ hd) i).map Subtype.val =
      (F.windows.law (F.curve hβ he) i).map Subtype.val := by
  unfold Windows.law curveMeasure
  rw [Measure.map_map measurable_subtypeVal (F.curve hβ hd i).continuous.measurable,
    Measure.map_map measurable_subtypeVal (F.curve hβ he i).continuous.measurable]
  rfl

theorem integral_recenter (i : ι) (f : C(Balls β γ e r i, ℝ)) :
    (∫ q, f (F.recenter hβ he d i q) ∂F.windows.law (F.curve hβ hd) i) =
      ∫ q, f q ∂F.windows.law (F.curve hβ he) i := by
  rw [← F.law_recenter hβ hd he,
    integral_map_of_stronglyMeasurable (F.recenter hβ he d i).continuous.measurable
      f.continuous.stronglyMeasurable]

theorem piece_recenter (i : ι) (f : C(Balls β γ e r i, ℝ)) :
    curveCLM U ω F.meas (F.g i) (F.windows.ordered i) (F.curve hβ hd i)
      (f.comp (F.recenter hβ he d i)) =
    curveCLM U ω F.meas (F.g i) (F.windows.ordered i) (F.curve hβ he i) f := by
  rw [curveCLM_apply,curveCLM_apply]
  congr 1
  ext x
  exact congrArg f (F.recenter_curve hβ hd he i x)

end Damping.Clusters.Narrow
