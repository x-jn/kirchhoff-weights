module

public import Damping.SpectralWindows
public import Damping.SpectralCurve
public import Weights.ClusterNarrow
public import Weights.ClusterOscillator

@[expose] public section

/-!
# Narrow windows and the frequency-damping parameter

The curve in the two-dimensional parameter space uses the frequency of
the operator and twice the rescaled damping. Its reference point may be
chosen anywhere in the spectral window. The probability measure used by
the cluster construction is the distribution on this curve.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Filter Set Kirchhoff.Weights Kirchhoff.Weights.Cluster

variable {γ : ℝ → ℝ} {c r β t : ℝ}

/-- A frequency interval with both diameters bounded by exp(-r²). -/
abbrev phaseWindow (γ : ℝ → ℝ) (c r : ℝ) :=
  Icc (c - Real.exp (-(r^2)) / (2 * (1 + γ 1))) (c + Real.exp (-(r^2)) / (2 * (1 + γ 1)))

theorem phaseWindow_bounds (hγ : RegularDamping γ) (hc : 2 ≤ c) :
    c ∈ phaseWindow γ c r ∧ phaseWindow γ c r ⊆ Ici 1 ∧
    ∀ x ∈ phaseWindow γ c r, ∀ y ∈ phaseWindow γ c r,
      |x-y| ≤ Real.exp (-(r^2)) ∧ |γ x - γ y| ≤ Real.exp (-(r^2)) :=
  Spectral.regular_band hγ hc (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (sq_nonneg _)))

theorem phaseWindow_close (hγ : RegularDamping γ) (hc : 2 ≤ c) (hβ : β ≤ 1)
    (ht : t ∈ phaseWindow γ c r) {x : ℝ} (hx : x ∈ phaseWindow γ c r) :
    spectralParam β γ x ∈ Metric.closedBall (spectralParam β γ t) (radius r) := by
  obtain ⟨hmem, -, hd⟩ := phaseWindow_bounds (r := r) hγ hc
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact spectral_close hβ (hd _ hx _ hmem).1 (hd _ ht _ hmem).1 (hd _ hx _ ht).2

/-- Parameter curve on the actual spectral interval. -/
def phaseCurve (hγ : RegularDamping γ) (hc : 2 ≤ c) (hβ : β ≤ 1)
    (ht : t ∈ phaseWindow γ c r) :
    C(↥(phaseWindow γ c r), Band (spectralParam β γ t) r) := by
  refine ⟨fun x => ⟨spectralParam β γ x, phaseWindow_close hγ hc hβ ht x.property⟩, ?_⟩
  have hcomp : Continuous (fun x : ↥(phaseWindow γ c r) => γ x) :=
    (Spectral.continuous_damping hγ).comp_continuous continuous_subtypeVal
      (fun x => (phaseWindow_bounds hγ hc).2.1 x.property)
  exact (continuous_subtypeVal.prodMk (continuous_const.mul hcomp)).subtype_mk _

def phaseFrequency (σ : Param) (r : ℝ) : C(Band σ r, ℝ) :=
  ⟨fun t => t.val.1, continuous_subtypeVal.fst⟩

def phaseDamping (σ : Param) (r : ℝ) : C(Band σ r, ℝ) :=
  ⟨fun t => t.val.2, continuous_subtypeVal.snd⟩

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (hω : Measurable ω)
  (g : H) (hγ : RegularDamping γ) (hc : 2 ≤ c) (hβ : β ≤ 1)
  (ht : t ∈ phaseWindow γ c r)

/-- The lift from the compact two-dimensional parameter ball to H. -/
def phaseCLM : C(Band (spectralParam β γ t) r, ℝ) →L[ℝ] H :=
  curveCLM U ω hω g (ht.1.trans ht.2) (phaseCurve hγ hc hβ ht)

def phaseMeasure : Measure (Band (spectralParam β γ t) r) :=
  curveMeasure U ω g (ht.1.trans ht.2) (phaseCurve hγ hc hβ ht)

include hω in
theorem phaseMeasure_probability (hg : ‖g‖ = 1) :
    IsProbabilityMeasure (phaseMeasure U ω g hγ hc hβ ht) :=
  curveMeasure_probability U ω hω g _ _ hg

theorem phaseCLM_moment [IsProbabilityMeasure (phaseMeasure U ω g hγ hc hβ ht)]
    (x : ℝ) (f : C(Band (spectralParam β γ t) r, ℝ)) :
    ‖phaseCLM U ω hω g hγ hc hβ ht (ContinuousMap.const _ x + f)‖ ^ 2 =
      moment (phaseMeasure U ω g hγ hc hβ ht) x f := by
  rw [moment_integral]
  unfold phaseCLM phaseMeasure
  rw [curveCLM_norm_sq]
  rfl

theorem phaseCLM_error (hg : ‖g‖ = 1)
    (f : C(Band (spectralParam β γ t) r, ℝ)) (x : ℝ) :
    ‖phaseCLM U ω hω g hγ hc hβ ht (ContinuousMap.const _ x + f) - x • g‖ ≤ ‖f‖ :=
  curveCLM_error U ω hω g (ht.1.trans ht.2) (phaseCurve hγ hc hβ ht) hg f x

theorem projection_phaseCLM (hg : projection U ω hω (phaseWindow γ c r) g = g)
    (f : C(Band (spectralParam β γ t) r, ℝ)) :
    projection U ω hω (phaseWindow γ c r) (phaseCLM U ω hω g hγ hc hβ ht f) =
      phaseCLM U ω hω g hγ hc hβ ht f :=
  projection_curveCLM U ω hω g (ht.1.trans ht.2) (phaseCurve hγ hc hβ ht)
    measurableSet_Icc hg f

theorem phaseCLM_frequency (hg : projection U ω hω (phaseWindow γ c r) g = g)
    (f : C(Band (spectralParam β γ t) r, ℝ)) :
    Spectral.Multiplies U ω (phaseCLM U ω hω g hγ hc hβ ht f)
      (phaseCLM U ω hω g hγ hc hβ ht (phaseFrequency _ _ * f)) :=
  curveCLM_multiplies U ω hω g (ht.1.trans ht.2) (phaseCurve hγ hc hβ ht)
    hg (w := fun s => s) (k := phaseFrequency _ _) (fun _ => rfl) f

theorem phaseCLM_damping (hg : projection U ω hω (phaseWindow γ c r) g = g)
    (f : C(Band (spectralParam β γ t) r, ℝ)) :
    Spectral.Multiplies U (fun y => 2 * Real.sqrt β * γ (ω y))
      (phaseCLM U ω hω g hγ hc hβ ht f)
      (phaseCLM U ω hω g hγ hc hβ ht (phaseDamping _ _ * f)) :=
  curveCLM_multiplies U ω hω g (ht.1.trans ht.2) (phaseCurve hγ hc hβ ht)
    hg (w := fun s => 2 * Real.sqrt β * γ s) (k := phaseDamping _ _) (fun _ => rfl) f

/-- The original operator on a lifted profile, including its graph domain. -/
theorem phaseCLM_graph {A : H →ₗ.[ℝ] H} (hU : Spectral.Represents A U ω)
    (hg : projection U ω hω (phaseWindow γ c r) g = g)
    (f : C(Band (spectralParam β γ t) r, ℝ)) :
    (phaseCLM U ω hω g hγ hc hβ ht f,
      phaseCLM U ω hω g hγ hc hβ ht (phaseFrequency _ _ ^ 2 * f)) ∈ A.graph := by
  apply (hU.2.2 _ _).mpr
  exact curveCLM_multiplies U ω hω g (ht.1.trans ht.2) (phaseCurve hγ hc hβ ht)
    hg (w := fun s => s^2) (k := phaseFrequency _ _ ^ 2) (fun _ => rfl) f

end Damping.Clusters
