module

public import Damping.PowersMinorant
public import Damping.OsgoodStieltjes
public import Damping.LocalDefs

@[expose] public section

/-!
# The zero-weight hypotheses of the general global criterion

The maximum and the measure in these statements are the running
maximum and the Stieltjes measure from the general Osgood condition.
-/

noncomputable section

open Set Real MeasureTheory

namespace Damping.Powers

variable {δ σ : ℝ}

/-- The canonical running maximum formulation of the minorant computation. -/
theorem minorant_running (hδ : 0 < δ) :
    Osgood.Diverges (fun x => δ * √x) (Osgood.running (fun x => δ * √x)) := by
  intro B
  obtain ⟨p,N,h₀,hm,h⟩ := minorant_dyadic hδ B
  refine ⟨p,N,h₀,hm,h.trans_le ?_⟩
  apply Finset.sum_le_sum
  intro j _
  have hp : 1 ≤ p (j+1) := h₀ ▸ hm (Nat.zero_le (j+1))
  have he : Osgood.running (fun x => δ * √x) (p (j+1)) =
      p (j+1) / (1 + δ * √(p (j+1))) :=
    (minorant_cutoff_max hδ.le hp).csSup_eq
  rw [he]

/-- The genuine Stieltjes obstruction, with weight zero. -/
theorem minorant_stieltjes (hδ : 0 < δ) :
    ∃ (hm : MonotoneOn (fun x => δ * √x) (Ici 1))
      (hc : ContinuousOn (fun x => δ * √x) (Ici 1)),
      ¬ IntegrableOn (fun x => 1 / Osgood.running (fun t => δ * √t) x)
        (Ioi 1) (Osgood.highWeight hm hc).measure := by
  have hm : MonotoneOn (fun x => δ * √x) (Ici 1) :=
    fun _ _ _ _ hxy => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hδ.le
  have hc : ContinuousOn (fun x => δ * √x) (Ici 1) :=
    (continuous_const.mul Real.continuous_sqrt).continuousOn
  exact ⟨hm,hc,(Osgood.diverges_iff_stieltjes
    (fun _ _ => mul_nonneg hδ.le (Real.sqrt_nonneg _)) hm hm hc).mp (minorant_running hδ)⟩

variable {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : Measure Y} {ω : Y → ℝ} {u v : Y → E}

/-- Every graph-domain pair satisfies the high-frequency energy condition
with weight zero. No lower bound on the spectrum is required. -/
theorem zero_data (hω : AEMeasurable ω ν) (hn : ∀ᵐ y ∂ν, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u v) :
    IntegrableOn (fun y => ω y * exp 0 * (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2))
      {y | 1 ≤ ω y} ν := by
  simp only [exp_zero, mul_one]
  have hw := hω.aestronglyMeasurable
  have hpair : AEStronglyMeasurable (fun y => ‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2) ν :=
    ((hw.smul hd.measU).norm.pow 2).add (hd.measV.norm.pow 2)
  apply Integrable.integrableOn
  refine hd.weighted.mono_nonneg (hw.mul hpair) ?_ ?_
  · filter_upwards [hn] with y hy
    positivity
  · exact Filter.Eventually.of_forall fun _ =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Damping.Powers
