module

public import Damping.GlobalCriterion

@[expose] public section

/-!
# The lower endpoint of the Stieltjes integral

The constant extension to low frequencies is continuous through one.
In particular the integral over the open frequency tail is exactly the
integral over the closed one. The initial spectral data may still carry
mass at one.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Osgood

variable {δ W : ℝ → ℝ}

theorem highWeight_atomless (hW : MonotoneOn W (Ici 1)) (hc : ContinuousOn W (Ici 1))
    (r : ℝ) : (highWeight hW hc).measure {r} = 0 := by
  have hcont : Continuous (highWeight hW hc) :=
    hc.comp_continuous (continuous_const.max continuous_id)
      (fun x => mem_Ici.mpr (le_max_left (1 : ℝ) x))
  have hleft : ContinuousWithinAt (highWeight hW hc) (Iic r) r :=
    hcont.continuousWithinAt
  rw [StieltjesFunction.measure_singleton, hleft.leftLim_eq, sub_self, ENNReal.ofReal_zero]

theorem stieltjesIntegral_eq_Ioi (δ : ℝ → ℝ) (hW : MonotoneOn W (Ici 1))
    (hc : ContinuousOn W (Ici 1)) :
    stieltjesIntegral δ hW hc =
      ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / running δ x) ∂(highWeight hW hc).measure := by
  rw [stieltjesIntegral, Measure.restrict_congr_set (Ioi_ae_eq_Ici'
    (highWeight_atomless hW hc 1))]

end Damping.Osgood
