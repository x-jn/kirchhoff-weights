module

public import Unified.StageChoice

@[expose] public section

/-!
# Primary constants shared by the scalar and packet losses

The two lower bounds are arbitrary *fixed* inputs. No correction
radius, frequency threshold, or length of the prefix enters them.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

/-- The auxiliary bounds can cover the packet velocity and mark estimates.
The two loss coefficients and the energy radius are determined at this point. -/
theorem choose_joint_primary (a H T m ν D P η U₀ C₀ : ℝ)
    (hP : 0 ≤ P) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ κ C, Primary κ a H T m ν D P η C ∧ 1 ≤ κ.U ∧ U₀ ≤ κ.U ∧ T ≤ κ.T ∧ C₀ ≤ C := by
  obtain ⟨k,c,h⟩ := choose_primary a H T m ν D P η hP hη hη'
  let U := max k.U (max 1 U₀)
  have hu : k.U ≤ U := le_max_left ..
  have hc : c ≤ max c C₀ := le_max_left ..
  obtain ⟨κ,hU,ht,hl⟩ := leading_choice (k.hU.trans hu) (k.hT.trans (le_max_left k.T T))
    (h.leading.gain.trans hc) hP hη hη'
  have hu' := hu.trans_eq hU.symm
  have hg := h.gains
  refine ⟨κ,max c C₀,⟨hl,⟨hg.stop.trans hc,hg.pair.trans hc,hg.coeff.trans hc⟩,?_,?_,?_,
    h.scaled.trans hu'⟩,?_,?_,?_,le_max_right ..⟩
  · exact h.growth.trans (mul_le_mul_of_nonneg_left hu' (by norm_num))
  · exact h.amplitude.trans (pow_le_pow_left₀ k.hU hu' 2)
  · exact h.duration.trans ((le_max_left ..).trans_eq ht.symm)
  · exact (le_max_left 1 U₀).trans ((le_max_right ..).trans_eq hU.symm)
  · exact (le_max_right 1 U₀).trans ((le_max_right ..).trans_eq hU.symm)
  · exact (le_max_right ..).trans_eq ht.symm

end Kirchhoff.Unified.Stage.Loss
