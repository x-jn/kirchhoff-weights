module

public import Weights.PhaseShotsState
public import Unified.BootstrapClock

@[expose] public section

/-!
# Bounds on a shot from the physical frequency box

Only modes in the support of the given shot are needed here. The
frequency box used for its prediction gives both the upper spectral
bound and all three inequalities on the physical drag.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.History

open Cascade Unified Unified.Stage
open Damping.Waits (scaled_damping_le)
open Bootstrap (Dynamics)

variable {σ : Type} {p : ℕ} [NeZero p]
    {a R β α μ E d T B F C : ℝ} {γ : ℝ → ℝ} {idx : Modes}
    {V S H : ℕ → ℝ} {M : ℕ} {e : ℕ → ℕ} {tag : ℕ → σ}

local notation "clk" => clockAt p (M+1) S H e tag

theorem dynamics (y : OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag)
    (hb : Forecast.EdgeBox a R β B F C V S H (carrier idx) γ M) :
    Dynamics clk a R α β E B T V (carrier idx) (drag β γ idx) y.ε y.z y.r := by
  refine ⟨y.equations,y.launch,y.stop,y.small,hb.pos,y.orientation,y.root,y.first,
    fun s hs => (y.duration s hs).2,?_,?_⟩
  · intro i hi
    rw [abs_of_pos (hb.pos i hi)]
    exact hb.hi i hi
  intro i hi
  have hd := hb.sign i hi
  have hv := scaled_damping_le hb.upper hd (hb.drag i hi _ (hb.hi i hi))
  have hs := hb.shear hi
  rw [abs_of_pos (hb.rel hi)] at hs
  rw [abs_of_pos (hb.pos i hi)]
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) hd,
    (div_le_div_iff_of_pos_right
      (Damping.Waits.freq_pos hb.schedule.rpos hb.schedule.apos (M/4))).mp hs,hv⟩

end Kirchhoff.Weights.Phase.History
