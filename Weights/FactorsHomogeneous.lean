module

public import Kirchhoff.Cascade.MarkBranches
public import Weights.OldBridge

@[expose] public section

/-!
# Equivariance of nearby marked returns

For the same stiffness and energy, a common dilation of the two
frequencies preserves the marked state and divides the period by
the dilation. The proof uses uniqueness both in the specified time
window and in the local patch of section coordinates.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Modal Modal.Mark Cascade Cascade.MarkTemplates
open Set Filter Function Topology

abbrev Data₂ := Settings (Fin 2)

def dilate (x : Data₂) (d : ℝ) : Data₂ := (x.1, d • x.2)

@[simp] theorem dilate_one (x : Data₂) : dilate x 1 = x := by simp [dilate]

theorem continuous_dilate : Continuous (fun w : Data₂ × ℝ => dilate w.1 w.2) :=
  continuous_fst.fst.prodMk (continuous_snd.smul continuous_fst.snd)

namespace Homogeneous

variable {b : Return} (F : b.Family) {x : Data₂} {d : ℝ}

def state (x : Data₂) : Pair := start (x,F.point x)

def period (x : Data₂) : ℝ := b.time (x,F.point x)

def orbit (x : Data₂) : Old.Period := Old.modalPeriod x.1.1 x.2 (state F x) (period F x)

/-- The scaled crossing lies in the very same return window. -/
theorem retime (hx : x ∈ F.base) (hd : 0 < d) (hx' : dilate x d ∈ F.base)
    (hw : period F x / d ∈ b.window) :
    state F (dilate x d) = state F x ∧ period F (dilate x d) = period F x / d := by
  let q : Point := (dilate x d, F.point x)
  have hq : q ∈ b.source := F.mem_source _ hx' _ (F.point_mem _ hx)
  have hr : arc q (period F x / d) = start q := by
    change flow x.1.1 (d • x.2) (state F x) (period F x / d) = state F x
    rw [flow_dilate, mul_div_cancel₀ _ hd.ne']
    exact F.periodic hx
  have h0 : height 0 (q,period F x / d) = 0 := by
    have hp : start q ∈ sectionSet x.1.1 x.1.2 0 :=
      lift_mem_section (show q.2 ∈ Modal.Mark.domain x.1.1 x.1.2 0 from b.valid hq)
    change (arc q (period F x / d)).1 0 = 0
    rw [hr]
    exact hp.1
  have htime : b.time q = period F x / d := (b.unique q hq _ hw).mp h0
  have hfix : b.map q = F.point x := by
    rw [Branch.map, Branch.hit, htime, hr, start, read_lift]
  have hpoint : F.point (dilate x d) = F.point x :=
    (F.unique _ hx' _ (F.point_mem _ hx)).mp hfix
  unfold state period
  rw [hpoint]
  exact ⟨rfl, htime⟩

theorem curve (hx : x ∈ F.base) (hd : 0 < d) (hx' : dilate x d ∈ F.base)
    (hw : period F x / d ∈ b.window) :
    (orbit F (dilate x d)).curve = (orbit F x).curve := by
  obtain ⟨hz,ht⟩ := retime F hx hd hx' hw
  have hh : Hill.profile (dilate x d).1.1 (dilate x d).2 (state F (dilate x d)) =
      fun t => Hill.profile x.1.1 x.2 (state F x) (d*t) := by
    rw [hz]
    funext t
    simp only [Hill.profile, dilate, flow_dilate]
  rw [orbit, Old.modalPeriod, hh, ht, Old.Period.retime_curve _ _ hd]
  rfl

/-- Both the physical parameters and the two frequencies vary. -/
theorem near (hx : x ∈ F.base) :
    ∀ᶠ w : Data₂ × ℝ in 𝓝 (x,1), w.1 ∈ F.base ∧ 0 < w.2 ∧
      dilate w.1 w.2 ∈ F.base ∧ period F w.1 / w.2 ∈ b.window := by
  have hu := F.open_base.mem_nhds hx
  have hd : Tendsto (fun w : Data₂ × ℝ => dilate w.1 w.2) (𝓝 (x,1)) (𝓝 x) := by
    simpa only [dilate_one] using continuous_dilate.tendsto (x,1)
  have hp : ContinuousAt (period F) x := (F.contDiffAt_period hx).continuousAt
  have ht : Tendsto (fun w : Data₂ × ℝ => period F w.1 / w.2) (𝓝 (x,1)) (𝓝 (period F x)) := by
    have hc := ((hp.comp (x := (x,(1:ℝ))) continuousAt_fst).div
      continuousAt_snd one_ne_zero).tendsto
    simp only [Pi.div_apply, Function.comp_apply, div_one] at hc
    exact hc.congr' (Eventually.of_forall fun w => rfl)
  have h1 : ∀ᶠ w : Data₂ × ℝ in 𝓝 (x,1), w.1 ∈ F.base :=
    continuousAt_fst.preimage_mem_nhds hu
  have h2 : ∀ᶠ w : Data₂ × ℝ in 𝓝 (x,1), 0 < w.2 :=
    continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have h3 : ∀ᶠ w : Data₂ × ℝ in 𝓝 (x,1), dilate w.1 w.2 ∈ F.base :=
    hd (F.open_base.mem_nhds hx)
  have h4 : ∀ᶠ w : Data₂ × ℝ in 𝓝 (x,1), period F w.1 / w.2 ∈ b.window :=
    ht (b.isOpen_window.mem_nhds (b.time_mem _ (F.source hx)))
  exact h1.and (h2.and (h3.and h4))

theorem same_mean (hx : x ∈ F.base) :
    ∀ᶠ w : Data₂ × ℝ in 𝓝 (x,1),
      (orbit F (dilate w.1 w.2)).meanValue = (orbit F w.1).meanValue := by
  filter_upwards [near F hx] with w hw
  exact congrArg Old.mean (curve F hw.1 hw.2.1 hw.2.2.1 hw.2.2.2)

end Homogeneous

end Kirchhoff.Weights.Coupled
