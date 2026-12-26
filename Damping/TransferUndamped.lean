module

public import Unified.StageCalendar
public import Weights.WaitSchedule
public import Weights.OldCost
public import Weights.PhaseClock
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The square-root waits in the undamped transfer estimates

The original integer edges and the common physical clock have exactly
the same endpoints, including after adding the outgoing waits. The
large-scale schedule uses the original majorant without any regularity
requirement on the ratios of its successive values.
-/

noncomputable section
namespace Damping.Transfer.Undamped

open Kirchhoff.Weights Kirchhoff.Unified.Stage
open Damping.Waits (freq incoming middle nodeGen edgeSteps err nodeGen_of_edge)
open Filter Real
open scoped Topology

variable {a R : ℝ} {φ : ℝ → ℝ} {e : ℕ → ℕ} {W : ℕ}

theorem log_bound : ∀ᶠ x : ℝ in atTop, 1 + log x ^ 2 ≤ √x := by
  have ho := ((isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0:ℝ) < 1/2)).const_mul_left 2).eventuallyLE
  filter_upwards [ho,eventually_gt_atTop 0,tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hp hl
  rw [rpow_two, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hx
  nlinarith

theorem schedule {H : ℕ → ℝ} (hw : StageWeight.Waits a R H)
    (hl : ∀ x ≥ R, 1 + log x ^ 2 ≤ √x) :
    Schedule a R 1 (StageWeight.short a R) H := by
  refine ⟨hw.growth,hw.scale,fun _ => le_rfl,monotone_const,?_,hw.short_mono,hw.mono,
    fun j => hl _ (hw.frequency_ge j),hw.lower,?_⟩
  · intro j
    simpa only [Pi.one_apply,mul_one] using hw.growth.le
  · simpa only [Pi.one_apply,mul_one,StageWeight.frequency,freq] using hw.finite


theorem family (hw : IsWeight φ) (hf : FiniteWeight φ) (ha : 1 < a) (k : ℕ) :
    Family a (fun _ => 1) (StageWeight.short a) (wait φ a k) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 log_bound
  refine ⟨ha,?_,?_⟩
  · filter_upwards [wait_schedule hw hf ha k,eventually_ge_atTop B] with R h hR
    exact schedule h (fun x hx => hB _ (hR.trans hx))
  · simpa only [Pi.one_apply,mul_one,freq,scale] using
      wait_W2 hw.1 hw.2 hf ha k

variable {H : ℕ → ℝ}

theorem ratio (hw : StageWeight.Waits a R H) (j : ℕ) :
    StageWeight.short a R (j+1) = a^((1:ℝ)/2) * StageWeight.short a R j := by
  rw [Old.short_shift hw,pow_one,Real.sqrt_eq_rpow,mul_comm]

theorem total_eq (a R : ℝ) (H : ℕ → ℝ) :
    total a R 1 H = StageWeight.total a R H := by
  simp only [total,err,Pi.one_apply,one_div,StageWeight.total,StageWeight.cost,
    StageWeight.varrho,StageWeight.frequency,freq]

theorem allowed (a R : ℝ) (H : ℕ → ℝ) (he : ∀ m, e m ≤ W) :
    Allowed (StageWeight.short a R) H W (Phase.outgoing (StageWeight.short a R) H e) :=
  fun m => ⟨Nat.le_add_right _ _,Nat.add_le_add_left (he m) _⟩

theorem edges (a R : ℝ) (H : ℕ → ℝ) (e : ℕ → ℕ) :
    edgeSteps (StageWeight.short a R) H (Phase.outgoing (StageWeight.short a R) H e) =
      StageWeight.steps a R H e := rfl

theorem centers (a R : ℝ) (H : ℕ → ℝ) (e : ℕ → ℕ) :
    middle (StageWeight.short a R) H (Phase.outgoing (StageWeight.short a R) H e) =
      StageWeight.mark (StageWeight.steps a R H e) := rfl


theorem generations (hw : StageWeight.Clock a R H (StageWeight.steps a R H e)) (s : ℕ) :
    nodeGen (StageWeight.short a R) H (Phase.outgoing (StageWeight.short a R) H e) s =
      StageWeight.gen (StageWeight.steps a R H e) s :=
  nodeGen_of_edge _ _ _ (m := StageWeight.edge (StageWeight.steps a R H e) s)
    (StageWeight.Clock.mark_le _ _) (hw.before_next s)

theorem radius_eq (hw : StageWeight.Clock a R H (StageWeight.steps a R H e)) (s : ℕ) :
    radius a R 1 (StageWeight.short a R) H (Phase.outgoing (StageWeight.short a R) H e) s =
      StageWeight.varrho a R (StageWeight.gen (StageWeight.steps a R H e) s) := by
  rw [radius,generations hw s,err,Pi.one_apply,one_div]
  rfl

theorem cutoff_eq (a R α : ℝ) (l : ℕ) :
    Damping.Waits.cutoff α (StageWeight.short a R) l = StageWeight.eps a R α l := by
  rw [Damping.Waits.cutoff,StageWeight.eps]
  congr 1
  ring

theorem weight_eq (hw : StageWeight.Clock a R H (StageWeight.steps a R H e))
    (α : ℝ) (K M s : ℕ) :
    weight a R α 1 (StageWeight.short a R) H (Phase.outgoing (StageWeight.short a R) H e)
      K M s = StageWeight.weight a R α K (StageWeight.steps a R H e) M s := by
  rw [weight,Damping.Extension.weight,radius_eq hw s,centers,delta,neg_mul (α/16)]
  rfl

theorem eventually_two (hw : IsWeight φ) (hf : FiniteWeight φ) (ha : 1 < a)
    (ha' : a ≤ 4) (k : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, StageWeight.short a R (j+1) ≤ 2 * StageWeight.short a R j := by
  filter_upwards [wait_schedule hw hf ha k] with R hR j
  rw [Old.short_shift hR,pow_one,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
    (Old.short_positive hR j).le

end Damping.Transfer.Undamped
