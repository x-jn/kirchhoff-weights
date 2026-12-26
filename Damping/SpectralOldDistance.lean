module

public import Damping.SpectralOldMass
public import Damping.SpectralOldMoment
public import Damping.SpectralOldPrefix
public import Damping.SpectralOldPoints

@[expose] public section

/-!
# The enlarged old section under a prescribed trial perturbation

The chart records the central pair with one velocity suppressed.
The old path extends by zero, also at the newly added passive labels.
No estimate depends on the number of such labels.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law lift base)
open Damping.Waits (cutoff)

variable {σ σ₀ : Type} {p p₀ M M₀ N n : ℕ} [NeZero p] [NeZero p₀]
  {c : Clock σ p M} {c₀ : Clock σ₀ p₀ M₀}
  {b R : ℝ} {D : Label → Param}
  {ν : ∀ i, Measure (Band (D i) (Damping.Waits.freq R b i.1))}
  [∀ i, IsProbabilityMeasure (ν i)]

variable {a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M))}
  {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M₀))}
  {V : ℕ → ℝ} {k i : ℕ} {α E J w : ℝ} {A : Finset (support M)}
  {z : c.Path} {z₀ : c₀.Path}
  {κ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M) → ℝ}
  {κ₀ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M₀) → ℝ}

structure Reading (c₀ : Clock σ₀ p₀ M₀) (c : Clock σ p M)
    (A : Finset (support M)) (α E J w : ℝ) (z₀ : c₀.Path) (z : c.Path) (i : ℕ) : Prop where
  energy : |c₀.energyAt z₀ i - c.energyAt z i| ≤ E*w
  active : ∀ j ∈ A, ‖c₀.read i j.val z₀ - c.read i j.val z‖ ≤ J*w
  previous : ∀ j ∈ Aᶜ, ‖c₀.read i j.val z₀‖ ≤ cutoff α c.short j.val.1
  trial : ∀ j ∈ Aᶜ, ‖c.read i j.val z‖ ≤ cutoff α c.short j.val.1
  passive : ∀ j ∈ Aᶜ, ‖c₀.read i j.val z₀ - c.read i j.val z‖ ≤
    Real.sqrt (cutoff α c.short j.val.1)*w

theorem oldMass_zero :
    oldMass a₀ a z₀ z κ₀ κ 0 = 0 := by
  unfold oldMass
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val ∈ support M₀
  · rw [Extension.lift_in _ _ hj]
    simp [error,Candidate.errors_zero]
  rw [Extension.lift_out _ _ hj]
  simp [error,Candidate.errors_zero]

theorem Reading.gap (t : Reading c₀ c A α E J w z₀ z i)
    (hr : Ready b R α V c.short c.long k) (hm : Loss.Moments b R α 2 c.short)
    (hα : α ≤ R) (hw : 0 ≤ w) {L : support M → ℝ}
    (hL : ∀ j, 1 ≤ L j ∧ L j ≤ Damping.Waits.freq R b j.val.1)
    (hdev : oldMass a₀ a z₀ z κ₀ κ i ≤ w) :
    oldGap a₀ a A L (J*w) z₀ z κ₀ κ i ≤ (E+J+2)*w := by
  unfold oldGap
  rw [add_mul,add_mul]
  refine add_le_add (add_le_add t.energy le_rfl) ?_
  refine passiveGap_bound hr hm hα hw hL ?_ ?_ ?_ hdev
  · intro j hj
    rw [RetainedClock.base_read]
    exact t.previous j hj
  · exact t.trial
  · intro j hj
    rw [RetainedClock.base_read]
    exact t.passive j hj

theorem Reading.chart (t : Reading c₀ c A α E J w z₀ z i)
    (j : support M) (hj : j ∈ A) :
    ‖base (support M₀) (support M) ((c₀.packetPath z₀ κ₀).base i) j -
      c.read i j.val z‖ ≤ J*w := by
  rw [RetainedClock.base_read]
  exact t.active j hj

theorem oldGap_nonneg (hJ : 0 ≤ J) (hw : 0 ≤ w)
    {L : support M → ℝ} (hL : ∀ j, 1 ≤ L j) :
    0 ≤ oldGap a₀ a A L (J*w) z₀ z κ₀ κ i :=
  add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hJ hw))
    (passiveGap_nonneg _ _ _ _ _ (fun _ => (tolerance_pos _).le) hL)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

