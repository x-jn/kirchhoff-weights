module

public import Unified.StagePassiveBox
public import Unified.StageEnergyBox
public import Unified.StageItinerary
public import Unified.InverseExtension

@[expose] public section

/-!
# The common trial set on the signed chronological clock

The model has two readings at the join. The passive slots include
their inner anchors. A single energy coordinate is used at a middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Weights.Inverse
open Damping.Waits (cutoff)
open Real

variable {σ : Type} {p M W : ℕ} [NeZero p] (c : Clock σ p (M+1))

abbrev SideValues := ∀ i : c.Slot, i.Local c.N → Cascade.Directions.Pair

/-- The three independent sets of inequalities in the finite box. -/
def trial (a R α μ A J E : ℝ) (V : ℕ → ℝ) (K : ℕ)
    (Y : c.State) (Z : c.SideValues) (T : Energy c.N) : c.Box where
  α := α
  w := c.trialScale a R α V K
  radius := J
  Y₀ := Y
  Z₀ := Z
  E₀ := T
  E := E
  rad := fun i _ => cutoff α c.short (c.slotLabel i).1
  step := fun i u => √(cutoff α c.short (c.slotLabel i).1) *
    c.trialWeight a R α V K (i.index u)
  energyRad := fun n => energyCap a A μ * c.trialWeight a R α V K n.val
  bound := fun i => i.bound c.N
  active := fun i => i.active

variable {a R α μ A J E : ℝ} {V : ℕ → ℝ} {K : ℕ}
    {Y : c.State} {Z : c.SideValues} {T : Energy c.N}

theorem trial_anchored : (c.trial a R α μ A J E V K Y Z T).Anchored :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem trial_itinerary (h : Schedule a R V c.short c.long) (hα : 0 < α) :
    ItineraryWeight c.m (c.trialScale a R α V K) (exp α) (a * exp α) :=
  h.extension_itinerary hα c.fits K

theorem trial_shift (h : Schedule a R V c.short c.long) :
    ∀ i u, 0 ≤ (c.trial a R α μ A J E V K Y Z T).step i u :=
  fun _ _ => mul_nonneg (sqrt_nonneg _) (h.weight_pos ..).le

theorem trial_energy (h : Schedule a R V c.short c.long) (hA : 0 ≤ A) (hμ : 0 < μ) :
    ∀ n, 0 ≤ (c.trial a R α μ A J E V K Y Z T).energyRad n := by
  have ha := h.apos
  have hp : 0 < 1 - exp (-μ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hμ))
  intro n
  refine mul_nonneg ?_ (h.weight_pos ..).le
  unfold energyCap Damping.Extension.energyRadius
  positivity

/-- An old slot is identical at its anchor. For other slots, both
readings obeying the cutoff already imply the weighted comparison. -/
theorem trial_anchor (h : Ready a R α V c.short c.long K)
    (hq : ∀ l, 2 * cutoff α c.short l ^ ((1:ℝ)/4) ≤ 1)
    (hz : ∀ i u, ‖Z i u‖ ≤ cutoff α c.short (c.slotLabel i).1)
    (hy : ∀ i : c.Slot, ‖i.active Y‖ ≤ cutoff α c.short (c.slotLabel i).1)
    (hold : ∀ i : c.Slot, (c.slotLabel i).1 + K + 3 ≤ M/4 →
      i.active Y = Z i (i.bound c.N)) :
    let b := c.trial a R α μ A J E V K Y Z T
    ∀ i, ‖b.active i b.Y₀‖ ≤ b.rad i (b.bound i) ∧
      ‖b.active i b.Y₀ - b.Z₀ i (b.bound i)‖ ≤ b.step i (b.bound i) := by
  intro b i
  refine ⟨hy i,?_⟩
  change ‖i.active Y - Z i (i.bound c.N)‖ ≤ _
  by_cases hl : (c.slotLabel i).1 + K + 3 ≤ M/4
  · rw [hold i hl,sub_self,norm_zero]
    exact c.trial_shift h.toSchedule _ _
  exact h.recent_change (hq _) (M := M) (by omega) (hy i) (hz i _) _ _

end Kirchhoff.Unified.Stage.Restore.Clock
