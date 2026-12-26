module

public import Unified.StageLossConstants
public import Unified.StagePassiveAppend

@[expose] public section

/-!
# Energy update from the prefix bound and the packet charges

After the two radii have been fixed the coefficient B can contain
both the comparison constant for the old trajectory and the secondary
part of the forecast loss estimate. The leading energy radius stays fixed.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Damping.Waits Finset Filter
open Weights.Inverse (TrialBox)
open Cascade.UniformInverse (Layout)

variable {κ : Loss.Compact} {a R α μ B C : ℝ}
    {V S H : ℕ → ℝ} {out : ℕ → ℕ} {K W M N f : ℕ}
    {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ} {F : Finset ℕ} {ℓ m : ℕ → ℝ}

theorem ready (κ : Loss.Compact) (D C : ℝ)
    (h : Family a 𝒱 𝒮 ℋ) (hα : 0 < α) (hD : 0 ≤ D) (K W : ℕ) :
    ∀ᶠ R : ℝ in atTop,
      EnergyReady a R α (𝒱 R) (𝒮 R) (ℋ R) K W (max C (κ.multiplier * D)) κ.recent :=
  h.energy_ready hα K W ((mul_nonneg κ.multiplier_nonneg hD).trans (le_max_right ..))
    κ.recent_nonneg

local notation "w" => weight a R α V S H out K M
local notation "r" => err V R a (M/4)

theorem combine {D : ℝ}
    (hr : Ready a R α V S H K)
    (hB : κ.multiplier * D ≤ B) (hC : C ≤ B)
    (ho : ∀ j < middle S H out M, |m j - ℓ j| ≤ radius a R V S H out j * (C * w j))
    (hn : ∀ j ∈ Ico (middle S H out M) N,
      |ℓ j - m j| ≤ κ.multiplier * r * envelope κ.A D μ f w j +
        passiveTail a R α κ.recent S (M/4) F) :
    LossComparison a R α μ κ.leading B κ.recent V S H out K M N f F ℓ m := by
  constructor
  · intro j hj
    rw [abs_sub_comm]
    refine (ho j hj).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hC (mul_nonneg (hr.errpos _).le (hr.weight_pos ..).le)
  intro j hj
  refine (hn j hj).trans (add_le_add_left ?_ _)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (hr.errpos _).le) (hr.weight_pos ..).le) _)
  unfold Loss.Compact.leading envelope
  exact le_of_eq (by ring)

variable {ι : Type} {X : ι → Type} {J : Type} {Y : J → Type} {n : ℕ}
    {L : Layout J (Fin n)} {I : ∀ j, Y j} {box : TrialBox L I X N}
    {model : ℕ → ℝ} {cost : box.box → ℕ → ℝ}

theorem update {D : ℝ}
    (hr : EnergyReady a R α V S H K W B κ.recent)
    (hB : κ.multiplier * D ≤ B) (hC : C ≤ B)
    (hp : Allowed S H W out) (hμ : 0 < μ)
    (hM : middle S H out M ≤ N) (hN : N ≤ middle S H out (M+1))
    (hF : ∀ l ∈ F, M/4 ≤ l+K+2)
    (h₀ : box.E₀ 0 = box.E)
    (hstep : ∀ n : Fin N, box.E₀ n.succ = box.E₀ n.castSucc - model n.val)
    (hrad : ∀ n, box.energyRad n = κ.radius a μ * w n.val)
    (hcont : ∀ j < N, Continuous fun t => cost t j)
    (ho : ∀ t, ∀ j < middle S H out M,
      |model j - cost t j| ≤ radius a R V S H out j * (C * w j))
    (hn : ∀ t, ∀ j ∈ Ico (middle S H out M) N,
      |cost t j - model j| ≤ κ.multiplier * r * envelope κ.A D μ f w j +
        passiveTail a R α κ.recent S (M/4) F) :
    Continuous (fun t => energyUpdate box.E (cost t) N) ∧
      (∀ t, box.EnergyBounds (energyUpdate box.E (cost t) N)) ∧
      ∀ t (n : Fin N), energyUpdate box.E (cost t) N n.succ =
        energyUpdate box.E (cost t) N n.castSucc - cost t n.val :=
  hr.trial hp hM hN hF κ.leading_nonneg hμ h₀ hstep hrad hcont
    (fun t => combine hr.toReady hB hC (ho t) (hn t))

end Kirchhoff.Unified.Stage.PacketLoss
