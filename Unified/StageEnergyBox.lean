module

public import Unified.StageEnergy
public import Weights.InverseBox

@[expose] public section

/-!
# Finite energy coordinates of the trial map

The energy map is the cumulative sum of the actual stopped losses.
The comparison model is fixed by its initial energy and the sequence
of model losses. Equality with the model is checked by induction.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse
open Cascade.UniformInverse (Layout)
open Damping.Waits Finset
open Damping.Extension (update update_zero update_succ)

variable {N : ℕ}

def energyUpdate (E : ℝ) (loss : ℕ → ℝ) (N : ℕ) : Energy N := fun s => update E loss s.val

@[simp] theorem energyUpdate_zero (E : ℝ) (loss : ℕ → ℝ) (N : ℕ) :
    energyUpdate E loss N 0 = E := update_zero E loss

theorem energyUpdate_succ (E : ℝ) (loss : ℕ → ℝ) (n : Fin N) :
    energyUpdate E loss N n.succ = energyUpdate E loss N n.castSucc - loss n.val :=
  update_succ E loss n.val

theorem energyUpdate_unique {E : ℝ} {loss : ℕ → ℝ} {Y : Energy N} (h0 : Y 0 = E)
    (hstep : ∀ n : Fin N, Y n.succ = Y n.castSucc - loss n.val) :
    Y = energyUpdate E loss N := by
  funext n
  induction n using Fin.induction with
  | zero => exact h0.trans (energyUpdate_zero ..).symm
  | succ n ih => rw [hstep, energyUpdate_succ, ih]

theorem continuous_energyUpdate {X : Type*} [TopologicalSpace X] {L : X → ℕ → ℝ}
    (hL : ∀ n < N, Continuous fun t => L t n) (E : ℝ) :
    Continuous fun t => energyUpdate E (L t) N := by
  apply continuous_pi
  intro n
  apply Continuous.sub continuous_const
  exact continuous_finsetSum _ (fun i hi =>
    hL i ((mem_range.mp hi).trans_le (Nat.le_of_lt_succ n.isLt)))

variable {ι : Type} {D : ι → Type} {J : Type} {Y : J → Type}
    {n : ℕ} {m : Layout J (Fin n)} {I : ∀ j, Y j} {b : TrialBox m I D N}
    {a R α μ A B C : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {K W M c : ℕ}
    {F : Finset ℕ} {model : ℕ → ℝ} {loss : b.box → ℕ → ℝ}

/-- These are precisely the three premises on the energy map in the
coupled fixed point argument. -/
theorem EnergyReady.trial (h : EnergyReady a R α U S H K W B C)
    (hp : Allowed S H W p) (hm : middle S H p M ≤ N) (hN : N ≤ middle S H p (M+1))
    (hF : ∀ l ∈ F, M/4 ≤ l+K+2) (hA : 0 ≤ A) (hμ : 0 < μ)
    (h0 : b.E₀ 0 = b.E) (hstep : ∀ n : Fin N, b.E₀ n.succ = b.E₀ n.castSucc - model n.val)
    (hrad : ∀ n, b.energyRad n = energyCap a A μ * weight a R α U S H p K M n.val)
    (hL : ∀ j < N, Continuous fun t => loss t j)
    (hsingle : ∀ t, LossComparison a R α μ A B C U S H p K M N c F (loss t) model) :
    Continuous (fun t => energyUpdate b.E (loss t) N) ∧
    (∀ t, b.EnergyBounds (energyUpdate b.E (loss t) N)) ∧
    (∀ t (n : Fin N), energyUpdate b.E (loss t) N n.succ =
      energyUpdate b.E (loss t) N n.castSucc - loss t n.val) := by
  refine ⟨continuous_energyUpdate hL _, fun t => ⟨?_, energyUpdate_zero ..⟩,
    fun _ _ => energyUpdate_succ ..⟩
  intro n
  rw [energyUpdate_unique h0 hstep, hrad n, Real.norm_eq_abs]
  exact h.bound hp hm hN hF hA hμ (hsingle t) b.E (Nat.le_of_lt_succ n.isLt)

end Kirchhoff.Unified.Stage
