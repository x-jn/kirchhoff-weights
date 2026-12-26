module

public import Unified.ForecastInput
public import Unified.RestoreRoles
public import Unified.RestoreChain

@[expose] public section

/-!
# The last physical reading of the signed stage

A single state at the old terminal index supplies both the old
parameter and the retained data. The physical update of a future slot
is obtained directly from the equations on the finite path.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Cascade.Directions Stage Damping.Waits Finset
open Cascade.UniformInverse (last)
open Damping.Extension (update)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Restore.Clock σ p M)
    {a R β α E : ℝ} {ω δ : Label → ℝ} {z : c.Path} {r : Restore.Run}

def terminal (β : ℝ) (ε : ℕ → ℝ) (z : c.Path) : State Label :=
  ⟨c.state β ε z c.N,c.energyAt z c.N⟩

theorem terminal_energy (h : c.Equations a R β ω δ z r) (h₀ : z.2.2 0 = E) (ε : ℕ → ℝ) :
    (terminal c β ε z).energy = update E (c.cost a R δ r) c.N := by
  change c.energyAt z c.N = _
  rw [c.energyAt_eq z le_rfl,energyUpdate_unique h₀ h.account]
  rfl

theorem terminal_small (h : c.Matches z) (hs : c.Small α z) (β : ℝ) (ε : ℕ → ℝ) :
    ∀ i ∈ incomingPassive M, ‖(terminal c β ε z).z i‖ ≤ sizes α c.short i := by
  intro i hi
  have hM : 0 < M := Nat.zero_lt_of_lt (Restore.mem_support.mp (mem_sdiff.mp hi).1)
  let e : Fin M := ⟨M-1,by omega⟩
  have he : c.stamp e (last _ _) = c.N := by
    rw [c.stamp_last,show e.val + 1 = M by simp only [e]; omega]
  have ht := c.passive_small β ε h hs e (last _ _)
  rw [he] at ht
  exact ht.2 i hi

theorem terminal_parameter (e : Fin M) (he : e.val+1 = M)
    {ε : ℕ → ℝ} (hε : |ε c.N| = 1) (hm : 0 ≤ c.margin β z c.N) :
    c.parameters β ε z e (last _ _) =
      parameter (incomingPassive M) β (terminal c β ε z) := by
  have hi : c.stamp e (last _ _) = c.N := by rw [c.stamp_last,he]
  have ho : c.omitted c.N ∈ Cascade.activeAt e.val := by
    rw [← hi,Restore.Clock.omitted,c.mark_stamp]
    exact Restore.low_mem _ _
  have ht : Damping.Arcs.energy (Restore.support M) β (c.posAt β ε z c.N)
      (c.velAt β ε z c.N) 0 = c.energyAt z c.N :=
    Restore.sectionPair_energy (Restore.active_subset e.isLt ho) hε hm (fun _ _ => rfl)
  rw [Restore.Clock.parameters,hi,Damping.Arcs.parameter,Damping.Arcs.activeEnergy,
    ht,show Restore.passive M e.val = incomingPassive M by
      unfold Restore.passive incomingPassive; rw [show e.val = M-1 by omega]]
  rfl

theorem future_motion (h : c.Equations a R β ω δ z r) (ε : ℕ → ℝ)
    (b : c.Slot) (hb : b.future = true) {j : ℕ} (hj : j ∈ Ico b.inner c.N) :
    asPair.symm (c.state β ε z (j+1) (c.slotLabel b)) =
      Passive.physical (c.transfer a R β ω δ r b) (c.exponentAt a R δ r b) j
        (asPair.symm (c.state β ε z j (c.slotLabel b))) := by
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  obtain ⟨u,hu⟩ := b.index_surjective hj'.le (by simpa only [hb,ite_true] using hj)
  obtain ⟨v,hv⟩ := b.index_surjective (show j+1 ≤ c.N from hj')
    (by simpa only [hb,ite_true] using hj.trans (Nat.le_succ j))
  have hx := c.state_passive β ε h.agrees b u
  have hy := c.state_passive β ε h.agrees b v
  rw [hu] at hx
  rw [hv] at hy
  rw [hy,hx,h.passive b u v (by omega),ContinuousLinearEquiv.symm_apply_apply,hu]

theorem anchor (h : c.Matches z) (β : ℝ) (ε : ℕ → ℝ) (b : c.Slot) :
    c.state β ε z b.inner (c.slotLabel b) = b.active z.1 := by
  have ht := c.state_passive β ε h b (b.bound c.N)
  rw [b.index_bound] at ht
  exact ht.trans (h.2 b).symm

end Kirchhoff.Unified.Forecast
