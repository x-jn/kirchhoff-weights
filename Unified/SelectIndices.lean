module

public import Unified.SelectClock

@[expose] public section

/-!
# From a signed period comparison to all old chronological edges

The two readings of a common node remain distinct here. Each return
uses the parameters and the time unit of the edge at its source.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.MarkTemplates
open Weights.CutReference Weights.Phase Modal.Mark
open Stage.Restore (Clock Run support)
open Damping.Arcs (Control stiffness)
open Gevrey.Averaging (Admissible)
open Forecast (Parameter)
open Weights.Old (Period)

variable {a f g β E R ν L C H : ℝ} {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {σ : Type} {p M : ℕ} [NeZero p]
    {c : Clock σ p M} {e : ℕ → ℕ} {𝒱 : ℕ → ℝ} {w : Label → ℝ} {r : Run}

theorem StoppedPeriods.of_signed
    (hc : c.out = Weights.Phase.outgoing c.short c.long e)
    (u : (j : Fin M) → c.Time j → Parameter)
    (hnear : ∀ j i, ‖u j i - (β,E)‖ ≤ ν/2)
    (hstep : ∀ j (i i' : c.Time j), i'.val = i.val + 1 →
      ‖u j i' - u j i‖ ≤ C * Damping.Waits.err 𝒱 R a (j.val/4))
    (hperiod : ∀ j (i i' : c.Time j), i'.val = i.val + 1 →
      let s := c.stamp j i
      let A := connectionPeriod X w R j.val (u j i) i.val
      let Q := stiffness (support M) β (r.x s)
      Control H (r.D s) Q ∧ Admissible L (r.D s) ∧ Period.Valid L A ∧
        Period.Close A (Damping.Transfer.physical Q (r.D s))
          (C * Damping.Waits.err 𝒱 R a (j.val/4))) :
    StoppedPeriods X c w R 𝒱 e r H L C ν := by
  intro h hh s n N z
  let j : Fin M := ⟨h,hh⟩
  have ho : c.m.left j = n := congrFun hc h
  have hN : N = n + 1 + c.m.right j := rfl
  let k (i : ℕ) : c.Time j := ⟨((min i N : ℕ):ℤ) - n, by
    have hb := min_le_right i N
    exact ⟨by omega, by omega⟩⟩
  have he (i : ℕ) (hi : i ≤ N) : (k i).val = (i:ℤ)-n := by
    simp only [k,min_eq_left hi]
  have hs (i : ℕ) (hi : i < N) : (k (i+1)).val = (k i).val + 1 := by
    rw [he _ hi,he _ hi.le]
    omega
  have ha : c.center j.val = s := by rw [Clock.center,hc,← common_middle]
  have stamp (i : ℕ) (hi : i ≤ N) : c.stamp j (k i) = s+i := by
    rw [c.stamp_eq,ha,he _ hi,ho,sub_add_cancel,Int.toNat_natCast]
  refine ⟨fun i => u j (k i),fun i _ => hnear j (k i),
    fun i hi => hstep j _ _ (hs i hi),?_⟩
  intro i hi
  have ht := hperiod j _ _ (hs i hi)
  dsimp only at ht
  rw [stamp i hi.le,he i hi.le] at ht
  exact ht

end Kirchhoff.Unified.Select
