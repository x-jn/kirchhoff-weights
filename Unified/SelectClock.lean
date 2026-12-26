module

public import Unified.SelectPeriods
public import Unified.RestoreBands

@[expose] public section

/-!
# Reading the old periods from a stopped physical trajectory

The determinant and formula for a reduced step are taken from the
actual launched and stopped arc, on every edge of the previous stage.
Only estimates on the trace, the scalar period and the physical return
times remain in the comparison hypothesis.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates
open Weights.CutReference Weights.Phase Modal.Mark
open Stage.Restore (Clock Run support)
open Damping.Arcs (Control stiffness)
open Gevrey.Averaging (Admissible)
open Forecast (Parameter)
open Weights.Old (Period)

variable {a f g β E R ν L C H : ℝ} {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {σ : Type} {p K M : ℕ} [NeZero p]
    {c : Clock σ p M} {e : ℕ → ℕ} {𝒱 ε : ℕ → ℝ} {γ : ℝ → ℝ}
    {w d : Label → ℝ} {x : c.Path} {r : Run}

def StoppedPeriods (X : Four m P) (c : Clock σ p M) (w : Label → ℝ)
    (R : ℝ) (𝒱 : ℕ → ℝ) (e : ℕ → ℕ) (r : Run) (H L C ν : ℝ) : Prop :=
  ∀ h < M,
    let s := middle c.short c.long e h
    let n := Weights.Phase.outgoing c.short c.long e h
    let N := n + 1 + minimum c.short c.long (h+1)
    let z := Damping.Waits.err 𝒱 R a (h/4)
    ∃ u : ℕ → Parameter, (∀ j ≤ N, ‖u j - (β,E)‖ ≤ ν/2) ∧
      (∀ j < N, ‖u (j+1) - u j‖ ≤ C * z) ∧
      ∀ j < N,
        let A := connectionPeriod X w R h (u j) ((j:ℤ)-n)
        let Q := stiffness (support M) β (r.x (s+j))
        Control H (r.D (s+j)) Q ∧ Admissible L (r.D (s+j)) ∧
          Period.Valid L A ∧ Period.Close A (Damping.Transfer.physical Q (r.D (s+j))) (C*z)

theorem StoppedPeriods.toOld (h : StoppedPeriods X c w R 𝒱 e r H L C ν)
    (hc : c.out = Weights.Phase.outgoing c.short c.long e)
    (hl : c.Launched a R β w d ε x r) (ht : c.Stopped a R w ε r)
    (hd : ∀ i, d i = Real.sqrt β * γ (w i)) (hh : H ≤ L) (K : ℕ) :
    OldPeriods X w γ R 𝒱 c.short c.long e K M (c.reduced a R β w d r) L C ν := by
  refine ⟨Clock.Launched.reduced_det hl ht,?_⟩
  intro h₀ hm s n N z
  obtain ⟨u,hu,hv,hs⟩ := h h₀ hm
  let Q := fun j => Damping.Transfer.physical
    (stiffness (support M) β (r.x (s+j))) (r.D (s+j))
  refine ⟨u,Q,hu,hv,?_⟩
  intro j hj
  obtain ⟨hctrl,hD,hvalid,hclose⟩ := hs j hj
  have ha : c.center h₀ = s := by rw [Clock.center,hc,← common_middle]
  have hb : c.center (h₀+1) = s+N := by
    rw [Clock.center,hc,← common_middle,middle_next,inCut_next,outCut]
    simp only [N,n,s,Weights.Phase.outgoing,Nat.add_assoc]
  have h₁ : c.center h₀ ≤ s+j := ha.trans_le (Nat.le_add_right ..)
  have h₂ : s+j < c.center (h₀+1) := (Nat.add_lt_add_left hj s).trans_eq hb.symm
  have hend : s+j < c.N := h₂.trans_le (c.strict.monotone hm)
  refine ⟨hvalid,Damping.Transfer.physical_valid
    (hctrl.enlarge hh) hD,hclose,?_⟩
  intro i _
  have hunit : c.unit a R (s+j) = Damping.Waits.freq R a (h₀/4) := by
    rw [Clock.unit,Damping.Waits.nodeGen_of_edge c.short c.long c.out h₁ h₂]
  rw [Damping.Sparse.reduced_at_stop hl ht _ hend,hd,hunit]
  rfl

end Kirchhoff.Unified.Select
