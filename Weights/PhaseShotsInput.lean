module

public import Weights.PhaseShotsState
public import Unified.ForecastSource

@[expose] public section

/-!
# Input of the prediction at a stage

The additional estimates on an old shot are the pointwise loss bound
and the removal estimates on the retained modes. Their projection to
the forecast uses the actual terminal state and the actual loss array
of that shot. At stage zero the support is empty.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.History

open Cascade Cascade.Directions Unified Unified.Stage
open Cascade.MarkedFrames (Block)
open Cascade.EdgeTypes (I)

variable {σ : Type} {p : ℕ} [NeZero p]
    {a R β α μ E d T : ℝ} {γ : ℝ → ℝ} {idx : Modes}
    {V S H : ℕ → ℝ} {M K : ℕ} {q : Passive.Constants} {Y : ℝ}

local notation "Hist" => History σ p a R β α μ E d T γ S H idx

structure Adequate (q : Passive.Constants) (Y : ℝ) (V : ℕ → ℝ) (K : ℕ)
    (x : Hist M) : Prop where
  charges : ∀ j < middle S H x.extras M, 0 ≤ x.losses j ∧
    x.losses j ≤ Y * radius a R V S H (outgoing S H x.extras) j
  removed : ∀ i ∈ Forecast.oldLabels K M, Forecast.Removed q a R α β (γ (carrier idx i))
    S H (outgoing S H x.extras) M i.1 (x.terminal.z i)

theorem Adequate.input {x : Hist M} (h : Adequate q Y V K x)
    (he : ∀ j, x.extras j ≤ width K) :
    Forecast.Input q a R α β E Y V S H (carrier idx) γ (outgoing S H x.extras)
      K (width K) M x.losses x.terminal :=
  ⟨common_allowed S H he,x.energy,h.charges,x.small,h.removed⟩

theorem Adequate.of_input {x : Hist M} {W : ℕ}
    (h : Forecast.Input q a R α β E Y V S H (carrier idx) γ (outgoing S H x.extras)
      K W M x.losses x.terminal) :
    Adequate q Y V K x := ⟨h.charges,h.removed⟩

theorem Adequate.empty (q : Passive.Constants) (Y : ℝ) (V : ℕ → ℝ) (K : ℕ) :
    Adequate q Y V K (.empty : Hist 0) := by
  constructor
  · simp [middle]
  · simp

theorem initial (x : Hist 0) :
    x.extras = 0 ∧ x.losses = 0 ∧ x.terminal.energy = E ∧
    (∀ i : Label, x.terminal.z i = 0) ∧ x.transfer = fun _ _ => 1 := by
  cases x
  exact ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

theorem adequate_initial (q : Passive.Constants) (Y : ℝ) (V : ℕ → ℝ) (K : ℕ)
    (x : Hist 0) : Adequate q Y V K x := by
  cases x
  exact Adequate.empty _ _ _ _

theorem input_initial (q : Passive.Constants) (Y : ℝ) (V : ℕ → ℝ) (K : ℕ)
    (x : Hist 0) :
    Forecast.Input q a R α β E Y V S H (carrier idx) γ (outgoing S H x.extras)
      K (width K) 0 x.losses x.terminal :=
  (adequate_initial q Y V K x).input (by rw [(initial x).1]; exact fun _ => Nat.zero_le _)

section Solved

variable {e : ℕ → ℕ} {tag : ℕ → σ}
    {P Q : Trial.Active.Periods (EdgeTypes.S (p := p) (σ := σ))}

local notation "clk" => clockAt p (M+1) S H e tag

theorem Adequate.of_signed {Z : (clk).State} {A : Inverse.Bands (clk).m EdgeTypes.S}
    (y : OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag)
    (hline : Inverse.OnLines (clk).m I P Q A Z y.z.1)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hw : Schedule a R V S H) (hα : 0 < α) (he : ∀ j, e j ≤ width K)
    (hc : ∀ j < (clk).N, 0 ≤ (clk).cost a R (drag β γ idx) y.r j ∧
      (clk).cost a R (drag β γ idx) y.r j ≤ Y * radius a R V S H (outgoing S H e) j)
    (hz : ∀ b : (clk).Slot, b.future = true → (clk).slotLabel b ∈ Forecast.oldLabels K (M+1) →
      ‖b.active y.z.1‖ ≤ q.E * Real.exp (-α * (Damping.Waits.incoming S H (b.edge.val+1):ℝ)))
    (hband : ∀ b : (clk).Slot, b.future = true → (clk).slotLabel b ∈ Forecast.oldLabels K (M+1) →
      let U := (clk).transfer a R β (carrier idx) (drag β γ idx) y.r b
      ∃ (o : ℕ) (f : ℕ → ℝ), b.inner ≤ o ∧ o ≤ (clk).N ∧
        b.product A = adjugate (travel U b.inner o) ∧
        Passive.FutureData U y.r.D f (b.vector P Q) b.inner o (clk).N q.B q.c α
          (S ((clk).slotLabel b).1)) :
    Adequate q Y V K (.solved e tag y : Hist (M+1)) := by
  apply Adequate.of_input (W := width K)
  exact Forecast.from_signed_stage (γ := γ) (ω := carrier idx) y.equations hline hl hr
    y.ε y.first y.small hw hα (common_allowed _ _ he) hc hz hband

end Solved
end Kirchhoff.Weights.Phase.History
