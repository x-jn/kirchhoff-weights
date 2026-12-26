module

public import Weights.ClusterForecastInitial
public import Damping.SpectralOldPacket
public import Damping.SpectralOldTerminal

@[expose] public section

/-!
# The incoming transfer before the appended edge

These data depend only on the old prefix and the initial centre of
the uncorrected trial. An empty retained set at the very first edge
does not require a dummy packet solution.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade Set Weights.Cluster MeasureTheory
open Stage Stage.Restore Stage.Restore.Clock.PacketSystem

variable {D : Label → Param} {r : Label → ℝ}

def Origins (b : Scale D r) (s : State D r) (I : Finset Label)
    (F C L : ℝ) (ρ W : ℕ → ℝ) (A : ℕ) (z : Label → Pair)
    (T : ℕ → ℝ) (d : ℕ → ℝ → ℝ) : Prop :=
  ∃ (T₀ : ℕ → ℝ) (d₀ : ℕ → ℝ → ℝ) (z₀ : Label → Pair)
    (h : Physical F A T₀ d₀),
    (∀ j ∈ b.old, ∀ q : Band (D j) (r j),
      s.z j q = transfer (h.regular ρ) q A (z₀ j)) ∧
    (∀ j ∈ I, j ∈ b.old → ‖z₀ j‖ ≤ C ∧ ‖z j - z₀ j‖ ≤ L * W 0) ∧
    ∀ i < A, ∀ t ∈ Icc 0 (min (T i) (T₀ i)),
      |T i - T₀ i| + |d i t - d₀ i t| ≤ L * W i

theorem Origins.empty {b : Scale D r} (h : b.old = ∅) (s : State D r)
    (I : Finset Label) (F C L : ℝ) (ρ W : ℕ → ℝ)
    (z : Label → Pair) (T : ℕ → ℝ) (d : ℕ → ℝ → ℝ) :
    Origins b s I F C L ρ W 0 z T d := by
  have h₀ : Physical F 0 0 0 :=
    ⟨fun _ => le_rfl,fun _ => continuousOn_const,
      fun _ hi => False.elim (Nat.not_lt_zero _ hi),
      fun _ hi => False.elim (Nat.not_lt_zero _ hi),
      fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  exact ⟨0,0,0,h₀,fun _ hj => False.elim (Finset.notMem_empty _ (h ▸ hj)),
    fun _ _ hj => False.elim (Finset.notMem_empty _ (h ▸ hj)),fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

variable {σ σ₀ : Type} {n n₀ M K : ℕ} [NeZero n] [NeZero n₀]
    {c : Clock σ n (M+1)} {c₀ : Clock σ₀ n₀ M}
    {a R α H B C F G P L : ℝ} {U ρ : ℕ → ℝ}

local notation "I" => support (M+1)
local notation "I₀" => support M

variable {b : Scale D (fun j : Label => Damping.Waits.freq R a j.1)}
    {g : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R a j.val.1) (fun j => b.ν j.val)}
    {g₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R a j.val.1) (fun j => b.ν j.val)}
    {X : Type*} [TopologicalSpace X] {z₀ : X → c₀.Path}
    {k₀ : X → ℕ → Slice D (fun j : Label => Damping.Waits.freq R a j.1) (support M) → ℝ} {L₀ : ℕ → (support M) → ℝ}
    {z : c.Path} {k : ℕ → Slice D (fun j : Label => Damping.Waits.freq R a j.1) (support (M+1)) → ℝ}

set_option autoImplicit false in
set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem Origins.extend (q : g₀.Trials z₀ k₀ L₀ H B C) (x : X)
    (hu : (c₀.packetPath (z₀ x) (k₀ x)).Agreement g₀.elastic g₀.damping g₀.time
      (c₀.marked g₀.start) g₀.θ c₀.N)
    (h : OldHistory (b := a) (R := R) (D := D) (ν := b.ν)
      g₀ g α U K P G L (z₀ x) z (k₀ x) k)
    (hb : b.old ⊆ I₀) (hc : c₀.N = c.center M) (hT : g₀.T ≤ F)
    (hF : Damping.Arcs.ceiling H ≤ F) (hr : ∀ i < c.center M, g₀.ρ i = ρ i)
    (E : ℝ) :
    Origins b (initial b I₀ (g₀.arc (z₀ x) (k₀ x) c₀.N 0) E) I F C L ρ
      (c.trialWeight a R α U K) (c.center M) (g.seedAt z k)
      (g.phaseTime z k) (g.phaseField z k) :=
  ⟨g₀.phaseTime (z₀ x) (k₀ x),g₀.phaseField (z₀ x) (k₀ x),g₀.seedAt (z₀ x) (k₀ x),
    q.physical x hc.ge hT hF,
    fun j hj v => by
      rw [initial_in hb hj]
      conv_lhs => rw [hc]
      exact q.terminal_transfer x hu hc.ge hc.ge hT hF hr ⟨j,hb hj⟩ v,
    fun j hj _ => ⟨q.seedAt_bound x j,h.seed j hj (g₀.start.trans_eq hc)⟩,
    fun i hi => h.overlap i hi⟩

end Kirchhoff.Unified.Forecast.Packet
