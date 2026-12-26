module

public import Unified.PacketLossMeasured
public import Unified.PacketLossRoute
public import Unified.PacketLossTrial

@[expose] public section

/-!
# The actual stopped charge compared with the appended forecast

The common middle is included, while the terminal node has no
outgoing charge. All packets use the source clock throughout.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label activeAt supportAt)
open Weights.Cluster (Param)
open Forecast (Orbit Parameter inClock)
open Forecast.Packet (Scale State Slice newMass retainedPoint trajectory leg forecastLoss)
open Damping.Waits (cutoff incoming edgeSteps middle_succ err)
open Finset Restore

variable {p K M W : ℕ} [NeZero p] {τ : Type} {c : Clock τ p (M+1)}
    {a R α μ E β F L H B C B₀ Z A J η G D X : ℝ} {U : ℕ → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {σ : Label → Param}
    {b : Scale σ (scales a R)} {v : State σ (scales a R)}
    {g : c.PacketSystem (fun i => σ i.val) (fun i => scales a R i.val)
      (law b (support (M+1)))}
    {Y : c.State} {Z₀ : c.SideValues} {T : Weights.Inverse.Energy c.N}
    {Δ : ℕ → support (M+1) → ℝ}
    {Q : Set Parameter} {P P' : Parameter → Orbit Label} {κ : Loss.Compact}

local notation "e" => Fin.last M
local notation "W₀" => c.trialWeight a R α U K
local notation "box₀" => c.trial a R α μ A J E U K Y Z₀ T
local notation "p₀" => inClock a M M P
local notation "p₁" => inClock a M (M+1) P'
local notation "S₀" => trajectory b p₀ p₁ v (c.out M)
local notation "o₀" => leg b p₀ p₁ v (c.out M)
local notation "δ₀" => err U R a (M/4)
local notation "I₀" => support (M+1)

variable {s : ℕ} {δ ψ : ℝ}

private theorem actual_le {x y v z : ℝ} (h : x = y) (h' : |y - v| ≤ z) :
    |x - v| ≤ z := h.symm ▸ h'

set_option warningAsError true in
set_option maxHeartbeats 360000 in
theorem charge
    {k : (box₀).box → ℕ → Slice σ (scales a R) I₀ → ℝ}
    (q : g.Trials (fun t : (box₀).box => t.val) k Δ H B C)
    (t : (box₀).box) (hs : s ∈ Ico (c.center M) c.N)
    (hb : Forecast.Packet.Frame b a R β K M ω γ)
    (hf : Forecast.EdgeBox a R β F L H U c.short c.long ω γ M)
    (hr : Ready a R α U c.short c.long K) (hα : α ≤ R) (hR : 2 ≤ R)
    (hm : Loss.Moments a R α ψ c.short)
    (h : Forecast.Packet.Model a R α β E F D Z η U c.short c.long K W M b Q P P' v)
    (hn : c.out M ∈ Icc (incoming c.short c.long M) (incoming c.short c.long M+W))
    (hP : Forecast.Marked P Q M G X) (hP' : Forecast.Marked P' Q (M+1) G X)
    (hβ : b.β = g.β) (hρ : b.ρ = g.ρ s)
    (hu : Damping.Arcs.ceiling H ≤ D) (hd : g.T ≤ D)
    (hB : 2 * H + 4 ≤ B₀) (ha : a ≤ B₀)
    (hk : Bounds κ D B₀) (hH : D ≤ κ.U^2)
    (hZ : ∀ d : c.Slot, ∀ u : d.Local c.N, c.center M ≤ d.index u →
      Z₀ d u = retainedPoint b (S₀ (d.index u - c.center M)) (c.slotLabel d))
    (hh : newMass b I₀ (S₀ (s-c.center M)) (g.error t.val (k t) s) ≤ W₀ s)
    (he : W₀ s ≤ δ)
    (hal : Alignment (I := I₀) b (o₀ (s-c.center M)) (g.arc t.val (k t) s)
      (activeAt M) (g.phaseTime t.val (k t) s) δ) :
    |g.cost t.val (k t) s - forecastLoss b p₀ p₁ v (c.out M) (s-c.center M)| ≤
      κ.multiplier * δ₀ * δ + passiveTail a R α κ.recent c.short (M/4) (omitted K M) := by
  have hi := (mem_Ico.mp hs).2
  obtain ⟨hp,hc,hS⟩ := forecast_data (c := c) (s := s) h hn hP hP' hi.le
  have h₀ : Initial b (S₀ (s-c.center M)) (g.arc t.val (k t) s)
      (g.point t.val (k t) s) (g.error t.val (k t) s) α B₀ (W₀ s) c.short := by
    obtain ⟨i,rfl⟩ := last_time (c := c) hs
    exact trial_entry (b := b) (g := g) (S := S₀) (k := k) q t i hi hB h.old hZ hS hh
  have hw := trial_window (b := b) (g := g) (k := k) (i := s) q t hi hβ hρ hu hd
  have h₂ : 2 ≤ B₀ := by linarith only [hB,hf.one]
  have haux := h₀.samples (p := o₀ (s-c.center M)) hb hf hr hα hR h.data hm hw hp hc hal
    (hr.weight_pos ..).le he h₂ ha
  exact actual_le (trial_cost (b := b) g t.val (k t) hρ)
    (physical_step (t := S₀ (s-c.center M)) (p := o₀ (s-c.center M))
      (z := g.arc t.val (k t) s) hb hr hm hk hH haux)

end Kirchhoff.Unified.Stage.PacketLoss
