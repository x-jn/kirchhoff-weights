module

public import Weights.ClusterForecastFace
public import Weights.ClusterForecastChart
public import Weights.ClusterForecastCost
public import Weights.ClusterForecastTrack

@[expose] public section

/-!
# Quantitative comparison on a return of the appended edge

Only the projected chart, the parameter estimate and the present
offset drift are needed. The loss and the transfer both read the
same stopped spectral arc.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open Cascade MeasureTheory Set Weights.Cluster Weights.Inverse
open Damping.Transfer.Modal (relative)
open Arc (PacketFace)
open Loss (modelGap)
open PacketLoss (law Alignment)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {D : Label → Param} {r : Label → ℝ} {b : Forecast.Packet.Scale D r}
    {g : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (fun j => b.ν j.val)}
    {a R α μ E H m ν w B C F G P η : ℝ} {U : ℕ → ℝ}
    {Y : c.State} {Z : c.SideValues} {T : Energy c.N}
    {κ : Loss.Compact} {u : Loss.Input} {L : ℕ → support (M+1) → ℝ}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {ω : Label → ℝ} {τ : ℕ → ℝ}
    {Q : Forecast.Parameter} {o : Forecast.Orbit Label}

local notation "e" => Fin.last M
local notation "I" => support (M+1)
local notation "A" => activeAt M
local notation "W" => c.trialWeight a R α U K
local notation "box₀" => c.trial a R α μ κ.leading u.J E U K Y Z T
local notation "flight₀" => c.center M + c.out M

variable {k : (c.trial a R α μ κ.leading u.J E U K Y Z T).box → ℕ →
      PacketLoss.Field D r (support (M+1)) → ℝ}
    {i j : c.Time (Fin.last M)}

local notation "s" => c.stamp e i

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem far_return
    (q : g.Trials (fun x : (box₀).box => x.val) k L H B C)
    (x : (box₀).box) (hj : j.val = i.val+1)
    (h : c.PacketPeriodic Q o φ a R μ H g.T m ν w P ω g.θ τ flight₀ s)
    (ha : PacketFace A (Damping.Arcs.ceiling H) g.T (τ s) w (g.θ (s+1)) ν (c.inputAxis e j)
      (law b I) b.β (phase (fun j : I => D j.val) (fun j => r j.val) (g.ρ s))
      (g.arc x.val (k x) s) (g.phaseTime x.val (k x) s))
    (hr : Ready a R α U c.short c.long K) (hμ : 0 < μ) (hm : 0 < m)
    (hl : Loss.Leading κ G P η)
    (hD : G * (u.J + P + (κ.radius a μ + 1)) ≤ u.D)
    (hC : newGain H g.T m ν F ≤ G)
    (hb : g.β = b.β)
    (hρ : g.ρ s = (Damping.Waits.freq R a (M/4))⁻¹)
    (hu : g.ρ s ≤ W s)
    (hω : ∀ l ∈ A, g.labelRate s l = relative a R (M/4) ω l)
    (hd : ∀ l ∈ A, g.labelDrag s l ≤ W s)
    (hY : ∀ l : c.Axis e, Y e i l = φ e i.val Q l)
    (hq : dist Q (g.sourceParams x.val (k x) e i) ≤ W s * (κ.radius a μ + 1))
    (ht : ∀ t ∈ Icc 0 g.T, |(reading (law b I) (retained (M+1) A) g.β
        (g.arc x.val (k x) s t)).1 - (g.sourceParams x.val (k x) e i).1| ≤
      driftPrice (Damping.Arcs.ceiling H) g.T F * g.ρ s) :
    Alignment b o (g.arc x.val (k x) s) A (g.phaseTime x.val (k x) s)
      (Stage.envelope κ.A u.D μ flight₀ W s) := by
  have hi : s < c.N := c.stamp_lt hj
  have hw : 0 ≤ W s := (hr.weight_pos ..).le
  have hg := new_gain_bounds (q := u) (f := flight₀) (j := s) (w := W) hl hr.apos hμ hw hD hC
  dsimp only at hg
  obtain ⟨hX,h₁,h₂,h₃,h₄⟩ := hg
  have hmark := q.start_mark x hi
  have hout : (c.inputAxis e j).val = c.omitted (s+1) := congrArg c.omitted (c.stamp_succ e hj)
  have hq' := hq.trans h₂
  rw [g.source_last _ _ _ hb] at hq'
  refine h.align (b := b) ha (c.inputAxis e i).property hout hm
    (q.sign s hi.le) hmark.1 hmark.2 hq' ?_ ?_ ?_ ?_ h₄
  · intro l hl'
    change |g.labelRate s l - _| ≤ _
    rw [hω l hl',sub_self,abs_zero]
    exact hw.trans h₃
  · exact fun l hl' => (hd l hl').trans h₃
  · intro l hl' hn
    have hy (d : c.Axis e) : ‖Y e i d - (h.y (c.label e i d) 0,h.u (c.label e i d) 0)‖ ≤
        P * (modelGap μ flight₀ s + W s) := by
      rw [hY]
      exact (h.chart e i rfl rfl d).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hρ.symm.trans_le hu)) hl.separation)
    exact (g.trial_chart x (k x) i hr u.hJ hy hl' hn).trans h₁
  intro t ht'
  have hd' := ht t ht'
  rw [g.source_last _ _ _ hb,hb] at hd'
  exact hd'.trans (new_drift ((q.scale x).unit s hi).le (hu.trans hX))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
