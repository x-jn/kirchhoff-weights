module

public import Weights.ClusterForecastFar
public import Weights.ClusterForecastWeights
public import Weights.ClusterForecastDrift
public import Unified.StageChoice

@[expose] public section

/-!
# Both comparison regimes for a single step of a packet trial

All coordinates come from the measured clock. The nominal orbit is
used only for a return away from the transition.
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
    {a R α μ E H m ν w B C F G P η J V F' : ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ}
    {Y : c.State} {Z : c.SideValues} {T : Energy c.N}
    {κ : Loss.Compact} {u : Loss.Input} {L : ℕ → support (M+1) → ℝ}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {ω : Label → ℝ} {τ : ℕ → ℝ}
    {Q : Forecast.Parameter} {o : Forecast.Orbit Label}

local notation "e" => Fin.last M
local notation "I" => support (M+1)
local notation "A" => activeAt M
local notation "W" => c.trialWeight a R α U K
local notation "box₀" => c.trial a R α μ κ.leading J E U K Y Z T
local notation "flight₀" => c.center M + c.out M

variable {k : (c.trial a R α μ κ.leading J E U K Y Z T).box → ℕ →
      PacketLoss.Field D r (support (M+1)) → ℝ}
    {i j : c.Time (Fin.last M)}

local notation "s" => c.stamp e i

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem marked_phase
    (q : g.Trials (fun x : (box₀).box => x.val) k L H B C)
    (stop : g.Stops (fun x : (box₀).box => x.val) τ (fun _ => w) (fun _ => ν) k)
    (x : (box₀).box) (hj : j.val = i.val+1)
    (h : modelGap μ flight₀ s < η →
      Nonempty (c.PacketPeriodic Q o φ a R μ H g.T m ν w P ω g.θ τ flight₀ s))
    (ho : o.Regular V)
    (hα : α ≤ R) (hr : Ready a R α U c.short c.long K)
    (hbox : Forecast.EdgeBox a R b.β F F' H U c.short c.long ω γ M)
    (hμ : 0 < μ) (hm : 0 < m) (hH : 2 ≤ H)
    (hl : Loss.Primary κ a H g.T m ν V P η G)
    (hD : G * (u.J + P + (κ.radius a μ + 1)) ≤ u.D)
    (hC : newGain H g.T m ν F ≤ G)
    (hU : newCompact H g.T V ≤ κ.U) (hT : g.T ≤ κ.T) (hJ : J = u.J)
    (hb : g.β = b.β)
    (hρ : g.ρ s = (Damping.Waits.freq R a (M/4))⁻¹)
    (hω : ∀ l ∈ A, g.labelRate s l = relative a R (M/4) ω l ∧
      g.labelDrag s l = Damping.Transfer.Modal.decay a R b.β (M/4) ω γ l)
    (hd : ∀ l, D l = spectralParam b.β γ (ω l))
    (hf : ∀ l, r l = Damping.Waits.freq R a l.1)
    (hs : ∑ l : I, r l.val * Damping.Waits.cutoff α c.short l.val.1 ≤ 1)
    (hY : ∀ l : c.Axis e, Y e i l = φ e i.val Q l)
    (hq : dist Q (g.sourceParams x.val (k x) e i) ≤ W s * (κ.radius a μ + 1)) :
    Alignment b o (g.arc x.val (k x) s) A (g.phaseTime x.val (k x) s)
      (Stage.envelope κ.A u.D μ flight₀ W s) := by
  subst J
  have h₀ : |g.ρ s| ≤ 1 := by
    rw [hρ,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hbox.unit _)))]
    exact inv_le_one_of_one_le₀ (hbox.unit _)
  have hf₀ (l) (hl' : l ∈ A) : |g.labelRate s l| ≤ H := by
    rw [(hω l hl').1]
    exact (last_active_bounds (c := c) hbox hl').1
  have hd₀ (l) (hl' : l ∈ A) : g.labelDrag s l ∈ Icc 0 H := by
    rw [(hω l hl').2]
    exact (last_active_bounds (c := c) hbox hl').2.1
  have ha := q.last_face stop x hj hb hH h₀ hf₀ hd₀
  have hw : 0 ≤ W s := (hr.weight_pos ..).le
  rcases le_or_gt η (modelGap μ flight₀ s) with hg|hg
  · obtain ⟨ht,he⟩ := hl.leading.near (q := u) hw hg
    obtain ⟨h₁,h₂,h₃⟩ := newCompact_le hU
    exact Alignment.uniform (M := M) ha ho hT hl.duration h₂ h₁ h₃ hl.amplitude ht he
  have hstep := last_step_weight (c := c) hr hj
  obtain ⟨hmark⟩ := h hg
  refine q.far_return x hj hmark ha hr hμ hm hl.leading hD hC hb hρ
    (hρ.trans_le hstep.2) (fun l hl' => (hω l hl').1) ?_ hY hq ?_
  · intro l hl'
    rw [(hω l hl').2]
    exact (last_active_bounds (c := c) hbox hl').2.2.trans hstep.1
  exact q.last_drift x hj (c.matches_box c.trial_anchored x)
    (c.small_box x (fun _ _ => rfl)) hr hbox hα
    (fun l => hd l.val) (fun l => hf l.val) ((le_abs_self _).trans h₀) hs

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
