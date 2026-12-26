module

public import Unified.TrialBandBounds
public import Unified.ForecastTimerNominal
public import Damping.SpectralTrialControl
public import Weights.ClusterLaunch

@[expose] public section

/-!
# Uniform elapsed times of the packet stops

The aperture for a signed flight and the radius of the moving
reference are independently chosen. Both give lower bounds on the
same centre, so either ordering of the two radii is allowed.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors anchor)
open Kirchhoff.Weights.Old (transverse_cut visitPeriod duration_cut)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Weights.Cluster (Band Packets)
open Kirchhoff.Gevrey.Averaging (Admissible)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {μ : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {cl : Clock Bool p M} {τ w m : ℕ → ℝ}

theorem BandBounds.packet_window (b : BandBounds c)
    (hsel : s.Selected μ K z) (hτ : cl.Centers s.P (factors z) s.frame τ)
    {j : ℕ} (hj : j < cl.N) {d : ℝ} (hd : d ≤ s.d) :
    b.Z⁻¹ ≤ τ j - d ∧ τ j + d ≤ b.Z := by
  obtain ⟨e,i,k,rfl,hk⟩ := cl.locate hj
  have h₀ := transverse_cut (hsel.2.2.2.1.windows (cl.m.kind e)) s.cuts.pos i.val
  have h₁ : s.d ≤ τ (cl.stamp e i) - s.d := by rw [hτ e i k hk]; exact h₀.left
  have h₂ : τ (cl.stamp e i) + s.d ≤ s.D₀ := by rw [hτ e i k hk]; exact h₀.right
  have hroom := c.calibrated.room
  have hz := (b.guide hsel s.r le_rfl).factors
  have h₃ : s.δ ≤ τ (cl.stamp e i) - s.δ := by
    rw [Forecast.Native.nominal_timer hroom (zero_lt_one.trans s.grows) hz hτ e i (cl.stamp_lt hk),
      visitPeriod,duration_cut]
    exact (transverse_cut (hroom.windows (Fin.ofNat 4 e.val) _
      (mem_closedBall_self hroom.positive.le) _ (hz (e.val/4))) hroom.positive i.val).left
  exact ⟨b.small.trans (by linarith only [h₁,h₃,hd]),
    (add_le_add le_rfl hd).trans (h₂.trans (c.aperture.time.le.trans b.time))⟩

variable {D : support M → Weights.Cluster.Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : cl.PacketSystem D r ν} {X : Type*} [TopologicalSpace X]
    {f : X → cl.Path} {κ : X → ℕ → Packets D r → ℝ}
    {L : ℕ → support M → ℝ} {B C H : ℝ}

theorem BandBounds.packet_times (b : BandBounds c)
    (hsel : s.Selected μ K z) (hτ : cl.Centers s.P (factors z) s.frame τ)
    (q : g.Trials f κ L H B C) (hstop : g.Stops f τ w m κ)
    (hw : ∀ j < cl.N, w j ≤ s.d)
    (x : X) (j : ℕ) (hj : j < cl.N) :
    Admissible b.Z (g.phaseTime (f x) (κ x) j) := by
  obtain ⟨hl,hu⟩ := b.packet_window hsel hτ hj (hw j hj)
  exact q.window_time hstop x hj hl hu

end Damping.Clusters.Certified
