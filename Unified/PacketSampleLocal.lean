module

public import Unified.PacketSampleMeasured
public import Unified.PacketSampleRow
public import Unified.PacketSampleJump
public import Weights.OldPath

@[expose] public section

/-!
# Signed-period control on an arbitrary packet edge

At a switch only the outgoing reading is used.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Set Metric

variable {p M : ℕ} [NeZero p] {a f g β E D δ C T J : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {cl : Clock Bool p M}

open Kirchhoff.Weights.Inverse
open MeasureTheory Kirchhoff.Weights.Cluster
namespace PacketSample

variable (s : PacketSample cl Z b Q)
variable {Ω : support M → Param} {r : support M → ℝ}
    {ν : ∀ l, Measure (Band (Ω l) (r l))} [∀ l, IsProbabilityMeasure (ν l)]
    (sys : cl.PacketSystem Ω r ν) (z : cl.Path) (κ : ℕ → Packets Ω r → ℝ)

open Damping.Arcs (ceiling)
open Clock (packetActive packetActive_eq)

set_option maxHeartbeats 420000 in
theorem close_at {τ : ℕ → ℝ} {d μ ε : ℝ}
    (hc : Calibrated Z δ D C sys.T J) (ha : 0 < a)
    (hQ : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hτ : cl.Centers P b s.frame τ)
    (hJ : ∀ q ∈ Q, J * dist q (β,E) ≤ d)
    (hY : s.Y = z.1) (hp : s.params = sys.sourceParams z κ) (hx : cl.Matches z)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1)
    (h : sys.faceAt z κ e i k (ceiling C) (τ (cl.stamp e i)) d μ)
    (hv : 0 ≤ sys.sampleV z κ (cl.stamp e i) (cl.omitted (cl.stamp e i)) 0)
    (hg : s.gap e i ≤ ε)
    (hr : ∀ l ∈ activeAt e.val,
      |sys.labelRate (cl.stamp e i) l - localFreq a f g b e.val l| ≤ ε)
    (hd : ∀ l ∈ activeAt e.val, sys.labelDrag (cl.stamp e i) l ≤ ε)
    (ho : ∀ t ∈ Icc 0 sys.T,
      |(reading ν (packetActive e) sys.β (sys.arc z κ (cl.stamp e i) t)).1 -
        (sys.sourceParams z κ e i).1| ≤ ε) :
    let j := Fin.ofNat 4 e.val
    Period.Close (sys.phasePeriod z κ (cl.stamp e i))
      (visitPeriod Z j (s.params e i,rates a f g j (Profile.factors b (e.val/4))) i.val)
      (alignmentPrice (ceiling C) sys.T μ * (samplePrice (ceiling C) (2*δ) * ε)) := by
  have hh := s.visit_regular hc hQ hz e hk
  have hw := s.visit_inside hc ha hQ hz hτ hJ e hk
  have he : (s.point e i).val = sys.sourceParams z κ e i := by
    change s.params e i = _
    rw [hp]
  have hq : Arcs.energy (activeAt e.val) (s.point e i).val.1 h.signal.x h.signal.v 0 =
      (s.point e i).val.2 := by
    rw [he,sys.sourceParams_eq,packetActive_eq]
    exact h.energy_reading 0
  have h₀ := s.visit_entry e i
  have h₁ := s.visit_exit e hk
  dsimp only at h₀ h₁
  have h₂ : (s.visitRow e i).place (s.visitRow e i).exit = (cl.inputAxis e k).val := h₁
  have hc' := hh.measured_close (s.visit_active e i) (s.point e i)
    h.active (σ := sys.θ (cl.stamp e i+1)) (m := μ) (S := sys.phaseTime z κ (cl.stamp e i))
    (by rw [h₂]; exact h.hit) hw
    (by rw [h₀]; exact sys.sample_position z κ (cl.stamp_le e i))
    (by rw [h₀]; exact hv) hq ((norm_nonneg (s.Y e i - s.refState e i)).trans hg)
    (fun l hl => by rw [s.visit_rate ha e i hl]; exact hr l hl) hd
    (fun l hl hn => by
      rw [h₀] at hn
      exact (s.visit_chart sys z κ ha hY hx e i hl hn).trans hg)
    (fun t ht => by
      change |h.signal.c t - Arcs.mass (activeAt e.val) h.signal.x t - (s.point e i).val.1| ≤ ε
      rw [h.offset_reading,← packetActive_eq,he]
      exact ho t ht)
  have H := hc'.trans (rowAt_close hc s.frame hQ (s.point e i) hz e i)
  rw [add_zero] at H
  exact H

end PacketSample
end Damping.Transfer.Modal
