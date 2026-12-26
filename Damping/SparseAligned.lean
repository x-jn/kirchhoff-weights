module

public import Damping.TransferSample
public import Damping.TransferConstants
public import Damping.TransferTrial

@[expose] public section

/-!
# The trial period at an edge reading

The local aligned-path estimate involves the current deviation and
the clock radius. No sum over the rest of the orbit enters this bound.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four Room rates)
open Kirchhoff.Weights.Old (Period visitPeriod)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Sample Trial stamp flight)
open Damping.Transfer (aligned_period)
open Metric

variable {p M : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ D J R A L C T m Z ε κ Y : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ}
    {s : Sample c X b Q} {y : Run}

theorem point_track {ι : Type*} [DecidableEq ι] {F : Transfer.Modal.Trace ι}
    {G : Transfer.Modal.Guide ι Q} {S H : ℕ → ℝ} {w : ℕ → ℕ} {l u : ℕ}
    (h : Trial F G a R A L C T m J Z ε κ U S H w l)
    (hc : Transfer.Constants C T m J Y Z) (hu : u < l) :
    Period.Close (F.period u) (G.period F u (G.source u))
      (Y * (G.deviation u + radius a R U S H w u)) := by
  have ha := h.valid.full hu
  have hb := h.valid.box u hu
  have hact := ha.active (h.valid.active u hu) (h.valid.card u hu)
    (fun _ hi => (hb.active (h.valid.active u hu hi) hi).trans hb.bound)
  have hs := h.step _ hu
  have hclose := aligned_period (hs.aligned h.valid hu hc.chart) hact
    (hs.ideal.ideal_active (h.valid.card u hu)) hs.low hs.actualHit hs.idealHit
  exact hclose.mono (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc.align (add_nonneg hs.nonneg ha.scale))

theorem visit_at_last (h : Trial (runTrace c β ω γ y) (s.model δ) a R A L C T m J Z ε κ
      U c.short c.long c.out c.N)
    (hc : Transfer.Constants C T m J Y Z) (hr : Room X δ D)
    (hQ : Q ⊆ closedBall (β,E) δ) (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    {i k : c.Time (Fin.last M)} (hi : k.val = i.val+1) :
    let u := c.stamp (Fin.last M) i
    let d := Fin.ofNat 4 M
    let x := c.parameters β 1 s.z (Fin.last M) i
    Period.Close ((runTrace c β ω γ y).period u)
      (visitPeriod X d (x,rates a f g d (Profile.factors b (M/4))) i.val)
      (Y * ((s.model δ).deviation u + radius a R U c.short c.long c.out u)) := by
  intro u d x
  have hm : 4*(M/4)+d.val = M := by unfold d; rw [Fin.val_ofNat]; omega
  have hu : u < c.N := c.stamp_lt hi
  have h₁ : c.center (4*(M/4)+d.val) ≤ u := by
    rw [hm]
    exact (c.stamp_mem (Fin.last M) i).1
  have h₂ : u < c.center (4*(M/4)+d.val+1) := by rw [hm]; exact hu
  have hstamp : stamp c.short c.long c.out (4*(M/4)+d.val) u = i.val := by
    rw [hm,stamp,flight,show u = _ from c.stamp_eq (Fin.last M) i]
    change (↑(c.center M + (i.val + ↑(c.m.left (Fin.last M))).toNat) : ℤ) -
      ↑(c.center M + c.m.left (Fin.last M)) = i.val
    have := i.property.1
    omega
  have ht := (s.native hr hQ hz ω γ y).visit (j := M/4) (d := d) (h.step u hu) hu h₁ h₂
  have he : (s.model δ).source u = s.point (Fin.last M) i := s.q_at _ hi
  rw [hstamp] at ht
  have ht' := (point_track h hc hu).trans ht
  rw [add_zero,he] at ht'
  exact ht'

end Damping.Sparse
