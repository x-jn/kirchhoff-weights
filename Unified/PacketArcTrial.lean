module

public import Unified.PacketArcView
public import Unified.PacketSampleSource
public import Unified.RestoreSlices
public import Weights.ClusterLaunch
public import Weights.ClusterAligned
public import Damping.SpectralTrialControl

@[expose] public section

/-!
# The measured packet face on an actual clock edge

This identifies the output of a stopped signal with the report
passed to the inverse theorem, including the change of active slots
at a switch.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster Arc
open Damping.Arcs (Active)
open scoped Classical

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

abbrev faceAt (e : Fin M) (i j : c.Time e) (H τ u m : ℝ) :=
  PacketFace (activeAt e.val) H g.T τ u (g.θ (c.stamp e i+1)) m (c.inputAxis e j)
    ν g.β (Weights.Cluster.phase D r (g.ρ (c.stamp e i))) (g.arc z κ (c.stamp e i))
      (g.phaseTime z κ (c.stamp e i))

omit [∀ j, IsProbabilityMeasure (ν j)] in
theorem marked_input (e : Fin M) (i : c.Time e) :
    (c.inputAxis e i).val = (c.marked g.start (c.stamp e i)).val :=
  (c.marked_val g.start (c.stamp_le e i)).symm

omit [∀ j, IsProbabilityMeasure (ν j)] in
theorem chartAt (hz : c.Matches z) (e : Fin M) (i : c.Time e)
    (hA : activeAt e.val ⊆ support M) :
    ChartAt (c.marked g.start (c.stamp e i)) (c.inputAxis e i) (labelIndex hA)
      ((c.packetPath z κ).base (c.stamp e i))
      (ActiveSlots.pad (c.retainActive e i) (z.1 e i)) := by
  rw [← c.activeChart_eq hz]
  exact ⟨c.packetPath_zero g.start z κ (c.stamp_le e i),fun _ _ => rfl⟩

theorem initialPoint (n : ℕ) : central (g.arc z κ n 0) = g.point z κ n :=
  (c.packetPath z κ).central_initial g.elastic g.damping g.time (c.marked g.start) g.θ n

theorem face_report {H τ u m : ℝ} (e : Fin M) {i j : c.Time e} (hj : j.val = i.val + 1)
    (h : g.faceAt z κ e i j H τ u m) :
    c.report (g.response z κ) e i = h.signal.reads (c.retainActive e j) := by
  funext k
  rw [c.report_eq (g.response z κ) e hj,h.reads]
  exact g.response_apply z κ (c.stamp e i) (labelIndex h.included (c.retainActive e j k))


theorem face_receives {H τ u m : ℝ} (hz : c.Matches z)
    (e : Fin M) {i j : c.Time e} (hj : j.val = i.val + 1)
    (h : g.faceAt z κ e i j H τ u m) :
    h.signal.receives (c.retainActive e i) (z.1 e i) :=
  h.receives (c.slots 0 e hj) (g.marked_input e i) (g.chartAt z κ hz e i h.included)
    (θ := g.θ (c.stamp e i)) (E := c.energyAt z (c.stamp e i))
    (f := g.error z κ (c.stamp e i)) (g.initialPoint z κ _)

variable {g} {X : Type*} [TopologicalSpace X] {z : X → c.Path}
    {κ : X → ℕ → Packets D r → ℝ} {H B C K : ℝ}
    {L : ℕ → support M → ℝ} {τ u m : ℕ → ℝ}

theorem Trials.face_of_active (q : g.Trials z κ L H B C) (stop : g.Stops z τ u m κ)
    (x : X) (e : Fin M) {i j : c.Time e} (hj : j.val = i.val + 1)
    (ha : Active (activeAt e.val) K g.T (g.labelRate (c.stamp e i))
        (g.labelDrag (c.stamp e i))
        (g.signalField (z x) (c.stamp e i) (g.error (z x) (κ x) (c.stamp e i)))
        (g.signalX (z x) (c.stamp e i) (g.error (z x) (κ x) (c.stamp e i)))
        (g.signalV (z x) (c.stamp e i) (g.error (z x) (κ x) (c.stamp e i)))) :
    g.faceAt (z x) (κ x) e i j K (τ (c.stamp e i)) (u (c.stamp e i)) (m (c.stamp e i)) := by
  have hi : c.stamp e i < c.N := (c.stamp_succ e hj).symm.trans_le (c.stamp_le e j)
  refine ⟨active_subset e.isLt,
    g.curve_solves (z x) (c.stamp e i) (g.error (z x) (κ x) (c.stamp e i)),ha,?_,?_⟩
  · rw [g.marked_input e j,c.stamp_succ e hj,byLabel_apply,byLabel_apply,byLabel_apply]
    exact q.hit stop x hi
  intro j hj
  let k : support M := ⟨j,active_subset e.isLt hj⟩
  change 0 < byLabel (rate (Weights.Cluster.phase D r (g.ρ (c.stamp e i)))) k.val
  rw [byLabel_apply]
  exact mul_pos (q.frequency k) ((q.scale x).unit _ hi)


theorem Trials.face (q : g.Trials z κ L H B C) (stop : g.Stops z τ u m κ)
    (x : X) (e : Fin M) {i j : c.Time e} (hj : j.val = i.val + 1)
    (hH : 2 ≤ H) (hr : |g.ρ (c.stamp e i)| ≤ 1)
    (hρ : ∀ k ∈ activeAt e.val, |g.labelRate (c.stamp e i) k| ≤ H)
    (hd : ∀ k ∈ activeAt e.val, g.labelDrag (c.stamp e i) k ∈ Icc 0 H) :
    g.faceAt (z x) (κ x) e i j (Damping.Arcs.ceiling H)
      (τ (c.stamp e i)) (u (c.stamp e i)) (m (c.stamp e i)) := by
  have hi : c.stamp e i < c.N := (c.stamp_succ e hj).symm.trans_le (c.stamp_le e j)
  have hc : (activeAt e.val).card ≤ 3 := by rw [active_card]; split <;> decide
  have hl := (c.inputAxis e i).property
  rw [g.marked_input e i] at hl
  have hm := q.reserve x _ hi
  exact q.face_of_active stop x e hj (g.envelope (q.window x) hi (q.sign _ hi.le)
    (δ := 0) (by simpa using hm) (q.inside x _ hi.le) hH (active_subset e.isLt)
    hc hl hr hρ hd (ε := fun k => tolerance (r k) + ‖c.read (c.stamp e i) k.val (z x)‖)
    (fun k _ => le_add_of_nonneg_left (tolerance_pos _).le)
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))).1

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
