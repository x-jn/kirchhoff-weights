module

public import Unified.InverseIdealClock
public import Unified.InverseIdealNear
public import Unified.InverseIdealSlots
public import Unified.InverseShot

@[expose] public section

/-!
# The exact active readings for both kinds of ideal comparison

The parameter q can be the fixed nominal pair or the frozen parameter
at a trial reading. Membership is checked in the joint neighborhood,
so the comparison uses the same event in either case.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Damping.Arcs Set

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E δ D μ H T d ν R S : ℝ} {B : Fin 4 → Return}
    {y : Key → Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y T₀}
    {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {τ : ℕ → ℝ} {Y V : Label → ℝ → ℝ}
    {e : Fin M} {i j : c.Time e} {q : ℝ × ℝ} {z : c.Axis e → ℝ × ℝ}

def Sources (P : CutAssembly.System a f g β E y T₀) (b : Values p)
    (hf : ∀ r, (P r).b.frame = CutFrame.frame r) (R : ℝ) : Prop :=
  ∀ k : K p Bool,
    Ideal.Domain (signedCut P k) (base β E a f g b k) (signedPath P b hf k) R


theorem selected_sources (hc : CutAssembly.selectedFamily P B δ D μ b hf) :
    ∃ R : ℝ, 0 < R ∧ Sources P b hf R :=
  Ideal.finite_domain (b := signedCut P) (p := base β E a f g b) (x := signedPath P b hf)
    (fun k => (hc.continued k).inside)

theorem selected_readings
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ) (hsrc : Sources P b hf R) (hτ : c.Centers P b hf τ)
    (hj : j.val = i.val+1)
    (hq : dist q (β,E) ≤ R) (hz : ‖z-signedPath P b hf (c.m.kind e) i.val‖ ≤ R)
    (h : Bounded (activeAt e.val) q.1 H T 0 0 (localFreq a f g b e.val) 0 Y V)
    (hi : sample (activeAt e.val) Y V 0 = Damping.Arcs.start (c.inputAxis e i) 1 q.1 q.2
      (ActiveSlots.pad (c.retainActive e i) z))
    (hs : Hit T (τ (c.stamp e i)) d 1 ν (localFreq a f g b e.val (c.inputAxis e j).val)
      (Y (c.inputAxis e j).val) (V (c.inputAxis e j).val) S)
    (α : ℝ) :

    let k := c.m.kind e
    let a' := activeParameter a f g b k q
    let cut := signedCut P k
    S = cut.time (Cut.tag i.val) (a',z) ∧
    cut.F a' i.val z = Arc.readSlots (c.retainActive e j) (sample (activeAt e.val) Y V S) ∧
    ∀ l, UniformInverse.Profile.weight α (Wiring.external I k) i.val l < 1 →
      rowTransfer cut (CutFrame.axis (EdgeTypes.phase k)) (Cut.tag i.val) l a' z =
        Oop 0 (curve (activeAt e.val) q.1 T Y)
          (localFreq a f g b e.val (c.retainActive e i l).val) S := by
  intro k a' cut
  have hz' := hsrc k i.val a' ((activeParameter_dist a f g b k _ _).trans_le hq) z hz
  let u := CutFrame.axis (EdgeTypes.phase (c.m.kind e))
  have hl : Ideal.low (c.activeAxis e) (r k) (t k) (i.val+1) = c.inputAxis e j := by
    rw [← hj]
    exact c.activeAxis_low e j
  have ht : S = cut.time (Cut.tag i.val) (a',z) := by
    refine Ideal.stopped_time (u := u) (e := c.activeAxis e)
      (η := localFreq a f g b e.val) (y := Y) (w := V) (ν := ν)
      (hc.frame k) (c.activeAxis_rate ha f g b e) (hc.windows k) hδ hd hz' h ?_ ?_
    · unfold u
      rw [c.activeAxis_low,c.activeAxis_chart]
      exact hi
    · rw [hl,← hτ e i j hj]
      exact hs

  have hin : sample (activeAt e.val) Y V 0 =
      Damping.Arcs.start (Ideal.low (c.activeAxis e) (r (c.m.kind e)) (t (c.m.kind e)) i.val)
        1 q.1 q.2 (Ideal.chart (c.activeAxis e) u i.val z) := by
    unfold u
    rw [c.activeAxis_low,c.activeAxis_chart]
    exact hi
  have hh := Ideal.readings (u := u) (p := a') (x := z) (e := c.activeAxis e)
    (η := localFreq a f g b e.val) (hc.frame k) h (c.activeAxis_rate ha f g b e)
    hin hs.mem ht α (Wiring.external I k)
  unfold u at hh
  rw [← hj,c.activeAxis_input,c.activeAxis_input] at hh
  exact ⟨ht,hh⟩

end Kirchhoff.Unified.Stage.Restore.Clock
