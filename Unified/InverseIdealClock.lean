module

public import Unified.InverseIdealGate
public import Unified.InverseIdealAxes
public import Unified.RestoreGates
public import Kirchhoff.Cascade.FarFamily

@[expose] public section

/-!
# Common physical gates for a selected family

Only the center time depends on the chronological step. The opening
width, source margin and arrival speed are common to the full family.
The source margin is retained also at the very last reading.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Weights.Old Damping.Arcs

variable {p M : ℕ} [NeZero p] (c : Clock Bool p M)
    {a f g β E δ D μ H ξ T d ν : ℝ} {B : Fin 4 → Return}
    {y : Key → Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y T₀}
    {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}

theorem timed (q : ∀ e : Fin M, c.Time e → ℝ) :
    ∃ τ : ℕ → ℝ, ∀ e (i j : c.Time e), j.val = i.val+1 → τ (c.stamp e i) = q e i := by
  have h (s : ℕ) : ∃ t : ℝ, ∀ e (i j : c.Time e), j.val = i.val+1 →
      c.stamp e i = s → t = q e i := by

    by_cases hs : s < c.N
    · obtain ⟨e,i,j,he,hj⟩ := c.locate hs
      refine ⟨q e i,?_⟩
      intro e' i' j' hj' he'
      have heq := c.source_unique hj hj' (he.trans he'.symm)
      subst e'
      exact congrArg (q e) (c.stamp_injective e (he.trans he'.symm))
    · exact ⟨0,fun e _ _ hj he => (hs (he ▸ c.source_lt e hj)).elim⟩
  choose τ hτ using h
  exact ⟨τ,fun e i j hj => hτ _ e i j hj rfl⟩

theorem activeAxis_rate (ha : 0 < a) (f g : ℝ) (b : Values p)
    (e : Fin M) (j : c.ambient e) :
    localFreq a f g b e.val (c.activeAxis e j).val = EdgeTypes.freq a f g b (c.m.kind e) j :=
  (physical_frequency p c.tag ha f g b e.val j).symm

theorem selected_margin (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (hδ : 0 < δ) (e : Fin M) (i : c.Time e) :
    2 * δ^2 ≤ Modal.Mark.margin β E 0 0 (c.inputAxis e i)
      (ActiveSlots.pad (c.retainActive e i) (signedPath P b hf (c.m.kind e) i.val)) := by
  have h := Ideal.margin_guard (u := CutFrame.axis (EdgeTypes.phase (c.m.kind e))) (c.activeAxis e) (hc.frame (c.m.kind e))
    (hc.windows (c.m.kind e)) hδ i.val
  rw [c.activeAxis_low,c.activeAxis_chart] at h
  exact h


def Centers (P : CutAssembly.System a f g β E y T₀) (b : Values p)
    (hf : ∀ r, (P r).b.frame = CutFrame.frame r) (τ : ℕ → ℝ) : Prop :=
  ∀ e (i j : c.Time e), j.val = i.val+1 →
    τ (c.stamp e i) = cutTime (signedCut P (c.m.kind e)) (base β E a f g b (c.m.kind e))
      (signedPath P b hf (c.m.kind e)) i.val

theorem selected_nominal (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (hg : ∀ k : K p Bool, Ideal.Bounds (base β E a f g b k) H ξ)
    (hw : Ideal.Aperture D H T δ d ν ξ) :
    ∃ τ : ℕ → ℝ, c.Centers P b hf τ ∧
      c.Nominal β E δ H (localFreq a f g b) (fun _ => 1) (fun _ => T) τ
        (fun _ => d) (fun _ => ν)
        (fun e i => signedPath P b hf (c.m.kind e) i.val) := by

  obtain ⟨τ,hτ⟩ := c.timed fun e i =>
    cutTime (signedCut P (c.m.kind e)) (base β E a f g b (c.m.kind e))
      (signedPath P b hf (c.m.kind e)) i.val
  refine ⟨τ,hτ,?_⟩
  intro e i j hj
  have h := Ideal.reference (e := c.activeAxis e) (η := localFreq a f g b e.val)
    (u := CutFrame.axis (EdgeTypes.phase (c.m.kind e))) (hc.frame (c.m.kind e))
    (c.activeAxis_rate ha f g b e) (hc.windows (c.m.kind e)) (hg _) hw i.val
  rw [← hτ e i j hj,← hj,c.activeAxis_low,c.activeAxis_low,c.activeAxis_chart] at h
  exact h

end Kirchhoff.Unified.Stage.Restore.Clock
