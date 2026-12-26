module

public import Unified.PacketArcIdeal
public import Unified.InverseIdealOutput

@[expose] public section

/-!
# Reading the selected signed cut from an ideal stop

The ideal comparison may be at the nominal parameter or at the
measured parameter. The uniqueness window for the chosen signed
branch identifies both the active output and its returning columns.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Damping.Arcs Set

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E δ D μ H T d ξ R θ σ : ℝ} {B : Fin 4 → Return}
    {y : Key → Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y T₀}
    {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {τ : ℕ → ℝ}
    {e : Fin M} {i j : c.Time e} {q : ℝ × ℝ} {z : c.Axis e → ℝ × ℝ}

abbrev signedFlight (c : Clock Bool p M) (a f g : ℝ) (b : Values p) (e : Fin M)
    (i j : c.Time e) (H T τ d σ ξ θ : ℝ) (q : ℝ × ℝ) (z : c.Axis e → ℝ × ℝ) :=
  Arc.IdealStop (activeAt e.val) H T τ d σ ξ q.1 q.2 θ
    (c.inputAxis e i) (c.inputAxis e j) (localFreq a f g b e.val)
    (ActiveSlots.pad (c.retainActive e i) z)

theorem selected_signal
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ) (hsrc : Sources P b hf R) (hτ : c.Centers P b hf τ)
    (hj : j.val = i.val+1)
    (hq : dist q (β,E) ≤ R) (hz : ‖z-signedPath P b hf (c.m.kind e) i.val‖ ≤ R)
    (h : c.signedFlight a f g b e i j H T (τ (c.stamp e i)) d σ ξ θ q z)
    (hθ : θ = 1) (hσ : σ = 1) (α : ℝ) :
    let k := c.m.kind e
    let a' := activeParameter a f g b k q
    let cut := signedCut P k
    cut.F a' i.val z = h.signal.reads (c.retainActive e j) ∧
    ∀ l, UniformInverse.Profile.weight α (Wiring.external I k) i.val l < 1 →
      rowTransfer cut (CutFrame.axis (EdgeTypes.phase k)) (Cut.tag i.val) l a' z =
        h.signal.matrix (c.retainActive e i l) := by
  subst θ
  subst σ
  obtain ⟨_,hu,hv⟩ := selected_readings ha hc hδ hd hsrc hτ hj hq hz h.bounded h.initial h.hit α
  exact ⟨hu,fun l hl => (hv l hl).trans (h.matrix (c.retainActive e i l)).symm⟩

end Kirchhoff.Unified.Stage.Restore.Clock
