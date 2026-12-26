module

public import Unified.InverseIdealBounds
public import Damping.TransferTime
public import Damping.SparseBox

@[expose] public section

/-!
# Uniform bounds before selecting the period

The physical clock and transfer estimates have a common time cap.
The cap and the sizes of the neighborhoods here are independent of
the frequency scale, the band width and the number of stages.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Factors Cascade.MarkTemplates
open Weights.CutReference Metric Filter
open Damping.Transfer.Modal (Calibrated)

variable {a f g β E η L δ D lo hi H T A : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P}

structure RangeBounds (a g β E hi A H : ℝ) : Prop where
  one : 1 ≤ H
  beta : β < H
  energy : E < H
  lower : 1 ≤ H * β
  upper : A^2 ≤ H
  mark : g * hi * a ≤ H
  square : (g * hi * a)^2 ≤ H

theorem RangeBounds.ideal {p : ℕ} [NeZero p] {b : Values p}
    (h : RangeBounds a g β E hi A H)
    (ha : 1 < a) (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo)
    (hb : b ∈ box lo hi) (hβ : 0 < β) (k : EdgeTypes.K p Bool) :
    Ideal.Bounds (EdgeSampling.base β E a f g b k) H (f*lo) :=
  Ideal.selected_bounds ha hf hfg hlo hb hβ h.one h.beta.le h.lower h.energy.le
    h.mark h.square k

theorem trial_ranges (h : Room X η L) (hβ : 0 < β) (hlo : 0 < f * lo)
    (hδ : 0 < δ) (hi A D : ℝ) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧ D < T ∧ L < T ∧
      ∀ᶠ H : ℝ in atTop, RangeBounds a g β E hi A H ∧
        (∃ d v, Ideal.Aperture D H T δ d v (f*lo)) ∧
        ∀ᶠ J : ℝ in atTop, Calibrated X η L H T J := by
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop D,eventually_gt_atTop L]
    with T hT hd hl
  refine ⟨hT,hd,hl,?_⟩
  filter_upwards [Damping.Transfer.Modal.calibrated h hl,eventually_ge_atTop 1,
    eventually_gt_atTop β,eventually_gt_atTop E,eventually_ge_atTop (1/β),
    eventually_ge_atTop (A^2),eventually_ge_atTop (g*hi*a),eventually_ge_atTop ((g*hi*a)^2)]
      with H hc ho hb he hlow hu hm hs
  exact ⟨⟨ho,hb,he,(div_le_iff₀ hβ).mp hlow,hu,hm,hs⟩,Ideal.apertures hd hδ hlo H,hc⟩

end Kirchhoff.Unified.Stage
