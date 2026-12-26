module

public import Unified.PacketArcBundle
public import Unified.PacketArcPrefix
public import Unified.PacketArcConserve

@[expose] public section

/-!
# A simultaneous auxiliary flight and mixed comparison on the old trial
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster Arc
open Damping.Arcs (ceiling packetEntry Reference Radius)
open scoped Classical

variable {σ σ₀ : Type} {p p₀ M N : ℕ} [NeZero p] [NeZero p₀]
    {c : Clock σ p N} {c₀ : Clock σ₀ p₀ M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c₀.PacketSystem D r ν}
    {e : Fin N} {i j : c.Time e} {X : c.State} {H τ u m ρ : ℝ}
    {J : Type*} [TopologicalSpace J] {z : J → c₀.Path} {κ : J → ℕ → Packets D r → ℝ}
    {B C E ψ δ : ℝ} {L : ℕ → support M → ℝ}
    {f v : Label → ℝ → ℝ} {η : Label → ℝ} {ε R : support M → ℝ}

local notation "n₀" => c.stamp e i
local notation "A₀" => activeAt e.val
local notation "k₀" => c₀.marked g.start n₀
local notation "a₁" => c.inputAxis e i
local notation "a₂" => c.inputAxis e j
local notation "χ₀" => ActiveSlots.pad (c.retainActive e i)
local notation "P₁" => Weights.Cluster.phase D r ρ

set_option maxHeartbeats 600000 in
theorem Trials.freeze (q : g.Trials z κ L H B C) (x : J)
    (hi : n₀ < c₀.N) (hj : j.val = i.val + 1)
    (hθ : g.θ n₀ = 1) (hscale : g.ρ n₀ = ρ)
    (hl : (a₁).val = (k₀).val)
    (hX : ∀ k, X e i k = g.pointAt (z x) (κ x) (c.label e i k) n₀)
    (b : PacketFace A₀ (Damping.Arcs.ceiling H) g.T τ u 1 m a₂ ν g.β P₁
      (g.arc (z x) (κ x) n₀) (g.phaseTime (z x) (κ x) n₀))
    (hH : 2 ≤ H) (hunit : ∀ k ∈ retained M A₀, L n₀ k = 1)
    (hρ : |ρ| ≤ 1)
    (hp : ∀ k ∈ A₀, |g.labelRate n₀ k| ≤ H)
    (hd : ∀ k ∈ A₀, g.labelDrag n₀ k ∈ Icc 0 H)
    (hy : ∀ k ∉ retained M A₀, ‖(c₀.packetPath (z x) (κ x)).base n₀ k‖ ≤ ε k)
    (he : ∀ k, tolerance (r k) ≤ ε k) (he' : ∀ k, ε k ≤ 1)
    {w y : c.Axis e → ℝ × ℝ}
    (href : Reference A₀ g.β H g.T E 1 δ τ u 1 m η f v a₁ a₂ (χ₀ w))
    (hr : Radius g.β E δ H g.T u m ψ) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hfq : ∀ k ∈ A₀, |g.labelRate n₀ k - η k| ≤ ψ)
    (hdrag : ∀ k ∈ A₀, g.labelDrag n₀ k ≤ ψ)
    (hoff : offsetLimit H g.T r ε ≤ ψ)
    (hEH : E+2 ≤ 4) (hβ₁ : g.β ≤ 1)
    (hg : ‖y-w‖ ≤ ψ) (hgv : ‖X e i - w‖ ≤ ψ)
    (hroot : rootBudget 4 E (c₀.energyAt (z x) n₀) (fun j => tolerance (r j))
      (retained M A₀) ((c₀.packetPath (z x) (κ x)).base n₀) ≤ 2*ψ)
    (hR : ∀ k ∉ retained M A₀, ∀ᵐ q ∂ν k, |(P₁ k q).1| ≤ R k)
    (hR₀ : ∀ k, 0 ≤ R k) (hprice : PacketFace.passiveRate H g.T A₀ r R ε ≤ ψ)
    (hsize : StoppedSignal.signalSize (Damping.Arcs.ceiling H) g.T * (packetEntry g.β E δ * (3*ψ)) ≤ 1/2) :
    let error := g.error (z x) (κ x) n₀
    ∃ (V : support M → Pair) (Z : ℝ → Packets D r) (t : ℝ),
      ∃ (a : PacketFace A₀ (Damping.Arcs.ceiling H) g.T τ u 1 m a₂ ν g.β P₁ Z t)
        (d : IdealStop A₀ H g.T τ u 1 m g.β E 1 a₁ a₂ η (χ₀ y))
        (d₀ : IdealStop A₀ H g.T τ u 1 m g.β E 1 a₁ a₂ η (χ₀ (X e i))),
      StoppedSignal.FourSignals a.signal b.signal d.signal d₀.signal
        (packetEntry g.β E δ * (3*ψ)) (packetEntry g.β E δ * ‖y-X e i‖) ∧
      b.signal.receives (c.retainActive e i) (X e i) ∧
      a.signal.receives (c.retainActive e i) y ∧
      Z 0 = Weights.Cluster.assemble V error ∧ central (Z 0) = V ∧
      energy ν g.β V error = c₀.energyAt (z x) n₀ ∧
      (∀ k ∉ retained M A₀, V k = g.point (z x) (κ x) n₀ k) ∧
      ChartAt k₀ a₁ (labelIndex a.included) (replaceV k₀ V 0) (χ₀ y) ∧
      δ/2 ≤ 1 * ((V k₀).2 + meanV ν k₀ error) := by
  intro error
  let Y := g.arc (z x) (κ x) n₀
  let z' := (c₀.packetPath (z x) (κ x)).base n₀
  let E' := c₀.energyAt (z x) n₀
  have hy₀ : g.point (z x) (κ x) n₀ = restored ν k₀ 1 g.β E' z' error := by
    rw [← hθ]
    rfl
  have h₀ : central (Y 0) = restored ν k₀ 1 g.β E' z' error :=
    (g.initialPoint (z x) (κ x) n₀).trans hy₀
  have hY : Y 0 = sectionInput ν k₀ 1 g.β E' z' error := by
    rw [← hθ]
    exact (c₀.packetPath (z x) (κ x)).trajectory_initial g.elastic g.damping g.time
      (c₀.marked g.start) g.θ n₀
  have hchart := g.prefix_chart (c := c) (e := e) (i := i) (X := X) (z x) (κ x) hi hl hX b.included
  have ht := q.window x
  have hc : (A₀).card ≤ 3 := by rw [active_card]; split <;> decide
  have hu := ht.profile n₀ hi
  unfold labelRate at hp hfq
  unfold labelDrag at hd hdrag
  rw [hscale] at hu hp hd hfq hdrag
  have hψ : ψ ≤ 2*ψ := by linarith only [hr.pos]
  have hy' (k : A₀) (_ : k ≠ a₁) : ‖χ₀ y k - χ₀ w k‖ ≤ 2*ψ :=
    (c.pad_gap e i _ _ k).trans (hg.trans hψ)
  have hv' (k : A₀) (_ : k ≠ a₁) : ‖χ₀ (X e i) k - χ₀ w k‖ ≤ 2*ψ :=
    (c.pad_gap e i _ _ k).trans (hgv.trans hψ)
  obtain ⟨v',Z,t,a,d,d₀,hm,hv,hpass,h0,hZ,henergy,hsign⟩ :=
    b.bundle (f := error) (y := z') (low := k₀) (E' := E') (i := a₁) (x := χ₀ y)
      (v := χ₀ (X e i)) hu hH (ht.unit n₀ hi) hunit (ht.energy n₀ hi) (q.inside x n₀ hi.le)
      (ht.small n₀ hi) hc hρ hp hd hy he he' href hr hE hδ hfq hdrag hoff hl abs_one hEH
      hy' hroot h₀ hY hβ₁ hchart hv' (norm_nonneg (y-X e i))
      (fun k _ => c.pad_gap e i _ _ k) hR hR₀ hprice hsize
  let V := restored ν k₀ 1 g.β E' v' error
  refine ⟨V,Z,t,a,d,d₀,hm,b.receives (c.slots 0 e hj) hl hchart h₀,
    a.receives (c.slots 0 e hj) hl hv h0,hZ,h0,henergy,?_,hv.replace _,hsign⟩
  intro k hk
  rw [hy₀]
  exact replaceV_same ((mem_retained _).mpr (hl ▸ (a₁).property)) hpass _ _ k hk

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
