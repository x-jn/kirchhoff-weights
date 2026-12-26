module

public import Unified.PacketArcExtension
public import Unified.PacketArcPrefix
public import Unified.PacketArcDistance

@[expose] public section

/-!
# Comparison of the enlarged trial with the auxiliary old flight

The auxiliary input and the enlarged trial have identical trimmed
active coordinates. Hence the price of this comparison contains no
factor proportional to the inverse correction budget.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Set MeasureTheory Cascade Weights.Cluster Arc
open Weights.Cluster.Extension (law base)
open Damping.Arcs (ceiling boost)
open scoped Classical

variable {σ σ₀ : Type} {p p₀ M N : ℕ} [NeZero p] [NeZero p₀]
    {c : Clock σ p N} {c₀ : Clock σ₀ p₀ M}
    {D : Label → Param} {r : Label → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {a : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support N))}
    {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M))}
    {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    {z : X → c.Path} {z₀ : X₀ → c₀.Path}
    {κ : X → ℕ → Extension.Family (fun j => Band (D j) (r j)) (support N) → ℝ}
    {κ₀ : X₀ → ℕ → Extension.Family (fun j => Band (D j) (r j)) (support M) → ℝ}
    {L : ℕ → support N → ℝ} {L₀ : ℕ → support M → ℝ}
    {B B₀ C C₀ H η δ ε τ w m t E W : ℝ}
    {e : Fin N} {i j : c.Time e}
    {Z : ℝ → Extension.Family (fun j => Band (D j) (r j)) (support M)}
    {V : support M → Pair} {x : X} {x₀ : X₀}

local notation "n₀" => c.stamp e i
local notation "p₀" => Weights.Cluster.phase D r (a.ρ n₀)
local notation "A₀" => activeAt e.val
local notation "k₀" => c₀.marked a₀.start n₀
local notation "f₀" => a₀.error (z₀ x₀) (κ₀ x₀) n₀
local notation "v₀" => a₀.point (z₀ x₀) (κ₀ x₀) n₀

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4096 in
theorem CommonFlight.fixed_input (u : CommonFlight a₀ a n₀)
    (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀) (q : a.Trials z κ L H B C)
    (hz : c.Matches (z x)) (hj : j.val = i.val + 1)
    (b : a.faceAt (z x) (κ x) e i j (ceiling H) τ w m)
    (b₀ : PacketFace A₀ (ceiling H) a.T τ w (a.θ (n₀+1)) m (c.inputAxis e j)
      (law ν (support M)) a.β (fun j => p₀ j.val) Z t)
    (hk : ParameterScale (law ν (support N)) H ε (fun j => p₀ j.val) (L n₀))
    (hL : ∀ j ∈ retained N A₀, L n₀ j = 1)
    (hs : boost H a.T * (ceiling H * (4 * initialBudget (L n₀) (fun j => tolerance (r j.val))
      (base (support M) (support N) v₀))) ≤ 1)
    (hZ : Z 0 = Weights.Cluster.assemble V f₀) (h0 : central (Z 0) = V)
    (he : energy (law ν (support M)) a.β V f₀ = c₀.energyAt (z₀ x₀) n₀)
    (hpass : ∀ j ∉ retained M A₀, V j = v₀ j)
    (hx : ChartAt k₀ (c.inputAxis e i) (labelIndex b₀.included) (replaceV k₀ V 0)
      (ActiveSlots.pad (c.retainActive e i) ((z x).1 e i)))
    (hδ : 0 < δ)
    (hsgn : δ ≤ a.θ n₀ * ((V k₀).2 + meanV (law ν (support M)) k₀ f₀))
    (hspeed : |a.speed n₀| ≤ η) (hw : 0 ≤ W)
    (hgap : oldGap a₀ a (retained N A₀) (L n₀) 0 (z₀ x₀) (z x) (κ₀ x₀) (κ x) n₀ ≤
      (E+0+2)*W) :
    b.signal.Close b₀.signal (oldRate a.β H a.T δ η m E 0 * W) := by
  have hi := a.marked_input e i
  have hlo : labelIndex b.included (c.inputAxis e i) = c.marked a.start n₀ := Subtype.ext hi
  have hl₀ : labelIndex b₀.included (c.inputAxis e i) = k₀ := Subtype.ext (hi.trans u.low.symm)
  have hl : c.marked a.start n₀ ∈ retained N A₀ :=
    (mem_retained _).mpr (hi ▸ (c.inputAxis e i).property)
  have hc : (A₀).card ≤ 3 := by rw [active_card]; split <;> decide
  obtain ⟨hs',hgap'⟩ := u.invariant (V := V) (x := x) (x₀ := x₀) (e := e) (i := i)
    q₀ q hl hL hs he hpass hgap
  have hθ : (a.θ n₀)^2 = 1 := by rw [← sq_abs,q.sign _ u.step.le,one_pow]
  refine PacketFace.extension_close (M := M) (N := N) (D := D) (r := r) (A := A₀)
    (Z := Z) (Y := a.arc (z x) (κ x) n₀) (x := ActiveSlots.pad (c.retainActive e i) ((z x).1 e i))
    (f := f₀) (g := a.error (z x) (κ x) n₀) (z := V) (y := a.point (z x) (κ x) n₀)
    (q := ε) (τ := τ) (u := w) (σ := a.θ (n₀+1)) (m := m) (t := t) (η := η)
    (H := H) (T := a.T) (β := a.β) (θ := a.θ n₀) (δ := δ) (E := E) (W := W)
    (s := a.phaseTime (z x) (κ x) n₀) (L := L n₀) (i := c.inputAxis e i) (l := c.inputAxis e j) ν p₀ b₀ b
    u.inclusion ((q.window x).profile _ u.step) hk hZ
    ((c.packetPath (z x) (κ x)).trajectory_initial a.elastic a.damping a.time
      (c.marked a.start) a.θ n₀) h0 (a.initialPoint (z x) (κ x) n₀)
    (he.trans_le ((q₀.window x₀).energy _ u.old))
    ((q.section_energy x u.step).trans_le ((q.window x).energy _ u.step))
    (q₀.inside x₀ n₀ u.old.le) (q.inside x n₀ u.step.le) hs' (q.small x u.step) ?_ ?_
    hθ hδ ?_ ?_ ?_ hc hw hgap'
  · rwa [hl₀]
  · rw [hlo,a.trimmed (z x) (κ x) u.step.le]
    exact a.chartAt (z x) (κ x) hz e i b.included
  · rwa [hl₀]
  · rw [hlo]
    exact q.orientation x u.step (δ := 0) (by simpa using q.reserve x _ u.step)
  rw [a.marked_input e j,c.stamp_succ e hj]
  exact hspeed

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
