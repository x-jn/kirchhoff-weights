module

public import Kirchhoff.Gevrey.Pattern
public import Kirchhoff.Gevrey.ShortFixedBounds
public import Kirchhoff.Gevrey.ShortFixedFlight
public import Kirchhoff.Gevrey.Causal
public import Kirchhoff.Cascade.EdgeBranches

@[expose] public section

/-!
# Active orbits at fixed energy

The orbit records the active equations and the rough trial bounds.
No propagation equation on the passive labels is imposed here. This
is the uniform class used before removing the two auxiliary cutoffs.
-/

noncomputable section
namespace Kirchhoff.Gevrey

open Cascade Trial Filter
open Gluing (Pair slot)
open Trial.ArcTable (fixedArc fixedTransfer fixedInput)

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ}

namespace Pattern
variable (p : Pattern B K)

abbrev ω (he : Frequencies.Admissible R p.freq) (i : Mode N) :=
  Kirchhoff.freq (he.embedding i.val)
abbrev σ (B : Box) (R j : ℕ) := (R : ℝ) * B.a ^ j
abbrev nominal (x : Table N w Pair) :=
  EdgeTypes.trialClock B.β B.E B.a B.f B.g p.b p.tag p.cuts x

structure Short (J : ℕ) (he : Frequencies.Admissible R p.freq) (x : Table N w Pair)
    (time : Node N w → ℝ) : Prop where
  bounds : ∀ s, ShortFixed.Bounds B.β B.E (Far.activeMax B.a B.U) B.d B.D (B.L/2)
    (Scale.eps J ^ 2) (p.ω he) (σ B R) x s (Far.idealRates p.freq B.a s)
  flight : ∀ s t, Step s t →
    ShortFixed.Flight B.β B.E (Far.activeMax B.a B.U) B.D B.d (B.L/2) B.d (B.d/2)
      (Scale.eps J ^ 2) (B.d/2) B.D (p.ω he) (σ B R) x s t (Far.idealRates p.freq B.a s)
      (p.nominal x s) (time s)

def ActiveExact (he : Frequencies.Admissible R p.freq)
    (x : Table N w Pair) (time : Node N w → ℝ) : Prop :=
  ∀ s t, Step s t → ∀ i : Mode N, i.val ∈ activeAt (edge s) → i ≠ markMode t →
    slot (fixedArc B.β B.E (p.ω he) (σ B R) x s (time s)) i = x t i

end Pattern

structure Orbit (p : Pattern B K) where
  J : ℕ
  R : ℕ
  N : ℕ
  w : ℕ → ℕ
  hR : Real.exp (4 * (J : ℝ)) ≤ R
  hN : 0 < N
  hw : Causal.Window K (B.base J) w
  he : Frequencies.Admissible R p.freq
  x : Table N w Pair
  time : Node N w → ℝ
  mem : x ∈ (p.data J R N w).box
  short : p.Short J he x time
  active : p.ActiveExact he x time


namespace Orbit
variable {p : Pattern B K} (o : Orbit p)

abbrev ω : Mode o.N → ℝ := p.ω o.he
abbrev σ := Pattern.σ B o.R
abbrev data := p.data o.J o.R o.N o.w
abbrev input := fixedInput B.β B.E o.x
abbrev arc := fixedArc B.β B.E o.ω o.σ o.x
abbrev transfer := fixedTransfer B.β B.E o.ω o.σ (fun _ => o.time) o.x

def large (p : Pattern B K) : Filter (Orbit p) := comap Orbit.J atTop

theorem tendsto_J (p : Pattern B K) : Tendsto Orbit.J (large p) atTop :=
  tendsto_comap

theorem eventually_iff {P : Orbit p → Prop} :
    (∀ᶠ o in large p, P o) ↔ ∀ᶠ J : ℕ in atTop, ∀ o : Orbit p, o.J = J → P o :=
  eventually_comap

theorem transfer_step {s t : Node o.N o.w} (h : Step s t) (i : Mode o.N) :
    o.transfer (stamp s) i =
      Gluing.transferEquiv B.β (rates o.ω o.σ s) (o.input s) i (o.time s) :=
  ArcTable.fixedTransfer_step B.β B.E _ _ _ _ h i

end Orbit
end Kirchhoff.Gevrey
