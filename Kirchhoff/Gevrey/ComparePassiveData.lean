module

public import Kirchhoff.Gevrey.ComparePassive
public import Kirchhoff.Gevrey.Pattern
public import Kirchhoff.Gevrey.ScaleFeedback

@[expose] public section

/-!
# Data for comparing two physical tables

The input is the actual observation at a clipped fixed point. The shared
cutoff, two actual cutoffs, three count lists and two chronological clocks
are kept separate. The passive readout is extended by zero for missing
labels. No compatibility between fixed points at different cutoffs is
assumed.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Cascade.Directions Aligned
open Cascade.Products (segment)

variable {m W L N N' K J : ℕ} {w v v' : ℕ → ℕ} {B : Box} {b C D : ℝ}

/-- Four observations at one trial. -/
structure Row (N : ℕ) (v : ℕ → ℕ) where
  x : Table N v Pair
  T : ℕ → Mode N → Transfer
  g : Node N v → Mode N → ℕ → ℝ
  e : Node N v → Mode N → Plane

def Row.read (X : Row N v) (s : Node N v) (i : Label) : Pair :=
  if hi : i.1 ≤ N then X.x s (Trial.mode i hi) else 0

@[simp] theorem Row.read_mode (X : Row N v) (s : Node N v) (i : Mode N) :
    X.read s i.val = X.x s i := by
  rw [read,dite_eq_left (mem_allLabels.mp i.property)]
  rfl

abbrev Row.transfer (X : Row N v) (i : Mode N) : ℕ → Transfer := fun k => X.T k i

/-- Each old label has completed both bands before the first possibly
altered half, even on the common prefix. -/
def Old (K m : ℕ) (i : Label) : Prop := i.1 + K + 3 ≤ m / 4

theorem Old.le (P : Plan m W L N w v) {i : Label} (h : Old K m i) : i.1 ≤ L := by
  have := P.size
  unfold Old at h
  unfold cutoff at *
  omega

def castMode (P : Plan m W L N w v) (i : Mode L) : Mode N :=
  Trial.mode i.val ((mem_allLabels.mp i.property).trans P.upto)

@[simp] theorem castMode_val (P : Plan m W L N w v) (i : Mode L) :
    (castMode P i).val = i.val := rfl

theorem read_cast (P : Plan m W L N w v) (X : Row N v) (s : Node N v) (i : Mode L) :
    X.read s i.val = X.x s (castMode P i) := X.read_mode _ (castMode P i)

/-- Conditions on a single observed table. The transfer estimate for
slow modes acts on every test vector in the passive ball. -/
structure Regular (B : Box) (K J : ℕ) (b C : ℝ) (X : Row N v) : Prop where
  pos : 0 < K
  waits : Scale.Waits B.a B.shift K J v
  cap : ∀ s, ∀ i : Mode N, i.val ∉ activeAt (edge s) → ‖X.x s i‖ ≤ B.rad J i.val.1
  value : ∀ s i, X.x s i =
    Clipping.propagate b (X.transfer i) (X.g (anchor s i) i)
      (outerStamp K (anchor s i) i) (stamp (anchor s i))
      (X.e (anchor s i) i) (X.x (anchor s i) i) (stamp s)
  det : ∀ k i, (X.T k i).toContinuousLinearMap.det = 1
  unit : ∀ s i, ‖X.e s i‖ = 1
  divisors : ∀ s i k, 1 ≤ X.g s i k
  products : ∀ s, Endpoint s → ∀ i : Mode N,
    i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
    ∀ u k, u+k ≤ spanLength (outerStamp K s i) (stamp s) →
      ‖segment (scaled (inward (X.transfer i) (outerStamp K s i) (stamp s))
        (X.g s i)) u k‖ ≤ C
  endpoint : ∀ s, Endpoint s → ∀ i : Mode N,
    i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
    ‖X.x s i‖ ≤ C * Real.exp (-B.α * depth s)
  slow : ∀ s t : Node N v, Step s t → ∀ i : Mode N, i.val.1 < gen s →
    ∀ z : Pair, ‖z‖ ≤ B.rad J i.val.1 →
      ‖X.T (stamp s) i z - z‖ ≤ C * (B.a^i.val.1 / B.a^gen s) * B.rad J i.val.1
  far : ∀ s : Node N v, ∀ i : Mode N, i.val ∉ activeAt (edge s) →
    bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s) →
    ToEnd (X.transfer i) (bandEnd K s i) (stamp s) (C * Real.exp (B.ξ * B.H J i.val.1))

/-- Matched one-step comparisons and the endpoint data needed by the old bands.
No estimate on differences of passive entries occurs here. -/
structure Compare (B : Box) (K : ℕ) (C D : ℝ)
    (P : Plan m W L N w v) (Q : Plan m W L N' w v') (X : Row N v) (Y : Row N' v') : Prop where
  transfer : ∀ s t, Step s t → ∀ i : Mode L, Old K m i.val → i.val ∉ activeAt (edge s) →
    ‖(X.T (stamp (P.embed s)) (castMode P i)).toContinuousLinearMap -
      (Y.T (stamp (Q.embed s)) (castMode Q i)).toContinuousLinearMap‖ ≤
      C * (B.a^i.val.1 / B.a^gen s) * D
  endpoint : ∀ s, Endpoint s → ∀ i : Mode L, Old K m i.val →
    i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
    ‖X.x (P.embed s) (castMode P i) - Y.x (Q.embed s) (castMode Q i)‖ ≤ D
  direction : ∀ s, Endpoint s → ∀ i : Mode L, Old K m i.val →
    i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
    X.e (P.embed s) (castMode P i) = Y.e (Q.embed s) (castMode Q i)
  weight : ∀ s, Endpoint s → ∀ i : Mode L, Old K m i.val →
    i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
    ∀ k < spanLength (outerStamp K s i) (stamp s),
    ‖X.g (P.embed s) (castMode P i) k - Y.g (Q.embed s) (castMode Q i) k‖ ≤ C * D

namespace Regular

variable {X : Row N v} (h : Regular B K J b C X) {s t : Node N v} {i : Mode N}

include h

theorem read_cap (s : Node N v) {i : Label} (hi : i ∉ activeAt (edge s)) :
    ‖X.read s i‖ ≤ B.rad J i.1 := by
  rw [Row.read]
  split
  · exact h.cap _ _ hi
  · rw [norm_zero]
    exact (Scale.rad_pos ..).le

theorem passive (hst : Step s t) (hi : i.val ∉ activeAt (edge s))
    (hn : ¬Clipping.adjacent (bandEnd K s i) (stamp (anchor s i)) (stamp s)) :
    X.T (stamp s) i (X.x s i) = X.x t i := by
  rw [h.value s i,h.value t i, ← hst.anchor_eq hi, hst.stamp_eq, anchor_stamp K hi]
  exact Clipping.propagate_step hn b (X.transfer i) _ _ _

theorem slow_step (hst : Step s t) (hi : i.val.1 < gen s) :
    X.T (stamp s) i (X.x s i) = X.x t i := by
  apply h.passive hst (slow_inactive hi)
  have := Clipping.slow_after_anchor hi
  unfold Clipping.adjacent
  omega

end Regular

/-- The two properties of stored pairs follow directly from the original
box and the clipped fixed-point equation. -/
theorem fixed_values {A : Data N v Pair} {x : Table N v Pair}
    {T : Table N v Pair → ℕ → Mode N → Transfer}
    {g : Table N v Pair → Node N v → Mode N → ℕ → ℝ}
    {e : Node N v → Mode N → Plane} {c : Table N v Pair → Table N v Pair}
    (hK : 0 < K) (hx : x ∈ A.box) (hr : A.R = B.rad J)
    (hf : Clipping.Fixed b K T g e c x) :
    (∀ s, ∀ i : Mode N, i.val ∉ activeAt (edge s) → ‖x s i‖ ≤ B.rad J i.val.1) ∧
    ∀ s i, x s i = Clipping.propagate b (fun j => T x j i) (g x (anchor s i) i)
      (outerStamp K (anchor s i) i) (stamp (anchor s i))
      (e (anchor s i) i) (x (anchor s i) i) (stamp s) :=
  ⟨fun _ _ hi => (A.passive hx _ _ hi).trans_eq (congrFun hr _), hf.value hK⟩

end Kirchhoff.Gevrey.ComparePassive
