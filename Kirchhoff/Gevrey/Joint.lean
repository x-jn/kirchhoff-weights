module

public import Kirchhoff.Gevrey.OrbitTaylorData
public import Kirchhoff.Gevrey.AlignedWalk
public import Kirchhoff.Gevrey.ActiveInverseAligned

@[expose] public section

/-!
# One aligned comparison interval

The object includes neither a solution selector nor a limit point of
finite truncations. The common table has its own shorter final stay.
-/

noncomputable section

namespace Kirchhoff.Gevrey

open Cascade Trial Filter

variable {B : Box} {K : ℕ} {p : Pattern B K}

structure Joint (p : Pattern B K) where
  x : Orbit p
  y : Orbit p
  J : ℕ
  m : ℕ
  L : ℕ
  w : ℕ → ℕ
  hx : x.J = J
  hy : y.J = J
  hR : x.R = y.R
  hm : 0 < m
  hw : ∀ j, B.base J j / 2 ≤ w j
  P : Aligned.Plan m (Causal.budget K) L x.N w x.w
  Q : Aligned.Plan m (Causal.budget K) L y.N w y.w

namespace Joint
variable (z : Joint p)

abbrev left := ActiveInverse.pull z.P z.x.x
abbrev right := ActiveInverse.pull z.Q z.y.x

structure Bound (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  active : ∀ s, ArcStability.ActiveDiff z.x z.y (z.P.embed s) (z.Q.embed s) D
  passive : ∀ s, Duhamel.PassiveDiff z.x z.y (z.P.embed s) (z.Q.embed s) D

def large (p : Pattern B K) : Filter (Joint p) := comap Joint.J atTop

theorem tendsto_J (p : Pattern B K) : Tendsto Joint.J (large p) atTop := tendsto_comap

theorem tendsto_x (p : Pattern B K) : Tendsto Joint.x (large p) (Orbit.large p) :=
  tendsto_comap_iff.mpr ((tendsto_J p).congr (fun z => z.hx.symm))

theorem tendsto_y (p : Pattern B K) : Tendsto Joint.y (large p) (Orbit.large p) :=
  tendsto_comap_iff.mpr ((tendsto_J p).congr (fun z => z.hy.symm))

theorem eventually_iff {P : Joint p → Prop} :
    (∀ᶠ z in large p, P z) ↔ ∀ᶠ J : ℕ in atTop, ∀ z : Joint p, z.J = J → P z :=
  eventually_comap

end Joint
end Kirchhoff.Gevrey
