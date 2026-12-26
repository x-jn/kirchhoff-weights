module

public import Unified.BootstrapBoundary
public import Unified.BootstrapRoles
public import Unified.BootstrapScale

@[expose] public section

/-!
# A priori improvement for a stage

The weighted inverse is applied to an orbit, with its own endpoint
lines. Both global internal endpoint data vanish. All switch and
step data are obtained from the individual reference, parameter
and transfer estimates.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.MarkedFrames (Block)
open Cascade.Trial.Active (Periods)
open Kirchhoff.Unified.Stage.Passive (Slot)
open Real

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M W : ℕ}
    {I : ∀ k, S k} {A : ∀ k, ℤ → Operator (S k)} {F G : Periods S}
    {E : Type} [PseudoMetricSpace E] {Q : Set E} {q₀ : E}
    {a R α μ H B L V C J D κ : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}
    {kind : Fin M → K}

abbrev pureWeight (m : Layout K (Fin M)) (a R : ℝ) (U S₀ H₀ : ℕ → ℝ) (p : ℕ → ℕ) :=
  fun e i => radius a R U S₀ H₀ p (node m e i)

def EdgeDrift {m : Layout K (Fin M)} (q : Parameters m E) (w : Fin M → ℤ → ℝ) (V : ℝ) :=
  ∀ e (i i' : Times m e), i'.val = i.val + 1 → dist (q e i) (q e i') ≤ w e i.val * V

/-- All constants in this list are fixed before the coarse radius.
In particular the estimate on the physical output and the cost of the
frozen parameter drift use the same upper bound B. -/
structure Bounds (α H B L V J : ℝ) : Prop where
  lipschitz : 0 ≤ L
  jump : 0 ≤ J
  margin : L ≤ H-1
  bound : 0 ≤ B
  drift : exp α * L * V ≤ B

theorem Bounds.one (hb : Bounds α H B L V J) : 1 ≤ H := by
  linarith only [hb.lipschitz,hb.margin]

variable {P : Reference (layout kind S₀ H₀ p) S E}
    {q : Parameters (layout kind S₀ H₀ p) E}
    {T : Bands (layout kind S₀ H₀ p) S}
    {Y Z : (layout kind S₀ H₀ p).States S}

/-- The remaining assumptions concern the geometry of individual
reference orbits, the stopped map on each edge and the construction
of the lines. There is no assumed estimate on the assembled source. -/
theorem improve
    (h : Scale a R α μ L J D U S₀ H₀) (hp : Allowed S₀ H₀ W p)
    (hb : Bounds α H B L V J) (hC : 0 < C) (hD : tight C H B ≤ D)
    (hs : BandEstimate (layout kind S₀ H₀ p) I A F G a α κ C)
    (hl : ∀ k j, Block (F k j)) (hr : ∀ k j, Block (G k j))
    (hc : BandsClose (layout kind S₀ H₀ p) F G T κ)
    (hf : FixedEnds (layout kind S₀ H₀ p) I T)
    (ho : Orbit (layout kind S₀ H₀ p) Z Y)
    (hj : Joined (layout kind S₀ H₀ p) I Y)
    (hon : OnLines (layout kind S₀ H₀ p) I F G T (evaluate P q) Y)
    (hm : CommonMark P I μ L Q) (hreg : Regular P I α L Q)
    (hext : ExternalSize P I μ L Q) (hq : ∀ e i, q e i ∈ Q)
    (hd : SwitchDrift q α J)
    (hedge : EdgeDrift q (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p) V)
    (hlocal : Frozen P I A q q₀ Y Z α H B (threshold H D)
      (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p))
    (hy : NodeBound (layout kind S₀ H₀ p) I α
      (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p) (Y-evaluate P q) D) :
    NodeBound (layout kind S₀ H₀ p) I α
      (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p) (Y-evaluate P q) (tight C H B) := by
  let m := layout kind S₀ H₀ p
  let w := pureWeight m a R U S₀ H₀ p
  have hw := h.pure_itinerary h.rate (layout_fits kind S₀ H₀ p)
  have hD' := zero_lt_one.trans_le ((one_le_tight hC hb.one hb.bound).trans hD)
  have hsmall : ∀ e (i : Times m e), w e i.val * D ≤ 1 :=
    fun e i => h.control hD'.le _ _
  obtain ⟨h₁,h₂⟩ := allowance_le hb.lipschitz hb.jump hb.one hb.bound
  have hJump := jump h.toSchedule hp h.rate.le h.gap.le hb.lipschitz hb.jump
    h.internal h₁ hm hreg hq hd
  have hEnd := boundary (X := evaluate P q) h.toSchedule hp h.gap h.external
    hb.lipschitz (budget_pos hb.one hb.bound).le h₂ hl hr hc hf
    (fun i => hext _ _ _ i.external _ (hq i.edge i.time))
  have hstep := hlocal.shots hreg h.rate.le hb.lipschitz hq
    (hext.weaken hb.lipschitz hb.margin h.gap.le) (fun e i => (h.radius_pos ..).le)
    hedge hb.drift hy hsmall
  have hi := hs.improve hl hr hw h.rate.le hb.one hb.bound hD'
    (threshold_pos hb.one hD').le le_rfl hc hf ho hj hon hy hJump hEnd hstep
  exact hi.mono hw (le_add_of_nonneg_left zero_le_one)

end Kirchhoff.Unified.Stage.Bootstrap
