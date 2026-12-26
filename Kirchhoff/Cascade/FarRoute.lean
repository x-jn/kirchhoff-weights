module

public import Kirchhoff.Cascade.FarSections
public import Kirchhoff.Cascade.TrialBandReference

@[expose] public section

set_option linter.concreteInstances false

/-!
# Finite physical reference sections

The passive comparison is determined by equality of the ideal cells and
the positive-speed window on each cut. The perturbation of each actual
flight and its effect on the transfer are estimated on that window.
-/

noncomputable section

namespace Kirchhoff.Cascade.Far

open Trial Parameters Set Filter
open Gluing (Pair)

variable {N J K S : ℕ} {w : ℕ → ℕ} {β E a α κ L U l u m v r D₀ η : ℝ}
  {Ω : Label → ℝ} {p : HalfStay.Route}

/-- The local, active input at one finite cut. The times on the reference
are recorded separately, since that table need not belong to the trial box. -/
def FiniteInput [Kirchhoff.Cascade.Growth] (β E a α κ L U l u m v r D₀ η : ℝ)
    (K J N : ℕ) (w : ℕ → ℕ) (p : HalfStay.Route) (Ω : Label → ℝ)
    {S : ℕ} (h : Frequencies.Admissible S Ω) : Prop :=
  ∃ (d : Data N w Pair) (τ : Table N w Pair → Node N w → ℝ)
      (t₀ : Node N w → ℝ) (e : Node N w → Mode N → Directions.Plane),
    Calibration β E a α κ U u S J Ω d ∧ Reference β E a l u m v r Ω d τ ∧
    Bracket β E a u v r Ω d τ t₀ ∧ CellMatch β E a K p Ω d t₀ ∧
    SwitchDirections p e ∧ ActiveSolve β E a κ L U l u m v r D₀ η K J Ω
      (fun i => freq (h.embedding i.val)) (fun j => S * a^j) d τ e

/-- The constants for the active problem precede the first index, scale,
waits and cut. The same data then control every point of each trial box. -/
def RouteInput [Kirchhoff.Cascade.Growth] (β E a α κ L U u : ℝ) (K : ℕ)
    (p : HalfStay.Route) (Ω : Label → ℝ) : Prop :=
  ∃ l m v r D₀ η : ℝ, 0 < l ∧ l ≤ u ∧ 0 < m ∧ 0 < v ∧ 0 < r ∧
    0 ≤ D₀ ∧ 0 < η ∧
    ∀ᶠ J : ℕ in atTop, ∀ S : ℕ, Real.exp (4*κ*J) ≤ S →
      ∀ (h : Frequencies.Admissible S Ω) (w : ℕ → ℕ), Waits K J w →
        ∀ N, 0 < N → FiniteInput β E a α κ L U l u m v r D₀ η K J N w p Ω h

theorem RouteInput.sections [Kirchhoff.Cascade.Growth] [Kirchhoff.Cascade.Speed a] (h : RouteInput β E a α κ L U u K p Ω)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (ha : 1 ≤ a) (hα : 0 ≤ α)
    (hκ : 0 < κ) (hk : κ = Real.log a / 3) (hL : 0 < L) (hU : 0 < U)
    (hΩ : ∀ i, L * a ^ i.1 ≤ Ω i ∧ Ω i ≤ U * a ^ i.1) :
    Sections β E a α κ L U u K p Ω := by
  obtain ⟨l,m,v,r,D₀,η,hl,hlu,hm,hv,hr,hD₀,hη,hlocal⟩ := h
  refine ⟨l,m,v,r,D₀,η,cellFactor β E a L U u m v K,hl,hlu,hm,hv,hr,hD₀,hη,
    cellFactor_nonneg hβ hE (zero_le_one.trans ha) hU.le (hl.le.trans hlu),?_⟩
  filter_upwards [hlocal, eventually_marginScale hκ hβ hE hm] with J hj hs S hS had w hw N hN
  obtain ⟨d,τ,t₀,e,hcal,href,hbr,hmatch,he,hsolve⟩ := hj S hS had w hw N hN
  exact ⟨d,τ,e,hcal,href,he,hsolve,cellComparison had ha hα hκ hk hL hU hv
    hΩ hS hs hcal href hbr hmatch⟩

end Kirchhoff.Cascade.Far
