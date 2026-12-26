module

public import Weights.PhaseRun
public import Weights.PhaseParameters

@[expose] public section

/-!
# Propagation of the tests through an arbitrary stage correction

After a count is selected, every path in the transfer comparison box
inherits the retained tests and the prepared bands. The nonlinear
argument may use this fact on all its trial points before producing a
corrected state.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Unified.Stage
open Unified.Select (Selected Controlled Cell Policy path)
open Unified.Forecast (Parameter Window)

variable {r : HalfStay.Route} {K M L n : ℕ} {S H V D : ℕ → ℝ} {e : ℕ → ℕ}
    {a R α B q δ A η C c θ μ Y J F p b : ℝ}
    {T : Label → ℕ → Op} {P : ℕ → Label → ℕ → Op}

def TrialControl (r : HalfStay.Route) (a R α : ℝ) (V S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K M n : ℕ) (T U : Label → ℕ → Op) (η : ℝ) (D : ℕ → ℝ)
    (B q δ C c θ μ J : ℝ) : Prop :=
  let f := schedule S H e M n
  PreparedBands r S H f K (M+1) U C c θ μ ∧
  ∀ W : Label → ℕ → Op, RegularPath r S H f K (M+1) W B q δ →
    StepClose a R α V S H f K M U W J →
    Carries r S H e f K M T W η D ∧ PreparedBands r S H f K (M+1) W C c θ μ

theorem all_trials (hw : Schedule a R V S H)
    (hA : 1 ≤ A) (hJ : 0 ≤ J) (hend : EndpointBounds r K Y)
    (hD : Budgeted η D) (hd : D = budget a R α V S H K A Y J)
    (hall : UniformBands r S H K B q δ A η C c θ μ)
    (hs : Selected r S H e K M T P η (reserve η D M) n)
    (hmodel : RegularPath r S H (schedule S H e M n) K (M+1) (P n) B q δ) :
    TrialControl r a R α V S H e K M n T (P n) η D B q δ C c θ μ J := by
  obtain ⟨hl,hb⟩ := hall _ _ _ hmodel
  refine ⟨hb (hs.pass.weaken (hD.bounds M).1),?_⟩
  intro W hW hclose
  obtain ⟨hl',hb'⟩ := hall _ _ _ hW
  have h := hclose.carry hw hs.bounded hs.before hA hJ hend hl hl' hd hs.old hs.pass hs.fresh
  exact ⟨h,hb' (Pass.weaken h.1 (hD.bounds (M+1)).1)⟩

variable {X : ℕ → Type*} (ok : ∀ M, (ℕ → ℕ) → X M → Prop)
    (link : ∀ M, (ℕ → ℕ) → X M → ℕ → X (M+1) → Prop)
    (transfer : ∀ M, X M → Label → ℕ → Op)

/-- What the nonlinear step must supply. Neither the test margin nor a
prepared line of the resulting state occurs among the assumptions. -/
def Correction (r : HalfStay.Route) (a R α : ℝ) (V S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K M : ℕ) (x : X M) (P : ℕ → Label → ℕ → Op)
    (η : ℝ) (D : ℕ → ℝ) (B q δ C c θ μ J : ℝ) : Prop :=
  ∀ n, Selected r S H e K M (transfer M x) P η (reserve η D M) n →
    let f := schedule S H e M n
    RegularPath r S H f K (M+1) (P n) B q δ ∧
    (TrialControl r a R α V S H e K M n (transfer M x) (P n) η D B q δ C c θ μ J →
      ∃ y : X (M+1), ok (M+1) f y ∧ link M e x n y ∧
        RegularPath r S H f K (M+1) (transfer (M+1) y) B q δ ∧
        StepClose a R α V S H f K M (P n) (transfer (M+1) y) J)

theorem advance_selected {x : X M} (hw : Schedule a R V S H)
    (hA : 1 ≤ A) (hJ : 0 ≤ J) (hend : EndpointBounds r K Y)
    (hD : Budgeted η D) (hd : D = budget a R α V S H K A Y J)
    (hall : UniformBands r S H K B q δ A η C c θ μ)
    (hs : Selected r S H e K M (transfer M x) P η (reserve η D M) n)
    (hc : Correction ok link transfer r a R α V S H e K M x P η D B q δ C c θ μ J) :
    Advance ok link transfer r S H K η D M e x := by
  obtain ⟨hreg,hcorr⟩ := hc n hs
  have hu := all_trials hw hA hJ hend hD hd hall hs hreg
  obtain ⟨y,hy,hl,hr,hclose⟩ := hcorr hu
  exact ⟨n,y,hs.mem,hy,hl,(hu.2 _ hr hclose).1⟩

/-- The forecast from the marked active trajectory suffices for
the common integer selection. The policy uses the same η as the
preparation and correction bounds. -/
theorem advance_forecast {x : X M} {N : ℕ} {P₀ : Parameter} {g ρ ζ d ε : ℝ}
    {u : ℕ → Parameter} {v : ℕ → ℕ → Parameter} {cell : Label → Cell}
    (post : ℕ → Label → ℕ → Op)
    (hw : Schedule a R V S H) (hA : 1 ≤ A) (hJ : 0 ≤ J) (hend : EndpointBounds r K Y)
    (hD : Budgeted η D) (hd : D = budget a R α V S H K A Y J)
    (hall : UniformBands r S H K B q δ A η C c θ μ)
    (hη : 0 < η) (hpol : Policy r K A F p η b L)
    (he : ∀ j, e j ≤ width K)
    (hp : RoutePass r S H e (transfer M x) K M (reserve η D M))
    (hold : RegularPath r S H e K M (transfer M x) B q δ)
    (hcell : ∀ i, M ∈ bands K i → Controlled (cell i) (r.data i (2*M)) P₀ ρ F p ζ)
    (hwindow : Window (minimum S H M) (width K) N P₀ g d ε u v)
    (hρ : ε ≤ ρ) (hl : L ≤ minimum S H M) (h₁ : F*(ε+ζ) ≤ b) (h₂ : F*d ≤ b)
    (hc : Correction ok link transfer r a R α V S H e K M x
      (path (middle S H e M) (transfer M x) cell v post) η D B q δ C c θ μ J) :
    Advance ok link transfer r S H K η D M e x := by
  have hlevel := (hD.bounds M).2.trans (show 2*η ≤ 3*η by linarith)
  obtain ⟨n,hs⟩ := hpol post he hlevel hp (hall _ _ _ hold).1 hcell hwindow hρ hl h₁ h₂
  exact advance_selected ok link transfer hw hA hJ hend hD hd hall hs hc

end Kirchhoff.Weights.Phase
