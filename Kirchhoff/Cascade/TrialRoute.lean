module

public import Kirchhoff.Cascade.TrialSolve
public import Kirchhoff.Cascade.FarRoute

@[expose] public section

set_option linter.concreteInstances false

/-!
# Local reference data suffice for the physical route

At each truncation only the reference orbit, marked-section windows,
identification of passive cells and the local comparison estimates are
needed. The matching problem and the global propagation are then both
solved on those same data.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open Gluing Filter

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {α κ μ B C M : ℝ} {A : Derivatives S} {P Q : Periods S}
    {β E a L U l u m v r : ℝ} {Ω : Label → ℝ} {p : HalfStay.Route} {b : ℕ}

/-- Local, pre-matching information, in the order needed to take a
single initial index and rounded scale for the whole sequence. -/
def LocalData [Kirchhoff.Cascade.Growth] (I : ∀ k, S k) (F : Maps S) (A : Derivatives S) (P Q : Periods S)
    (α μ κ B C M β E a L U l u m v r : ℝ) (b : ℕ) (p : HalfStay.Route)
    (Ω : Label → ℝ) (N J : ℕ) (w : ℕ → ℕ) {R : ℕ} (h : Frequencies.Admissible R Ω) : Prop :=
  ∃ (kind : Wiring.Edge N → K) (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
      (D : Data N w Pair) (τ : Stops N w) (t₀ : Node N w → ℝ),
    D.ρ = Frequencies.ρ R Ω a ∧ D.C = Far.slowBound β E a U u ∧

    Sections I hc F A P Q p α μ κ B C M β E a L U l u m v r J Ω
      (fun i => freq (h.embedding i.val)) (fun j => R * a^j) D τ ∧
    Far.Reference β E a l u m v r Ω D τ ∧ Far.Bracket β E a u v r Ω D τ t₀ ∧
    Far.CellMatch β E a b p Ω D t₀

/-- Solve the full finite problem from the individual marked profiles. -/
theorem routeInput [Kirchhoff.Cascade.Growth] [Finite K] (I : ∀ k, S k) (F : Maps S)
    (hp : Profiles A P Q μ) (hκ : 0 < κ) (hα : 0 < α) (hμ : α < μ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M) (hl : 0 < l) (hlu : l ≤ u)
    (hm : 0 < m) (hv : 0 < v) (hr : 0 < r)
    (hlocal : ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, Real.exp (4*κ*J) ≤ R →
      ∀ (h : Frequencies.Admissible R Ω) (w : ℕ → ℕ), Parameters.Waits b J w →
        ∀ N, 0 < N → LocalData I F A P Q α μ κ B C M β E a L U l u m v r b p Ω N J w h) :
    Far.RouteInput β E a α κ L U u b p Ω := by
  obtain ⟨D₀, η, hD₀, hη, hs⟩ := eventually_solve I F hp hκ hα hμ
  refine ⟨l,m,v,r,D₀,η,hl,hlu,hm,hv,hr,hD₀.le,hη,?_⟩
  filter_upwards [hs B C M hB hC hM, hlocal] with J hsolve hdata R hR h w hw N hN
  obtain ⟨kind,hc,D,τ,t₀,hρ,hslow,hd,href,hbr,hcell⟩ := hdata R hR h w hw N hN
  obtain ⟨he,hdir,hact⟩ := hsolve b hd
  exact ⟨D, τ, t₀, MarkedFrames.selected p,
    ⟨hd.delta, hd.alpha, hd.radius, hρ, hslow, he⟩, href, hbr, hcell, hdir, hact⟩

end Kirchhoff.Cascade.Trial.Active
