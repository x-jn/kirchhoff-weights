module

public import Kirchhoff.Cascade.TrialEdgeCut

@[expose] public section

set_option linter.concreteInstances false

/-!
# From a finite signed edge family to the input for passive propagation

All profiles have already been fixed. Their finitely many derivative
bounds and radii have common constants before the single initial index
is selected. All larger waiting tables and every finite cutoff then use
the same constants.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeSampling

open EdgeTypes Factors Modal Trial
open Gluing (Pair)
open Filter BoundedContinuousFunction

variable {p : ℕ} [NeZero p] {σ : Type*}
  {N J s₀ K₀ : ℕ} {w : ℕ → ℕ} {β E a f g α μ κ D L U m v ρ R₀ B C : ℝ}
  {b : Values p} {tag : ℕ → σ} {c : Cuts p σ} {x : Points p σ}
  {z z' : Marks p σ} {ν B₀ H₀ : K p σ → ℝ}
  {A : ℕ → PassiveRoute.Piece} {P Q : Active.Periods (S (p := p) (σ := σ))}


theorem routeInput [Kirchhoff.Cascade.Growth] [Kirchhoff.Cascade.Speed a] [Finite σ] (h : Family β E a f g D m v ρ R₀ μ b tag c x z z' ν B₀ H₀ A P Q)
    (hβ : 0 < β) (hE : 0 ≤ E) (ha : 1 < a)
    (hα : 0 < α) (hκ : 0 < κ) (hk : κ = Real.log a / 3) (hμ : α < μ)
    (hL : 0 < L) (hU : 0 < U) (hm : 0 < m) (hv : 0 < v) (hρ : 0 < ρ) (hR : 0 < R₀)
    (hΩ : ∀ i : Label, L*a^i.1 ≤ Ω a f g b i ∧ Ω a f g b i ≤ U*a^i.1) (B : ℕ) :
    Far.RouteInput β E a α κ L U D B (PassiveRoute.route a f g b A) (Ω a f g b) := by
  obtain ⟨B',hB',hconv⟩ := converges h.continued h.rate
  obtain ⟨C,R',hC,hR',hreg⟩ := regular h.continued
  have hM : 0 ≤ cost β E a U D m L v := le_max_left ..
  have hD := window_duration tag h.windows hρ hR.le
  have hsmall := h.reduce_radius hm.le (min_le_left R₀ R')
  have hreg' (k) := (hreg k).mono (le_refl C) (min_le_right R₀ R')
  refine Active.routeInput I (maps β E a f g b c) h.profiles hκ hα hμ hB' hC.le hM
    (half_pos hρ) ((half_le_self hρ.le).trans hD) hm hv (half_pos hρ) ?_
  filter_upwards [Active.eventually_calibrated hβ hE ha hα hκ hk hμ hB' hL hU
    (hρ.trans_le hD) hm,
    eventually_errors β E a U D m hL hv hρ hκ (lt_min hR hR')] with J hcal herr
  intro s₀ hs hω w hw N _
  let d := trialData β E a f g α κ U D b tag x z z' J s₀ N w
  obtain ⟨hne,hest⟩ := hcal (D := d) hs hω hΩ hw rfl rfl rfl rfl rfl
    (trialData_decay (h.joined N) h.left h.right hconv)
  refine hsmall.localData (zero_lt_one.trans ha) hα.le hv hρ herr hreg' hconv hw hω
    ⟨hne,hest ?_⟩
  exact trialData_margin h.frame hR.le h.windows

end Kirchhoff.Cascade.EdgeSampling
