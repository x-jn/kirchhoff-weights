module

public import Unified.StageItinerary
public import Weights.InverseActive

@[expose] public section

/-!
# The inverse along the actual integer schedules

The signed reference family fixes the constants. After that, the
incoming lower bound applies simultaneously at every mark and for
every allowed choice of the outgoing counts. Both the pure and the
extension weights are available in the same coordinates.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage

open Weights.Inverse Filter
open Damping.Waits (incoming incoming_bounds)
open Cascade.UniformInverse (Layout)
open Cascade.Trial.Active (Periods)
open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors

variable {a R μ : ℝ} {U S₀ H : ℕ → ℝ} {W n M : ℕ}

theorem Schedule.long_half (h : Schedule a R U S₀ H) (hn : (n:ℝ) ≤ S₀ 0) (m : ℕ) :
    n ≤ incoming S₀ H m := by
  have h₁ := (incoming_bounds h.Sle h.Smono h.Hmono h.upper
    (j := m/4) (m := m) (by omega) (by omega)).1
  exact Nat.cast_le.mp ((hn.trans (h.Smono (Nat.zero_le _))).trans h₁)

variable {p : ℕ} [NeZero p] {σ : Type}
  {β E f g D m v ρ R₀ : ℝ}
  {b : Values p} {tag : ℕ → σ} {c : Cuts p σ} {x : Points p σ}
  {z z' : Marks p σ} {ν B₀ H₀ : K p σ → ℝ}
  {U₀ : ℕ → Cascade.PassiveRoute.Piece} {P Q : Periods (S (p := p) (σ := σ))}
  {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

def signedLayout (p : ℕ) [NeZero p] (tag : ℕ → σ) (M : ℕ)
    (S₀ H : ℕ → ℝ) (q : ℕ → ℕ) : Layout (K p σ) (Fin M) :=
  layout (fun e => atIndex p tag e.val) S₀ H q

/-- The bounds are uniform in the number of edges, the lengths of
individual waits and the width K₀ of the passive band. -/
theorem Family.signed_inverse [Finite σ] (h : Family a 𝒰 𝒮 ℋ) (hμ : 0 < μ)
    (hc : Cascade.EdgeSampling.Family β E a f g D m v ρ R₀ μ b tag c x z z' ν B₀ H₀ U₀ P Q) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (W : ℕ) (q : ℕ → ℕ), Allowed (𝒮 R) (ℋ R) W q → ∀ (K₀ M : ℕ),
      let L := signedLayout p tag (M+1) (𝒮 R) (ℋ R) q
      BandEstimate L I (derivatives β E a f g b c x) P Q a (μ/4) κ C ∧
      ItineraryWeight L (fun e i => radius a R (𝒰 R) (𝒮 R) (ℋ R) q (node L e i))
        (Real.exp (μ/4)) (a * Real.exp (μ/4)) ∧
      ItineraryWeight L
        (fun e i => weight a R (μ/4) (𝒰 R) (𝒮 R) (ℋ R) q K₀ M (node L e i))
        (Real.exp (μ/4)) (a * Real.exp (μ/4)) := by
  obtain ⟨κ,hκ,n,C,hC,hi⟩ := Weights.Inverse.signed_inverse h.growth.le hμ hc
  refine ⟨κ,hκ,C,hC,?_⟩
  filter_upwards [h.schedules,h.lower_zero.eventually (eventually_ge_atTop (n:ℝ))]
    with R hR hn W q hq K₀ M
  let kind := fun e : Fin (M+1) => atIndex p tag e.val
  have hfit := layout_fits kind (𝒮 R) (ℋ R) q
  have hα : 0 < μ/4 := by positivity
  refine ⟨?_,hR.pure_itinerary hα hfit,hR.extension_itinerary hα hfit K₀⟩
  exact hi (M+1) (fun e => q e.val) (fun e => incoming (𝒮 R) (ℋ R) (e.val+1))
    (fun e => ⟨(hR.long_half hn _).trans (hq _).1,hR.long_half hn _⟩)

end Kirchhoff.Unified.Stage
