module

public import Kirchhoff.Cascade.TrialEdgeData
public import Kirchhoff.Cascade.CutResidual
public import Kirchhoff.Cascade.EdgeBranches

@[expose] public section

set_option linter.concreteInstances false

/-!
# Identification of the local reference data for a sequence of cuts

The same map of the input table to the nominal crossing time is used
for the actual short arc, the reference clock and the homogeneous
Taylor remainder. The transfer error is therefore compared to the
branch used in the variational equation.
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


/-- The state and matrix error bound on the active part of a flight. -/
abbrev cost (β E a U D m L v : ℝ) :=
  ReturnResidual.errorCost β E (Far.activeMax a U) D m (L/2) v

/-- Uniform numerical margins for all generation indices. -/
structure Errors (β E a U D m L v ρ κ R₀ : ℝ) (J : ℕ) : Prop where
  small : ∀ j, δ κ J j ≤ R₀
  velocity : ∀ j, TrialArc.tubeFactor β E (Far.activeMax a U) D m * δ κ J j ^ 2 ≤ v / 2
  time : ∀ j, TrialArc.tubeFactor β E (Far.activeMax a U) D m * δ κ J j ^ 2 <
    L / 2 * (v / 2) * (ρ / 2)


theorem eventually_errors (β E a U D m : ℝ)
    (hL : 0 < L) (hv : 0 < v) (hρ : 0 < ρ) (hκ : 0 < κ) (hR : 0 < R₀) :
    ∀ᶠ J : ℕ in atTop, Errors β E a U D m L v ρ κ R₀ J := by
  let q := TrialArc.tubeFactor β E (Far.activeMax a U) D m
  filter_upwards [eventually_small_inputs hκ hR, Far.eventually_close hκ q (half_pos hv),
    Far.eventually_close hκ q (show 0 < L/2 * (v/2) * (ρ/2) by positivity)] with J h₁ h₂ h₃
  exact ⟨h₁, fun j => (h₂ j).le, h₃⟩

theorem Family.reduce_radius (h : Family β E a f g D m v ρ R₀ μ b tag c x z z' ν B₀ H₀ A P Q)
    {R' : ℝ} (hm : 0 ≤ m) (hr : R' ≤ R₀) :
    Family β E a f g D m v ρ R' μ b tag c x z z' ν B₀ H₀ A P Q :=
  ⟨h.frame, h.continued, h.rate, fun k => (h.windows k).mono le_rfl hm le_rfl le_rfl le_rfl hr,
    h.left, h.right, h.joined, h.samples, h.profiles, h.geometry⟩


variable {d : Data N w Pair} {τ : Active.Stops N w} {ω : Mode N → ℝ} {scale : ℕ → ℝ}

theorem Family.comparisons [Kirchhoff.Cascade.Growth] (h : Family β E a f g D m v ρ R₀ μ b tag c x z z' ν B₀ H₀ A P Q)
    (ha : 0 < a) (hv : 0 < v) (hρ : 0 < ρ)
    (hα : 0 ≤ d.α) (hδ : d.δ = δ κ J)
    (herr : Errors β E a U D m L v ρ κ R₀ J)
    (hr : ∀ k, (c k).Regular (base β E a f g b k) (x k) C R₀)
    (href : d.ref = table tag x)
    (ht : ∀ s t, Step s t → ∀ y, τ y s = trialClock β E a f g b tag c y s)
    (he : Far.ArcEstimates β E a κ L U D m J (Ω a f g b) ω scale d)
    (time : Active.Stops N w)
    (hf : Far.Flights β E a κ L U (ρ/2) D m v (ρ/2) J (Ω a f g b) ω scale d τ time) :
    ∀ y ∈ d.box, Active.Comparisons I (kind_card p tag) d (maps β E a f g b c)
      β E ω scale time C (cost β E a U D m L v) y := by
  apply EdgeTypes.comparisons (c := c) (x := x) (data := d) (tag := tag)
    ha hv (half_pos hρ).le (half_le_self hρ.le) hα hδ herr.small herr.velocity herr.time
    h.frame h.windows hr _ _ he hf
  · intro s
    unfold Active.reference
    rw [href]
    exact extract_table tag x s
  · exact fun y s t hs => ht s t hs y

/-- One concrete truncated input, using the same rounded frequencies and
the same nominal times for the active and passive systems. -/
theorem Family.localData [Kirchhoff.Cascade.Growth] (h : Family β E a f g D m v ρ R₀ μ b tag c x z z' ν B₀ H₀ A P Q)
    (ha : 0 < a) (hα : 0 ≤ α) (hv : 0 < v) (hρ : 0 < ρ)
    (herr : Errors β E a U D m L v ρ κ R₀ J)
    (hr : ∀ k, (c k).Regular (base β E a f g b k) (x k) C R₀)
    (hconv : Reference.Converges (fun k n => x k n) z z' μ B)
    (hw : Parameters.Waits K₀ J w)
    (hω : Frequencies.Admissible s₀ (Ω a f g b))
    (hready :
      let d := trialData β E a f g α κ U D b tag x z z' J s₀ N w
      d.box.Nonempty ∧ Far.ArcEstimates β E a κ L U D m J (Ω a f g b)
        (fun i => Kirchhoff.freq (hω.embedding i.val)) (fun j => s₀*a^j) d) :
    Active.LocalData I (maps β E a f g b c) (derivatives β E a f g b c x) P Q
      α μ κ B C (cost β E a U D m L v) β E a L U (ρ/2) D m v (ρ/2) K₀
      (PassiveRoute.route a f g b A) (Ω a f g b) N J w hω := by
  let d := trialData β E a f g α κ U D b tag x z z' J s₀ N w
  have hmargin := trialData_margin (α := α) (κ := κ) (U := U) (z := z) (z' := z')
    (J := J) (s₀ := s₀) (N := N) (w := w) (tag := tag) h.frame
    ((Gaussian.delta_pos κ J 0).le.trans (herr.small 0)) h.windows
  obtain ⟨B₁,hB₁,hseg,ht⟩ := trial_branches_of_ref (d := d) (c := c) (x := x) (b := b)
    ha hα (fun _ => (Gaussian.delta_pos ..).le) herr.small h.frame h.windows tag
    trialData_reference hmargin
  let τ := B₁.time β E a f g b
  refine ⟨kind p tag, kind_card p tag, d, τ, τ d.ref, rfl, rfl, ?_,
    hB₁.reference (by linarith) (half_le_self hρ.le),
    hB₁.bracket hseg hready.1 (half_le_self hρ.le), ?_⟩
  · exact ⟨rfl, rfl, rfl, hw.lower, h.geometry N w, trialData_along h.orbit,
      trialData_decay (h.joined N) h.left h.right hconv,
      trialData_tails h.left h.right hconv,
      h.comparisons ha hv hρ hα rfl herr hr trialData_ref ht hready.2⟩
  · exact h.samples.cellMatch_of_time ha h.orbit h.frame trialData_ref
      (fun s t hs => ht s t hs d.ref)

end Kirchhoff.Cascade.EdgeSampling
