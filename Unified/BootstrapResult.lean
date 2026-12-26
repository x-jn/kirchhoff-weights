module

public import Unified.BootstrapFixed
public import Unified.BootstrapObserved
public import Unified.BootstrapTame

@[expose] public section

/-!
# A priori estimate with the physical inverse and frozen domains

The allowance for initial passive masses, the ideal chart radius, the
inverse and the a priori radius are independent of the number of
edges. No linearization estimate or assembled source estimate is a
premise of the result.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Cascade.Trial.Active (Periods)
open Filter Real
open scoped Classical

variable {p M W : ℕ} [NeZero p] {σ : Type} [Finite σ]
    {β E a f g d m v ρ R₀ μ H B B' L V Z D κ η R F₀ : ℝ}
    {b : Values p} {τ : ℕ → σ} {c : Cuts p σ} {x : Points p σ}
    {z z' : Marks p σ} {ν B₀ H₀ : K p σ → ℝ}
    {U₀ : ℕ → Cascade.PassiveRoute.Piece} {F G : Periods (S (p := p) (σ := σ))}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {U S₀ H₁ : ℕ → ℝ} {u : ℕ → ℕ}

omit [Finite σ] in
theorem Stops.increase {n : Layout (K p σ) (Fin M)}
    {P : Reference n S (ℝ × ℝ)} {q : Parameters n (ℝ × ℝ)}
    {Y O : n.States S} {w : Fin M → ℤ → ℝ} {α : ℝ}
    (h : Stops a β E f g b c x P q Y O w α B)
    (hw : ∀ e (i : Times n e), 0 ≤ w e i.val) (hle : B ≤ B') :
    Stops a β E f g b c x P q Y O w α B' := by
  refine ⟨h.nominal,h.orbit,?_⟩
  intro e i i' hi
  obtain ⟨ho,he⟩ := h.defect e i i' hi
  have hB := mul_le_mul_of_nonneg_left hle (hw e i)
  refine ⟨ho.trans hB,?_⟩
  intro j hj
  obtain ⟨T,U,hT,hU,hTU⟩ := he j hj
  exact ⟨T,U,hT,hU,hTU.trans hB⟩

/-- Local inputs for an arbitrary finite path, expressed without any
preassigned nominal neighborhood for the evolving parameters. -/
def Improvement (ι : Type) {n : Layout (K p σ) (Fin M)}
    (a R β E f g μ L B V F₀ Z η κ D C : ℝ) (b : Values p) (c : Cuts p σ) (x : Points p σ)
    (F G : Periods (S (p := p) (σ := σ))) (U S₀ H₁ : ℕ → ℝ) (u : ℕ → ℕ)
    (P : Reference n S (ℝ × ℝ)) (q : Parameters n (ℝ × ℝ))
    (T : Bands n S) (Y O : n.States S) : Prop :=
  let w := pureWeight n a R U S₀ H₁ u
  ∀ Q : Set (ℝ × ℝ), Metric.closedBall (β,E) η ⊆ Q →
    CommonMark P I μ L Q → Regular P I (μ/4) L Q → ExternalSize P I μ L Q →
    BandsClose n F G T κ → FixedEnds n I T →
    Orbit n O Y → Joined n I Y → OnLines n I F G T (evaluate P q) Y →
    Observed ι q a R (μ/4) β E F₀ U S₀ H₁ u →
    RoleChange ι n I Y q Z → EdgeDrift q w V →
    Stops a β E f g b c x P q Y O w (μ/4) B →
    NodeBound n I (μ/4) w (Y-evaluate P q) D →
    NodeBound n I (μ/4) w (Y-evaluate P q) C

/-- This is uniform in all positive stage sizes, integer choices,
reference tables and orbits satisfying the stated local comparisons.
The neighborhood and the coefficient bounds are fixed before the
coarse radius. The calendar threshold may depend on that radius. -/
theorem selected_all (ι : Type) (ha : 1 ≤ a) (hμ : 0 < μ)
    (hc : Cascade.EdgeSampling.Family β E a f g d m v ρ R₀ μ b τ c x z z' ν B₀ H₀ U₀ F G)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (hF : 0 ≤ F₀) (hη : 0 < η) (V : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ → ∀ W : ℕ,
      ∀ D ≥ C, ∀ᶠ R : ℝ in atTop,
        ∀ u : ℕ → ℕ, Allowed (𝒮 R) (ℋ R) W u → ∀ M : ℕ,
          let n := signedLayout p τ (M+1) (𝒮 R) (ℋ R) u
          ∀ P : Reference n S (ℝ × ℝ), ∀ q T Y O,
            Improvement ι a R β E f g μ L B V F₀ Z η κ D C b c x F G
              (𝒰 R) (𝒮 R) (ℋ R) u P q T Y O := by
  obtain ⟨r,H₁,hr,_,hdom⟩ := signed_domains hc
  let H := max H₁ (L+1)
  let B' := max B (exp (μ/4) * L * V)
  have hH : L ≤ H-1 := by unfold H; linarith [le_max_right H₁ (L+1)]
  have hb : Bounds (μ/4) H B' L V (jumpFactor Z H) :=
    ⟨hL, by unfold jumpFactor; positivity, hH, hB.trans (le_max_left ..), le_max_right ..⟩
  have hd : Domains a β E f g b c x r H :=
    fun k i α => (hdom k i α).mono le_rfl (le_max_left ..)
  obtain ⟨κ,hκ,C,hC,h₁,hinv⟩ := uniform_all ha hμ hc hb
  refine ⟨κ,hκ,_,h₁,?_⟩
  intro 𝒰 𝒮 ℋ h W D hD
  have hpos := zero_lt_one.trans_le (h₁.trans hD)
  have hα : 0 < μ/4 := by positivity
  have hs := observed_scales ι h hα hβ E hF W hη hr hb.one hL hpos
  filter_upwards [hinv h D hD,hs,h.schedules] with R hi hobs hR u hu M
  intro n P q T Y O Q hQ hmark hreg hext hclose hfix ho hj hon hread hroles hdrift hstops hy
  have hm : Weights.StageWeight.Fits n (Damping.Waits.edgeSteps (𝒮 R) (ℋ R) u) :=
    layout_fits _ _ _ _
  have hq := hread.close hobs.1 hu hm
  have hq' : ∀ e i, q e i ∈ Q := fun e i =>
    hQ (Metric.mem_closedBall.mpr ((hq e i).trans (min_le_left ..)))
  have hnom : (β,E) ∈ Q := hQ (Metric.mem_closedBall_self hη.le)
  have hf := (hstops.increase (fun _ _ => (hR.radius_pos ..).le)
    (show B ≤ B' from le_max_left ..)).frozen hd hr hb hα.le
      (show μ/4 ≤ μ by linarith) hpos hreg hext hnom hq'
      (fun e i => (hq e i).trans (min_le_right ..)) hy (fun _ _ => hobs.2 _ _)
  exact hi W u hu M Q P q T Y O ho hj hon hy
    ⟨hclose,hfix,hmark,hreg,hext,hq',⟨ι,hroles⟩,hdrift,hf⟩

theorem selected (ι : Type) (h : Family a 𝒰 𝒮 ℋ) (hμ : 0 < μ)
    (hc : Cascade.EdgeSampling.Family β E a f g d m v ρ R₀ μ b τ c x z z' ν B₀ H₀ U₀ F G)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (hF : 0 ≤ F₀) (hη : 0 < η) (V : ℝ) (W : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ D ≥ C, ∀ᶠ R : ℝ in atTop,
        ∀ u : ℕ → ℕ, Allowed (𝒮 R) (ℋ R) W u → ∀ M : ℕ,
          let n := signedLayout p τ (M+1) (𝒮 R) (ℋ R) u
          ∀ P : Reference n S (ℝ × ℝ), ∀ q T Y O,
            Improvement ι a R β E f g μ L B V F₀ Z η κ D C b c x F G
              (𝒰 R) (𝒮 R) (ℋ R) u P q T Y O := by
  obtain ⟨κ,hκ,C,hC,hi⟩ := selected_all ι h.growth.le hμ hc hβ hL hB hZ hF hη V
  exact ⟨κ,hκ,C,hC,hi h W⟩

end Kirchhoff.Unified.Stage.Bootstrap
