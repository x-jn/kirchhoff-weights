module

public import Unified.BootstrapStage
public import Unified.InverseSchedule

@[expose] public section

/-!
# A single radius on the physical signed family

The inverse threshold and the improved radius are fixed before the
coarse radius. The large frequency threshold then depends on the
fixed wait family. Every positive number of edges and every admissible
integer choice is covered by the same threshold.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.Trial.Active (Periods)
open Filter

/-- The conclusion concerns the original orbit with both readings at
each switch. The local comparisons are taken at the coarse radius. -/
def Tightens {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M : ℕ}
    (m : Layout K (Fin M)) (I : ∀ k, S k)
    (A : ∀ k, ℤ → Operator (S k)) (F G : Periods S)
    (w : Fin M → ℤ → ℝ) (α μ H B L V Z D κ c : ℝ) (q₀ : ℝ × ℝ) : Prop :=
  ∀ (Q : Set (ℝ × ℝ)) (P : Reference m S (ℝ × ℝ)) (q : Parameters m (ℝ × ℝ))
    (T : Bands m S) (Y O : m.States S),
    Orbit m O Y → Joined m I Y → OnLines m I F G T (evaluate P q) Y →
    NodeBound m I α w (Y-evaluate P q) D →
    Comparisons I A F G w α μ H B L V Z D κ Q q₀ P q T Y O →
    NodeBound m I α w (Y-evaluate P q) c

open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors

variable {p : ℕ} [NeZero p] {σ : Type} [Finite σ]
    {β E a f g d m v ρ R₀ μ H B L V Z : ℝ}
    {b : Values p} {τ : ℕ → σ} {c : Cuts p σ} {x : Points p σ}
    {z z' : Marks p σ} {ν B₀ H₀ : K p σ → ℝ}
    {U₀ : ℕ → Cascade.PassiveRoute.Piece} {F G : Periods (S (p := p) (σ := σ))}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem uniform_all
    (ha : 1 ≤ a) (hμ : 0 < μ)
    (hc : Cascade.EdgeSampling.Family β E a f g d m v ρ R₀ μ b τ c x z z' ν B₀ H₀ U₀ F G)
    (hb : Bounds (μ/4) H B L V (jumpFactor Z H)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ 1 ≤ tight C H B ∧
      ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
      ∀ D ≥ tight C H B, ∀ᶠ R : ℝ in atTop,
        ∀ (W : ℕ) (u : ℕ → ℕ), Allowed (𝒮 R) (ℋ R) W u → ∀ M : ℕ,
          let n := signedLayout p τ (M+1) (𝒮 R) (ℋ R) u
          Tightens n I (derivatives β E a f g b c x) F G
            (pureWeight n a R (𝒰 R) (𝒮 R) (ℋ R) u)
            (μ/4) μ H B L V Z D κ (tight C H B) (β,E) := by
  obtain ⟨κ,hκ,n₀,C,hC,hinv⟩ := Weights.Inverse.signed_inverse ha hμ hc
  refine ⟨κ,hκ,C,hC,one_le_tight hC hb.one hb.bound,?_⟩
  intro 𝒰 𝒮 ℋ h D hD
  have hscale := scales h (show 0 < μ/4 by positivity) (show μ/4 < μ by linarith)
    hb.lipschitz hb.jump D
  filter_upwards [h.lower_zero.eventually (eventually_ge_atTop (n₀:ℝ)),hscale]
    with R hn hs W u hu M
  have hlin := hinv (M+1) (fun e => u e.val)
    (fun e => Damping.Waits.incoming (𝒮 R) (ℋ R) (e.val+1))
    (fun e => ⟨(hs.toSchedule.long_half hn _).trans (hu _).1,hs.toSchedule.long_half hn _⟩)
  intro n Q P q T Y O ho hj hon hy hdata
  exact physical hs hu hb hC hD hlin hc.profiles.hyper_left hc.profiles.hyper_right
    ho hj hon hdata hy

theorem uniform
    (h : Family a 𝒰 𝒮 ℋ) (hμ : 0 < μ)
    (hc : Cascade.EdgeSampling.Family β E a f g d m v ρ R₀ μ b τ c x z z' ν B₀ H₀ U₀ F G)
    (hb : Bounds (μ/4) H B L V (jumpFactor Z H)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ 1 ≤ tight C H B ∧
      ∀ D ≥ tight C H B, ∀ᶠ R : ℝ in atTop,
        ∀ (W : ℕ) (u : ℕ → ℕ), Allowed (𝒮 R) (ℋ R) W u → ∀ M : ℕ,
          let n := signedLayout p τ (M+1) (𝒮 R) (ℋ R) u
          Tightens n I (derivatives β E a f g b c x) F G
            (pureWeight n a R (𝒰 R) (𝒮 R) (ℋ R) u)
            (μ/4) μ H B L V Z D κ (tight C H B) (β,E) := by
  obtain ⟨κ,hκ,C,hC,h₁,hall⟩ := uniform_all h.growth.le hμ hc hb
  exact ⟨κ,hκ,C,hC,h₁,hall h⟩

end Kirchhoff.Unified.Stage.Bootstrap
