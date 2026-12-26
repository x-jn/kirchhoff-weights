module

public import Weights.PhaseCriterion
public import Weights.PhaseObservation
public import Weights.PhasePolicy

@[expose] public section

/-!
# Uniform preparation for all retained returns on a stage

The hypotheses deal with the individual returns, their geometric
tails relative to a moving period and an additive summable error.
The tests are imposed only for the lower bounds, after the selection
constants have already been obtained.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.PassiveRoute Filter

variable {r : HalfStay.Route} {K M L : ℕ}
    {S H : ℕ → ℝ} {e : ℕ → ℕ} {T : Label → ℕ → Op} {B q : ℝ}

def RegularPath (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K M : ℕ) (T : Label → ℕ → Op) (B q δ : ℝ) : Prop :=
  (∀ i k, (T i k).det = 1) ∧
  ∀ i j, j/2 ∈ retained K M i →
    ∃ P E, Regular (r.data i j) (observed r S H e T i j) P E B q δ

theorem blocks_long (h : ∀ m, L ≤ minimum S H m) (e : ℕ → ℕ) (j : ℕ) :
    L ≤ blockLength S H e j := by
  obtain ⟨m,hm⟩ : ∃ m, j = 2*m ∨ j = 2*m+1 := ⟨j/2,by omega⟩
  rcases hm with rfl|rfl
  · rw [blockLength_even]
    exact (h m).trans (Nat.le_add_right ..)
  · rw [blockLength_odd]
    exact h _

theorem uniform_observations (hr : Prepared r K)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1) :
    ∀ᶠ A : ℝ in atTop, ∀ ε μ : ℝ, 0 < ε → 0 < μ →
      ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (S H : ℕ → ℝ) (e : ℕ → ℕ) (M : ℕ) (T : Label → ℕ → Op),
      (∀ m, L ≤ minimum S H m) → RegularPath r S H e K M T B q δ →
      Observations r S H e K M T A ε μ := by
  filter_upwards [uniform_half hr hB hq hu] with A hA ε μ hε hμ
  obtain ⟨L,δ,hδ,hs⟩ := hA ε μ hε hμ
  refine ⟨L,δ,hδ,?_⟩
  intro S H e M T hL h
  refine ⟨h.1,?_⟩
  intro i j hj
  obtain ⟨P,E,hp⟩ := h.2 _ _ hj
  exact hs i j (halfCut S H e j) _ (T i) P E (mem_retained.mp hj).1 (blocks_long hL e j) hp

def PreparedBands (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K M : ℕ) (T : Label → ℕ → Op) (C c θ μ : ℝ) : Prop :=
  ∀ i : Label,
    let g := divisors r S H e T i
    BothEnds r S H e K M i (T i) g C c θ ∧
    (introEdge i ≤ M → Tracks r i μ S H e g (pastStart S H e K i) (pastStop S H e i)) ∧
    Tracks r i μ S H e g (futureStart S H e i) (futureStop S H e K M i)

/-- The order of all constants through the preparation step. In
particular neither a stage nor its correction budget is fixed while
choosing the common positive test threshold. -/
theorem uniform_preparation (hr : Prepared r K) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1) :
    ∃ A η ε τ C c : ℝ, 1 ≤ A ∧ 0 < η ∧ η < 1 ∧ 0 < ε ∧ 0 < τ ∧ 1 ≤ C ∧ 0 < c ∧
      Adjacent r K η ∧ Selector r K A η ε τ ∧
      ∀ θ μ : ℝ, 0 < θ → 0 < μ → PreparationRate r μ →
      ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (S H : ℕ → ℝ) (e : ℕ → ℕ) (M : ℕ) (T : Label → ℕ → Op),
      (∀ m, L ≤ minimum S H m) → RegularPath r S H e K M T B q δ →
      LocalBounds r S H e K M T A ∧
      (RoutePass r S H e T K M η → PreparedBands r S H e K M T C c θ μ) := by
  obtain ⟨A,hA,hobs⟩ := ((eventually_ge_atTop 1).and (uniform_observations hr hB hq hu)).exists
  have hA' := one_le_pow₀ hA (n := 2)
  obtain ⟨η,ε,τ,hη,hη',hε,hτ,hadj,hsel⟩ := uniform_selector hr hA'
  obtain ⟨C,c,hC,hc,hlines⟩ := observed_lines hr hK hA hη hadj
  refine ⟨A^2,η,ε,τ,C,c,hA',hη,hη',hε,hτ,hC,hc,hadj,hsel,?_⟩
  intro θ μ hθ hμ hrate
  obtain ⟨ζ,hζ,he⟩ := hlines θ hθ
  obtain ⟨L,δ,hδ,hs⟩ := hobs ζ μ hζ hμ
  refine ⟨L,δ,hδ,?_⟩
  intro S H e M T hL hpath
  have h := hs S H e M T hL hpath
  exact ⟨h.local_bounds hA,fun hp i =>
    ⟨he _ _ _ _ _ _ h hp i,h.past hrate hμ.le,h.future hrate hμ.le i⟩⟩

end Kirchhoff.Weights.Phase
