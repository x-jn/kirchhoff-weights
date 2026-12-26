module

public import Unified.StagePassiveReady

@[expose] public section

/-!
# Two bounds on a passive past

The earlier model is specified by the equation for each step, the
line at the switch and equality there with the external active pair.
For recent labels it suffices to know the size of the model.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Cascade.Products Damping.Waits Real Finset
open Weights.Phase (travel)

def PairBounds (x y : Plane) (ε w : ℝ) : Prop :=
  ‖asPair x‖ ≤ ε ∧ ‖asPair x - asPair y‖ ≤ √ε * w

variable {q : Constants} {a R α μ β γ : ℝ} {V S H : ℕ → ℝ} {p : ℕ → ℕ}
    {K W M l s t j : ℕ} {T : ℕ → Op} {D g : ℕ → ℝ} {v : Plane}
    {y y₀ : Pair} {x : ℕ → Plane}

theorem Uniform.pair (u : Uniform q a R α μ V S H K W) {z z₀ : Plane}
    (hsize : ‖z‖ ≤ cutoff α S l) (hmodel : ‖asPair z₀‖ ≤ cutoff α S l)
    (hold : l+K+3 ≤ M/4 → ‖z - z₀‖ ≤ √(cutoff α S l) * weight a R α V S H p K M j) :
    PairBounds z z₀ (cutoff α S l) (weight a R α V S H p K M j) := by
  have hz := (asPair_bound z).trans hsize
  refine ⟨hz,?_⟩
  by_cases h : l+K+3 ≤ M/4
  · rw [← map_sub]
    exact (asPair_bound _).trans (hold h)
  exact u.damping.recent_change (u.quarter l) (by omega) hz hmodel p j

/-- Old model equations and single-step arc estimates on the common
past. Both paths use the same inner direction. -/
def PastComparison (q : Constants) (a R α μ β γ : ℝ) (V S H : ℕ → ℝ) (p : ℕ → ℕ)
    (K M l s t : ℕ) (T : ℕ → Op) (D : ℕ → ℝ) (v : Plane) (y₀ : Pair) (x : ℕ → Plane) : Prop :=
  t ≤ middle S H p (4*(l+K+1)) ∧
  ∃ (U : ℕ → Op) (D' h Δ : ℕ → ℝ),
    PastData U D' h v s t q.A q.B q.c q.d μ α (H (l-1)) ∧
    asPair.symm y₀ ∈ line (travel U s t) v ∧ x t = asPair.symm y₀ ∧
    (∀ i < t, x (i+1) = physical U (exponent a R β γ S H p D') i (x i)) ∧
    (∀ i, 0 ≤ Δ i) ∧
    (∀ i < t, Δ i ≤ q.F * weight a R α V S H p K M i) ∧
    (∀ i < t, |D i-D' i| ≤ q.C * Δ i) ∧
    (∀ i, s ≤ i → i < t → ‖T i-U i‖ ≤ q.C * Δ i) ∧
    ∀ i < s, ‖T i-U i‖ ≤ q.C * Damping.Waits.freq R a l * Δ i

theorem Uniform.past_bounds (u : Uniform q a R α μ V S H K W)
    (r : LabelClock a R α β γ V S H p K W l q.d) (hS : ∀ i, S (i+1) ≤ 2*S i)
    (ht : PastData T D g v s t q.A q.B q.c q.d μ α (H (l-1)))
    (hb : ∀ i ∈ Ico s t, l ≤ nodeGen S H p i + K + 1) (hst : s ≤ t)
    (hj : j ≤ t) (hv : ‖v‖ = 1) (hy : ‖y‖ ≤ (q.E+1) * cutoff α S l^2)
    (hmodel : ‖asPair (x j)‖ ≤ cutoff α S l)
    (hold : l+K+3 ≤ M/4 → PastComparison q a R α μ β γ V S H p K M l s t T D v y₀ x)
    (hc : l+K+3 ≤ M/4 → t ≤ middle S H p (4*(l+K+1)) →
      ‖y-y₀‖ ≤ 2*q.J*cutoff α S l^2 * weight a R α V S H p K M j) :
    PairBounds (update T (exponent a R β γ S H p D) t (travel T s t) v y j)
      (x j) (cutoff α S l) (weight a R α V S H p K M j) := by
  have hσ := u.previous hS l
  have hz := ht.bound r (u.displacement l) u.positive u.decay hσ hb hst hj
  refine u.pair ((u.small l).past_size hv hy (hz.trans (le_max_right ..))) hmodel ?_
  intro hl
  obtain ⟨hprev,U,D',h,Δ,hu,hline,hend,hsteps,hΔ,hδ,hD,hnear,hfar⟩ := hold hl
  have hrec := recover (s := j) hu.det (segment_det_one hu.det s (t-s)) hv hline hend
    (d := exponent a R β γ S H p D') (fun i _ hi => hsteps i (by omega))
  rw [hrec]
  exact ht.old_update hu r (u.displacement l) (u.small l) u.positive u.decay hσ hv hb hst hl
    hprev q.hF hΔ hδ hD hnear hfar hj hy (hc hl hprev)

end Kirchhoff.Unified.Stage.Passive
