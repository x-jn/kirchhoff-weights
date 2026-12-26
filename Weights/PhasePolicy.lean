module

public import Weights.PhasePhysical

@[expose] public section

/-!
# Quantifier order at the model selection step

The separation level and the two tolerances precede the stage, the
old path and the proposed family. They do not depend on either of
the two waiting schedules.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.PassiveRoute

variable {r : HalfStay.Route} {K : ℕ} {A : ℝ}

def Selector (r : HalfStay.Route) (K : ℕ) (A η ε τ : ℝ) : Prop :=
  ∀ (S H : ℕ → ℝ) (e : ℕ → ℕ) (M : ℕ) (U : Label → ℕ → Op)
    (T : ℕ → Label → ℕ → Op) (level : ℝ),
    (∀ j, e j ≤ width K) → level ≤ 3*η →
    RoutePass r S H e U K M level → LocalBounds r S H e K M U A →
    (∀ n ∈ window S H K M, ∀ i s, s < middle S H e M → T n i s = U i s) →
    OutgoingEstimates r S H e K M T ε τ →
    ∃ n ∈ window S H K M, (∀ j, schedule S H e M n j ≤ width K) ∧
      NewPass K r.H M (proposedScore S H e M (beforeFlight r) (incoming r) T n) (3*η) ∧
      RoutePass r S H (schedule S H e M n) (T n) K (M+1) level

theorem uniform_selector (hr : Prepared r K) (hA : 1 ≤ A) :
    ∃ η ε τ : ℝ, 0 < η ∧ η < 1 ∧ 0 < ε ∧ 0 < τ ∧
      Adjacent r K η ∧ Selector r K A η ε τ := by
  obtain ⟨η,ε,τ,hη,hη',hε,hτ,hadj,hs⟩ := prepared_selection hr hA
  refine ⟨η,ε,τ,hη,hη',hε,hτ,hadj,?_⟩
  intro S H e M U T level he hl hp hb hpre hout
  obtain ⟨n,hn,hc,_,hw,ha,_⟩ := hs S H e M U T level he hl hp hb hpre hout
  exact ⟨n,hn,hc,hw,ha⟩

end Kirchhoff.Weights.Phase
