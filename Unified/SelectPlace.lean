module

public import Unified.Select
public import Weights.PhaseCarry
public import Weights.PhasePlacement
public import Weights.PhaseTame

@[expose] public section

/-!
# Placing a chosen prediction on the common stage clock

The two new observations occupy exactly the proposed return blocks.
All equalities refer to step sources, including the flight and the
first return immediately following it.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Weights.Phase Finset

variable {r : HalfStay.Route} {S H : ℕ → ℝ} {e : ℕ → ℕ} {K M n : ℕ}
    {U : Label → ℕ → Op} {T : ℕ → Label → ℕ → Op} {η level : ℝ}

/-- In the physical clock all entries other than the selected
outgoing count are unchanged, including arbitrary unused entries. -/
theorem update (e : ℕ → ℕ) (hn : n ∈ window S H K M) :
    Weights.Phase.outgoing S H (schedule S H e M n) =
      Function.update (Weights.Phase.outgoing S H e) M n := by
  funext j
  by_cases hj : j = M
  · subst j
    rw [Function.update_self,scheduled e hn]
  · rw [Function.update_of_ne hj,Weights.Phase.outgoing,schedule,propose,
      Function.update_of_ne hj]
    rfl

theorem Selected.clock (h : Selected r S H e K M U T η level n) :
    Stage.Allowed S H (width K) (Function.update (Weights.Phase.outgoing S H e) M n) ∧
    Damping.Waits.middle S H (Function.update (Weights.Phase.outgoing S H e) M n) (M+1) =
      middle S H e M + n + 1 + minimum S H (M+1) := by
  rw [← update e h.mem]
  refine ⟨common_allowed S H h.bounded,?_⟩
  rw [← common_middle,middle_next,inCut_next,schedule,propose_cut e (mem_Icc.mp h.mem).1]

theorem outgoing_sample (e : ℕ → ℕ) (hn : n ∈ window S H K M)
    (r : HalfStay.Route) (T : Label → ℕ → Op) (i : Label) :
    observed r S H (schedule S H e M n) T i (2*M) =
      sample (r.data i (2*M)) (T i) (middle S H e M) n := by
  rw [observed,halfCut_even,blockLength_even,scheduled e hn]
  rw [middle_agree (show ∀ j < M, schedule S H e M n j = e j
    from propose_before e M _ n) le_rfl]

theorem incoming_sample (e : ℕ → ℕ) (hn : n ∈ window S H K M)
    (r : HalfStay.Route) (T : Label → ℕ → Op) (i : Label) :
    observed r S H (schedule S H e M n) T i (2*M+1) =
      sample (r.data i (2*M+1)) (T i) (middle S H e M+n+1) (minimum S H (M+1)) := by
  rw [observed,halfCut_odd,blockLength_odd,inCut_next,schedule,
    propose_cut e (mem_Icc.mp hn).1]

/-- Extend the criterion on the same trajectory by one pair of
observations. This statement includes the empty old stage. -/
theorem regular_append {A q δ : ℝ} (hn : n ∈ window S H K M)
    (hold : RegularPath r S H (schedule S H e M n) K M U A q δ)
    (ho : ∀ i, M ∈ bands K i → ∃ P E, Regular (r.data i (2*M))
      (sample (r.data i (2*M)) (U i) (middle S H e M) n) P E A q δ)
    (hi : ∀ i, M ∈ bands K i → ∃ P E, Regular (r.data i (2*M+1))
      (sample (r.data i (2*M+1)) (U i) (middle S H e M+n+1) (minimum S H (M+1))) P E A q δ) :
    RegularPath r S H (schedule S H e M n) K (M+1) U A q δ := by
  refine ⟨hold.1,?_⟩
  intro i j hj
  obtain ⟨hm,hlt⟩ := mem_retained.mp hj
  by_cases hh : j/2 < M
  · exact hold.2 _ _ (mem_retained.mpr ⟨hm,hh⟩)
  have he : j/2 = M := by omega
  rw [he] at hm
  rcases (show j = 2*M ∨ j = 2*M+1 by omega) with rfl|rfl
  · rw [outgoing_sample e hn]
    exact ho _ hm
  · rw [incoming_sample e hn]
    exact hi _ hm

end Kirchhoff.Unified.Select
