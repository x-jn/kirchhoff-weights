module

public import Weights.PhaseBudget
public import Weights.PhasePolicy

@[expose] public section

/-!
# One corrected edge and the common clock

The estimate for a corrected extension is uniform on each old step
which belongs to a retained band, as well as on every retained test.
A single budget therefore controls the two limit passages.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Unified.Stage Finset

variable {a R α B C A η : ℝ} {V S H : ℕ → ℝ} {K M n : ℕ}
    {r : HalfStay.Route} {e f : ℕ → ℕ} {T U P : Label → ℕ → Op} {D : ℕ → ℝ}

/-- Only previously retained edges occur here. -/
def OldSteps (S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ)
    (T U : Label → ℕ → Op) (d : ℝ) : Prop :=
  ∀ i m, m ∈ retained K M i → ∀ s, middle S H e m ≤ s → s < middle S H e (m+1) →
    ‖T i s - U i s‖ ≤ d

theorem StepClose.old (h : StepClose a R α V S H f K M P U C)
    (hw : Schedule a R V S H) (hf : ∀ m, f m ≤ width K)
    (he : ∀ m < M, f m = e m)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (B : ℝ)
    (hpre : ∀ i s, s < middle S H e M → P i s = T i s) :
    OldSteps S H e K M T U (budget a R α V S H K A B C M) := by
  intro i m hm s hl hu
  obtain ⟨hi,hlt⟩ := mem_retained.mp hm
  have hs := hu.trans_le ((middle_strict S H e).monotone (Nat.succ_le_of_lt hlt))
  rw [← hpre i s hs]
  rw [← middle_agree he hlt.le] at hl
  rw [← middle_agree he (Nat.succ_le_of_lt hlt)] at hu
  have hb := hu.le.trans ((middle_strict S H f).monotone (Nat.succ_le_succ hlt.le))
  have hcost : C ≤ cost K A B C := le_mul_of_one_le_left hC
    (one_le_pow₀ (le_max_of_le_right (testCost_one K hA)))
  refine (h i m (mem_retained.mpr ⟨hi,by omega⟩) s hl hu).trans ?_
  have hx := (hw.weight_le_row (p := outgoing S H f) (M := M) α K hb).trans
    (row_le_prefixSup a R α V K M (common_allowed S H hf))
  exact mul_le_mul hcost hx (hw.weight_pos ..).le (cost_nonneg K A B hC)

def Carries (r : HalfStay.Route) (S H : ℕ → ℝ) (e f : ℕ → ℕ) (K M : ℕ)
    (T U : Label → ℕ → Op) (η : ℝ) (D : ℕ → ℝ) : Prop :=
  RoutePass r S H f U K (M+1) (reserve η D (M+1)) ∧
  NewPass K r.H M (Phase.scores r S H f U) (3*η-D M) ∧
  Close K r.H M (Phase.scores r S H e T) (Phase.scores r S H f U) (D M) ∧
  OldSteps S H e K M T U (D M)

/-- The correction is supplied as a stepwise estimate on the enlarged
path. No lower bound on the corrected tests is assumed. -/
theorem StepClose.carry (h : StepClose a R α V S H f K M P U C)
    (hw : Schedule a R V S H) (hf : ∀ m, f m ≤ width K)
    (he : ∀ m < M, f m = e m)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hend : EndpointBounds r K B)
    (ht : LocalBounds r S H f K (M+1) P A) (hu : LocalBounds r S H f K (M+1) U A)
    (hd : D = budget a R α V S H K A B C)
    (hpre : ∀ i s, s < middle S H e M → P i s = T i s)
    (hp : RoutePass r S H f P K (M+1) (reserve η D M))
    (hn : NewPass K r.H M (Phase.scores r S H f P) (3*η)) :
    Carries r S H e f K M T U η D := by
  obtain ⟨hp',hn'⟩ := h.pass hw hf hA hC hend ht hu hd hp hn
  have hfix : ∀ i x y, MarkTest K r.H i x y → y ≤ M →
      Phase.scores r S H f P i x y = Phase.scores r S H e T i x y := by
    refine cutScore_prefix (fun _ h => out_agree he h) (fun _ h => in_agree he h) ?_
    intro i x y _ hy s _ hs
    exact hpre i s (hs.trans_le ((in_le_middle ..).trans
      ((middle_strict S H e).monotone hy)))
  refine ⟨hp',hn',?_,by rw [hd]; exact h.old hw hf he hA hC B hpre⟩
  intro i x y t hy
  rw [← hfix i x y t hy,hd]
  exact h.scores hw hf hA hC hend ht hu i x y t (by omega)

/-- The outgoing count determined by a chosen proposal. -/
theorem scheduled (e : ℕ → ℕ) (hn : n ∈ window S H K M) :
    outgoing S H (schedule S H e M n) M = n := by
  rw [outgoing,schedule,propose,Function.update_self]
  exact Nat.add_sub_of_le (mem_Icc.mp hn).1

/-- Coherence of every earlier cut under all later updates. -/
theorem fixed_clock {extras : ℕ → ℕ → ℕ} {count : ℕ → ℕ}
    (hcount : ∀ M, count M ∈ window S H K M)
    (hnext : ∀ M, extras (M+1) = schedule S H (extras M) M (count M)) :
    ∃ e : ℕ → ℕ, outgoing S H e = count ∧ (∀ j, e j ≤ width K) ∧
      ∀ M, (∀ j < M, extras M j = e j) ∧
        (∀ j ≤ M, middle S H (extras M) j = middle S H e j) ∧
        (∀ j < M, outCut S H (extras M) j = outCut S H e j) ∧
        (∀ j ≤ M, inCut S H (extras M) j = inCut S H e j) := by
  let e := fun j => extras (j+1) j
  have hfull : outgoing S H e = count := by
    funext j
    change outgoing S H (extras (j+1)) j = _
    rw [hnext]
    exact scheduled _ (hcount j)
  have hb (j : ℕ) : e j ≤ width K := by
    have hx : minimum S H j + e j = count j := congrFun hfull j
    have hu := (mem_Icc.mp (hcount j)).2
    omega
  have hp (M j : ℕ) (hj : j < M) : extras M j = e j := by
    change j+1 ≤ M at hj
    induction M, hj using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [hnext,schedule,propose_before _ _ _ _ _ hM,ih]
  exact ⟨e,hfull,hb,fun M =>
    ⟨hp M,fun _ h => middle_agree (hp M) h,fun _ h => out_agree (hp M) h,
      fun _ h => in_agree (hp M) h⟩⟩

end Kirchhoff.Weights.Phase
