module

public import Unified.Select

@[expose] public section

/-!
# Selecting the count before specifying the incoming half

A count that works for one completion of the forecast works for all
completions with the same outgoing prefix. Even the transfer arrays
of the other candidates may be changed arbitrarily afterwards.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Weights.Phase
open Forecast (Parameter Window)

variable {r : HalfStay.Route} {K M n : ℕ} {S H : ℕ → ℝ} {e f : ℕ → ℕ}
    {U V : Label → ℕ → Op} {T T' : ℕ → Label → ℕ → Op} {η level : ℝ}

/-- The bound on agreement includes the flight at the proposed count.
No matrix beyond the flight occurs in a score that is currently visible. -/
theorem Selected.agree (h : Selected r S H e K M U T η level n)
    (he : ∀ j < M, e j = f j) (hf : ∀ j, f j ≤ width K)
    (hu : ∀ i j, j < middle S H e M → U i j = V i j)
    (ht : ∀ i j, j ≤ middle S H e M+n → T n i j = T' n i j) :
    Selected r S H f K M V T' η level n := by
  have hclock : ∀ j < M+1, schedule S H e M n j = schedule S H f M n j := by
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
    · simp only [schedule,propose,Function.update_self]
    exact (h.before j hl).trans ((he j hl).trans ((propose_before f M _ n j hl).symm))
  have hbefore : ∀ j < M, schedule S H f M n j = f j := propose_before f M _ n
  have hprior : ∀ i a b, MarkTest K r.H i a b → b ≤ M →
      pathScore S H f (beforeFlight r) (incoming r) V i a b =
      pathScore S H e (beforeFlight r) (incoming r) U i a b := by
    refine cutScore_prefix (fun _ hj => (out_agree he hj).symm)
      (fun _ hj => (in_agree he hj).symm) ?_
    intro i a b _ hb j _ hj
    exact (hu i _ (hj.trans_le ((in_le_middle ..).trans
      ((middle_strict S H e).monotone hb)))).symm
  have hs : ∀ i a b, MarkTest K r.H i a b → b ≤ M+1 →
      proposedScore S H f M (beforeFlight r) (incoming r) T' n i a b =
      proposedScore S H e M (beforeFlight r) (incoming r) T n i a b := by
    refine cutScore_prefix (fun _ hj => (out_agree hclock hj).symm)
      (fun _ hj => (in_agree hclock hj).symm) ?_
    intro i a b _ hb j _ hj
    refine (ht i j ?_).symm
    rcases hb.eq_or_lt with rfl|hl
    · rw [inCut_next,schedule,propose_cut e (Finset.mem_Icc.mp h.mem).1] at hj
      exact Nat.le_of_lt_succ hj
    rw [in_agree h.before (Nat.le_of_lt_succ hl)] at hj
    exact (hj.trans_le ((in_le_middle ..).trans
      ((middle_strict S H e).monotone (Nat.le_of_lt_succ hl)))).le.trans (Nat.le_add_right ..)
  refine ⟨h.mem,scheduled_count f h.mem,propose_bounded hf h.mem,hbefore,
    fun _ hj => middle_agree hbefore hj,?_,?_,?_,?_,?_⟩
  · intro i j hj
    rw [← middle_agree he le_rfl] at hj
    rw [← ht i j (hj.le.trans (Nat.le_add_right ..)),h.old i j hj,hu i j hj]
  · intro i a b hp hb
    rw [hs i a b hp (Nat.le_succ_of_le hb),h.unchanged i a b hp hb,hprior i a b hp hb]
  · intro i a hp
    rw [hs i a _ hp le_rfl]
    exact h.fresh i a hp
  · intro i a b hp hb
    rw [hs i a b hp hb]
    exact h.pass i a b hp hb
  intro v loss hv
  refine h.stable v loss ?_
  intro i a b hp hb
  rw [← hs i a b hp hb]
  exact hv i a b hp hb

theorem Selected.completion {F : Label → Cell} {v v' : ℕ → ℕ → Parameter}
    {post post' : ℕ → Label → ℕ → Op}
    (h : Selected r S H e K M U (path (middle S H e M) U F v post) η level n)
    (he : ∀ j < M, e j = f j) (hf : ∀ j, f j ≤ width K)
    (hu : ∀ i j, j < middle S H e M → U i j = V i j)
    (hv : ∀ j ≤ n, v n j = v' n j) :
    Selected r S H f K M V (path (middle S H f M) V F v' post') η level n := by
  apply h.agree he hf hu
  intro i j hj
  rw [← middle_agree he le_rfl,path,path]
  by_cases h₀ : j < middle S H e M
  · rw [ite_eq_left h₀,ite_eq_left h₀,hu _ _ h₀]
  rw [ite_eq_right h₀,ite_eq_right h₀]
  rcases hj.eq_or_lt with rfl|hl
  · simp only [lt_self_iff_false,ite_false,ite_true,hv n le_rfl]
  rw [ite_eq_left hl,ite_eq_left hl,hv _ (by omega)]

/-- The common outgoing readings suffice. The integer precedes the choice
of all later readings and post-flight transfers in the conclusion. -/
theorem Policy.prefix {A C q b R ζ g D ε : ℝ} {L B : ℕ} {F : Label → Cell}
    {p : Parameter} {u : ℕ → Parameter} {v : ℕ → ℕ → Parameter}
    (h : Policy r K A C q η b L) (he : ∀ j, e j ≤ width K) (hl : level ≤ 3*η)
    (hp : RoutePass r S H e U K M level) (hloc : LocalBounds r S H e K M U A)
    (hf : ∀ i, M ∈ bands K i → Controlled (F i) (r.data i (2*M)) p R C q ζ)
    (hw : Window (minimum S H M) (width K) B p g D ε u v)
    (hε : ε ≤ R) (hL : L ≤ minimum S H M) (hd : C*(ε+ζ) ≤ b) (hD : C*D ≤ b) :
    ∃ n ∈ window S H K M, ∀ (v' : ℕ → ℕ → Parameter) (post : ℕ → Label → ℕ → Op),
      (∀ j ≤ n, v' n j = u j) →
      Selected r S H e K M U (path (middle S H e M) U F v' post) η level n := by
  obtain ⟨n,hn⟩ := h (fun _ _ _ => 1) he hl hp hloc hf hw hε hL hd hD
  exact ⟨n,hn.mem,fun _ _ hv => hn.completion (fun _ _ => rfl) he (fun _ _ _ => rfl)
    (fun j hj => (hw.shared n j hj).trans (hv j hj).symm)⟩

end Kirchhoff.Unified.Select
