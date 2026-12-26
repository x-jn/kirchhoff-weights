module

public import Weights.PhaseEdge

@[expose] public section

/-!
# Counting successful proposals under the moving phase estimate

The phase comparison only uses the increments between the two
proposed counts. Consequently one test can exclude at most one
integer. Counting the actual new tests leaves five choices with
the score margin, including at the first edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Weights.Phase Finset

variable {K M A W : ℕ} {angles : Finset ℝ} {σ c η : ℝ}
    {H : Label → ℕ → Prop} {f : ℕ → ℝ}

def failures (A W : ℕ) (η : ℝ) (f : ℕ → ℝ) : Finset ℕ :=
  (Icc A (A+W)).filter fun n => |f n| < 3*η

theorem excludes_once (hσ : 0 < σ) (sep : Separated W angles σ)
    (hc : 0 < c) (hη : 4 * η ≤ c * (σ/2)) (hf : Moving W A angles σ c η f) :
    (failures A W η f).card ≤ 1 := by
  obtain ⟨θ₀,amp,shift,θ,hθ,hamp,hdrift,hmodel⟩ := hf
  let x (n : ℕ) := accumulated θ n + shift
  have small (n : ℕ) (hn : n ∈ failures A W η f) : |Real.cos (x n)| < σ/2 := by
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    by_contra! h
    have hl : 4*η ≤ |amp * Real.cos (x n)| := by
      rw [abs_mul]
      exact hη.trans (mul_le_mul hamp h (by positivity) (hc.le.trans hamp))
    have h' := abs_margin hl (hmodel n hn)
    linarith only [h',hbad]
  have conflict (n m : ℕ) (hn : n ∈ failures A W η f)
      (hm : m ∈ failures A W η f) (hnm : n < m) : False := by
    have hn' := mem_Icc.mp (mem_filter.mp hn).1
    have hm' := mem_Icc.mp (mem_filter.mp hm).1
    have hdiff : |((m-n:ℕ):ℝ) * θ₀ - (x m - x n)| ≤ σ/2 := by
      rw [Nat.cast_sub hnm.le,abs_sub_comm,show x m - x n - ((m:ℝ)-n)*θ₀ =
        accumulated θ m - (accumulated θ n + ((m:ℝ)-n)*θ₀) by unfold x;ring]
      have hl : (m:ℝ)-n ≤ W := by
        rw [sub_le_iff_le_add]
        exact_mod_cast (show m ≤ W+n by omega)
      exact (increment_bound hnm.le (fun j hj hj' => hdrift j (by omega) (by omega))).trans
        ((mul_le_mul_of_nonneg_right hl (tolerance_pos W hσ).le).trans (tolerance_cost W hσ))
    have hsin := (abs_sub_abs_le_abs_sub _ _).trans
      ((Real.abs_sin_sub_sin_le _ _).trans hdiff)
    have hgap := sep _ hθ (m-n) (by omega) (by omega)
    have hs := Waiting.abs_sin_sub_le (x m) (x n)
    linarith only [hsin,hgap,hs,small n hn,small m hm,hσ]
  rw [card_le_one_iff]
  intro n m hn hm
  rcases lt_trichotomy n m with hl|he|hg
  · exact (conflict n m hn hm hl).elim
  · exact he
  · exact (conflict m n hm hn hg).elim

theorem count_window (S H : ℕ → ℝ) (K M : ℕ) :
    (window S H K M).card = width K + 1 := by
  rw [window,Nat.card_Icc]
  omega

theorem successful (model : ℕ → Score)
    (hσ : 0 < σ) (sep : Separated (width K) angles σ)
    (hc : 0 < c) (hη : 4*η ≤ c*(σ/2))
    (flight : ∀ i, M ∈ bands K i → H i M → H i (M+1) →
      Flight (width K) A η (fun n => model n i M (M+1)))
    (moving : ∀ i a, MarkTest K H i a (M+1) → a < M →
      Moving (width K) A angles σ c η (fun n => model n i a (M+1))) :
    ∃ s : Finset ℕ, 5 ≤ s.card ∧ s ⊆ Icc A (A+width K) ∧
      ∀ n ∈ s, NewPass K H M (model n) (3*η) := by
  classical
  let bad (t : Label × ℕ) := failures A (width K) η (fun n => model n t.1 t.2 (M+1))
  have hbad : ∀ t ∈ fresh K M H, (bad t).card ≤ 1 := by
    rintro ⟨i,a⟩ ht
    have h : MarkTest K H i a (M+1) := mem_fresh.mp ht
    rcases (Nat.le_of_lt_succ h.lt).eq_or_lt with heq|ha
    · subst a
      obtain ⟨x,hx,he⟩ := flight i h.last_edge h.left h.right
      have h₁ : bad (i,M) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro n hn
        obtain ⟨hn,hb⟩ := mem_filter.mp hn
        change |model n i M (M+1)| < 3*η at hb
        linarith only [abs_margin hx (he _ hn),hb]
      simp [h₁]
    exact excludes_once hσ sep hc hη (moving i a h ha)
  let blocked := (fresh K M H).biUnion bad
  have hcount : blocked.card ≤ 2*(2*K+1) := by
    calc
      _ ≤ ∑ t ∈ fresh K M H, (bad t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ fresh K M H, 1 := sum_le_sum hbad
      _ = (fresh K M H).card := by simp
      _ ≤ _ := fresh_card ..
  refine ⟨Icc A (A+width K) \ blocked,?_,sdiff_subset,?_⟩
  · refine le_trans ?_ (le_card_sdiff ..)
    rw [Nat.card_Icc,width]
    omega
  intro n hn i a ht
  obtain ⟨hw,hu⟩ := mem_sdiff.mp hn
  by_contra! h
  exact hu (mem_biUnion.mpr ⟨(i,a),mem_fresh.mpr ht,mem_filter.mpr ⟨hw,h⟩⟩)

end Kirchhoff.Unified.Select
