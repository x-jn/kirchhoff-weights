module

public import Weights.PhaseAgree

@[expose] public section

/-!
# Locality of the signed preparation estimates

The incoming half at the terminal mark is already fixed.  Its
divisor samples and all earlier ones use only completed half-stays.
The outgoing half at that mark enters none of the estimates.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.Directions Cascade.Products
open Weights.Phase

variable {S H : ℕ → ℝ} {e f : ℕ → ℕ} {M K j k m s t : ℕ}
    {r : HalfStay.Route} {T : Label → ℕ → Op} {i : Label}
    {g g' : ℕ → ℝ} {B c θ μ : ℝ}

private theorem old_half (hk : k < middle S H e M) (hj : onReturn S H e j k) :
    j/2 < M := by
  have hm := (hj.inside hj.1 (b := 2*M) (by rw [halfCut_even]; exact hk)).2
  omega

private theorem old_return (he : ∀ j < M, e j = f j)
    (hk : k < middle S H e M) (hj : onReturn S H e j k) :
    onReturn S H f j k := by
  obtain ⟨hc,hd,_⟩ := half_agree S H he (old_half hk hj)
  rwa [onReturn, ← hc, ← hd]

theorem divisors_agree (he : ∀ j < M, e j = f j) (hk : k < middle S H e M) :
    divisors r S H e T i k = divisors r S H f T i k := by
  classical
  unfold divisors
  by_cases hx : ∃ j, onReturn S H e j k
  · obtain ⟨j,hj⟩ := hx
    obtain ⟨hc,hd,hl⟩ := half_agree S H he (old_half hk hj)
    rw [place_at _ hj, place_at _ (old_return he hk hj)]
    simp only [depth, periodFactor, observed, hc, hd, hl]
  have hy : ¬ ∃ j, onReturn S H f j k := by
    rintro ⟨j,hj⟩
    have hk' : k < middle S H f M := hk.trans_eq (middle_agree he le_rfl)
    exact hx ⟨j, old_return (fun l hl => (he l hl).symm) hk' hj⟩
  rw [place, place, dite_eq_right hx, dite_eq_right hy]

private theorem stay_agree (he : ∀ j < M, e j = f j) (hk : k < middle S H e M)
    (hs : inStay S H f m k) : inStay S H e m k := by
  have hk' : k < middle S H f M := hk.trans_eq (middle_agree he le_rfl)
  have hm : m ≤ M := by
    by_contra! h
    have h₁ := halfCut_mono S H f (show 2*M ≤ 2*(m-1)+1 by omega)
    rw [halfCut_even, halfCut_odd, Nat.sub_add_cancel (by omega : 1 ≤ m)] at h₁
    exact hk'.not_ge (h₁.trans hs.1)
  refine ⟨(in_agree he hm).le.trans hs.1, ?_⟩
  rcases hm.eq_or_lt with rfl|hlt
  · exact hk.trans_le (middle_le_out ..)
  exact hs.2.trans_eq (out_agree he hlt).symm

private theorem line_agree {U : ℕ → Op} {v : Plane}
    (ht : LineControl U g t v B c θ) (hg : ∀ j < t, g j = g' j) :
    LineControl U g' t v B c θ := by
  have hd (a b : ℕ) (h : a+b ≤ t) : divisor g a b = divisor g' a b := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hg _ (by have := Finset.mem_range.mp hj; omega)
  refine ⟨?_, ?_, ht.2.2⟩
  · intro a b hab
    rw [segment_scaled, ← hd a b hab, ← segment_scaled]
    exact ht.1 a b hab
  · rw [Pull, ← hd 0 t (by omega)]
    exact ht.2.1

private theorem tracks_agree (he : ∀ j < M, e j = f j)
    (ht : t ≤ middle S H e M)
    (hx : Tracks r i μ S H e (divisors r S H e T i) s t) :
    Tracks r i μ S H f (divisors r S H f T i) s t := by
  intro j hj hj' m hm hs
  have h := hj'.trans_le ht
  rw [← divisors_agree he h]
  exact hx j hj hj' m hm (stay_agree he h hs)

theorem preparedBands (he : ∀ j < M, e j = f j) (hK : 1 ≤ K)
    (hb : PreparedBands r S H e K M T B c θ μ) :
    PreparedBands r S H f K M T B c θ μ := by
  intro i
  have ps (hi : introEdge i ≤ M) :
      pastStart S H f K i = pastStart S H e K i :=
    (middle_agree he ((start_le_intro hK i).trans hi)).symm
  have pt (hi : introEdge i ≤ M) : pastStop S H f i = pastStop S H e i :=
    (middle_agree he hi).symm
  have hp (hi : introEdge i ≤ M) : pastStop S H e i ≤ middle S H e M :=
    (middle_strict S H e).monotone hi
  have fs (hi : removeEdge i+1 ≤ M) : futureStart S H f i = futureStart S H e i :=
    (middle_agree he hi).symm
  have ft : futureStop S H f K M i = futureStop S H e K M i :=
    (middle_agree he (show endMark K M i ≤ M from min_le_right _ _)).symm
  have hf : futureStop S H e K M i ≤ middle S H e M :=
    (middle_strict S H e).monotone (min_le_right _ _)
  obtain ⟨⟨hl,hr⟩,ha,hb'⟩ := hb i
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro hi v hv hv'
    dsimp only
    rw [ps hi, pt hi]
    refine line_agree (hl hi v hv hv') ?_
    intro j hj
    have h₀ := hp hi
    unfold magnitude shift
    rw [divisors_agree he (by omega : pastStart S H e K i + j < middle S H e M)]
  · intro hi v hv hv'
    dsimp only
    rw [fs hi, ft]
    refine line_agree (hr hi v hv hv') ?_
    intro j hj
    unfold magnitude mirror
    rw [divisors_agree he (by omega : futureStop S H e K M i - (j+1) < middle S H e M)]
  · intro hi
    rw [ps hi, pt hi]
    exact tracks_agree he (hp hi) (ha hi)
  · by_cases hi : removeEdge i+1 ≤ M
    · rw [fs hi, ft]
      exact tracks_agree he hf hb'
    have ht : futureStop S H f K M i ≤ futureStart S H f i :=
      (middle_strict S H f).monotone ((min_le_right _ M).trans (le_of_not_ge hi))
    intro j hj hj'
    exact (hj'.not_ge (ht.trans hj)).elim

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
