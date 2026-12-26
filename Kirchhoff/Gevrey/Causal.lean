module

public import Kirchhoff.Cascade.BandLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# A single choice of integer counts for all clipped finite solutions

The count is an input to a family of finite problems. A test forbids an
integer if *some* later continuation, cutoff and corresponding solution
fail it. Two different forbidden integers would give two actual witnesses
with the same strict prefix. The angle comparison for those two witnesses
and the finite sine separation rule this out. Thus the choice takes place
outside the continuous finite problem and requires no selection of solutions.

The indexing, finite sine separation and chronological recursion come from
Jianuo Xu, `Kirchhoff/Cascade/Bands.lean`, `Waiting.lean` and `Gap.lean`,
revision 4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.Causal

open Cascade Cascade.BandLimit Cascade.Directions
open Finset


/-- The number of exclusions, one fewer than the number of available counts. -/
abbrev budget (K : ℕ) := 2 * (2 * K + 1)

/-- Every clock is allowed, including clocks unrelated to the nominal
Gaussian schedule. Only the width of the integer windows enters here. -/
def Window (K : ℕ) (base n : ℕ → ℕ) : Prop :=
  ∀ m, n m ∈ Icc (base m) (base m + budget K)

/-- A finite clipped solution is observed through the list of counts, its
cutoff and the real angle accumulated on each elliptic half-stay. Values
on other slots are ignored. A set of runs can contain many solutions for
one list and cutoff. -/
structure Run where
  count : ℕ → ℕ
  cutoff : ℕ
  phase : Label → ℕ → ℝ

/-- Both points retain the same test. Only counts strictly before the
selected mark must agree. Either cutoff may be larger. -/
structure Pair (K : ℕ) (H : Label → ℕ → Prop) (base : ℕ → ℕ)
    (m : ℕ) (t : TestId) (x y : Run) : Prop where
  left : Window K base x.count
  right : Window K base y.count
  keepLeft : t ∈ finiteTests K x.cutoff H m
  keepRight : t ∈ finiteTests K y.cutoff H m
  past : ∀ j < m, x.count j = y.count j
  step : x.count m < y.count m

variable {K m : ℕ} {H : Label → ℕ → Prop} {base : ℕ → ℕ}
  {t : TestId} {x y : Run}

theorem Pair.range (p : Pair K H base m t x y) :
    1 ≤ y.count m - x.count m ∧ y.count m - x.count m ≤ budget K := by
  have hl := (mem_Icc.mp (p.left m)).1
  have hr := (mem_Icc.mp (p.right m)).2
  have h := p.step
  omega

theorem Pair.test (p : Pair K H base m t x y) :
    WaitingTest (bands K) H m t.1 t.2.1 t.2.2 :=
  mem_waitingTests.mp (finiteTests_subset _ _ _ _ p.keepLeft)

theorem Pair.internal (p : Pair K H base m t x y) :
    0 < m ∧ m < 4 * x.cutoff ∧ m < 4 * y.cutoff := by
  have hx := (mem_finiteTests.mp p.keepLeft).both_halves
  have hy := (mem_finiteTests.mp p.keepRight).both_halves
  exact ⟨hx.1, ((mem_trim_iff ..).mp hx.2.2).2.1, ((mem_trim_iff ..).mp hy.2.2).2.1⟩

/-- Each test forbids at most one integer across *all* continuations.
The resulting schedule actually protects a selected test under arbitrary
changes of the strict future. -/
theorem choose_prefix (K : ℕ) (H : Label → ℕ → Prop) (base : ℕ → ℕ)
    (runs : Set Run) (pass : Run → ℕ → TestId → Prop)
    (sep : ∀ m t, ∀ x ∈ runs, ∀ y ∈ runs, Pair K H base m t x y →
      ¬pass x m t → ¬pass y m t → False) :
    ∃ n : ℕ → ℕ, Window K base n ∧
      ∀ m, ∀ x ∈ runs, Window K base x.count → (∀ j ≤ m, x.count j = n j) →
        ∀ t ∈ finiteTests K x.cutoff H m, pass x m t := by
  classical
  let allowed (m : ℕ) (past : Fin m → ℕ) (k : ℕ) :=
    k ∈ Icc (base m) (base m + budget K) ∧
    ∀ x ∈ runs, Window K base x.count → (∀ j : Fin m, x.count j = past j) →
      x.count m = k → ∀ t ∈ finiteTests K x.cutoff H m, pass x m t
  have step : ∀ m past, ∃ k, allowed m past k := by
    intro m past
    let W := Icc (base m) (base m + budget K)
    let bad (t : TestId) := W.filter fun k =>
      ∃ x ∈ runs, Window K base x.count ∧ (∀ j : Fin m, x.count j = past j) ∧
      x.count m = k ∧ t ∈ finiteTests K x.cutoff H m ∧ ¬pass x m t
    have unique (t : TestId) : (bad t).card ≤ 1 := by
      have noTwo : ∀ a b : ℕ, a ∈ bad t → b ∈ bad t → a < b → False := by
        intro a b ha hb hlt
        obtain ⟨_,x,hx,wx,px,hxa,kx,bx⟩ := mem_filter.mp ha
        obtain ⟨_,y,hy,wy,py,hyb,ky,by'⟩ := mem_filter.mp hb
        exact sep m t x hx y hy ⟨wx,wy,kx,ky,
          fun j hj => (px ⟨j,hj⟩).trans (py ⟨j,hj⟩).symm, by rwa [hxa, hyb]⟩ bx by'
      rw [card_le_one_iff]
      exact fun ha hb => le_antisymm (le_of_not_gt (noTwo _ _ hb ha))
        (le_of_not_gt (noTwo _ _ ha hb))
    have hcard : ((waitingTests K H m).biUnion bad).card < W.card := by
      calc
        _ ≤ ∑ t ∈ waitingTests K H m, (bad t).card := card_biUnion_le
        _ ≤ ∑ _t ∈ waitingTests K H m, 1 := sum_le_sum fun t _ => unique t
        _ = (waitingTests K H m).card := by simp
        _ ≤ budget K := waitingTests_card_le ..
        _ < W.card := by unfold W; rw [Nat.card_Icc]; omega
    obtain ⟨k, hk, safe⟩ := exists_mem_notMem_of_card_lt_card hcard
    refine ⟨k, hk, ?_⟩
    intro x hx hw hp he t ht
    by_contra hfail
    exact safe (mem_biUnion.mpr ⟨t, finiteTests_subset _ _ _ _ ht,
      mem_filter.mpr ⟨hk, x, hx, hw, hp, he, ht, hfail⟩⟩)
  obtain ⟨n,hn⟩ := Waiting.chronological allowed step
  exact ⟨n, fun m => (hn m).1, fun m x hx hw hp =>
    (hn m).2 x hx hw (fun j => hp _ j.isLt.le) (hp m le_rfl)⟩

/-- Robustness of a real rotation in the nominal complex structure. -/
theorem turn_lipschitz (A : Op) (φ ψ : ℝ) :
    ‖Elliptic.turn A φ - Elliptic.turn A ψ‖ ≤ (1 + ‖A‖) * |φ - ψ| := by
  rw [Elliptic.turn, Elliptic.turn, add_sub_add_comm, ← sub_smul, ← sub_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_one, mul_one,
    add_mul, one_mul, mul_comm ‖A‖]
  exact add_le_add (Real.abs_cos_sub_cos_le _ _)
    (mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le _ _) (norm_nonneg _))

/-- The incoming vector and the accumulated angle may both vary. The
amplitude and sine bounds are fixed independently of either choice.
There is no need to control a branch of the argument of the amplitude. -/
theorem no_two_small {A : Op} {w : Row} {v v' : Plane}
    {C a η ε c φ φ' offset : ℝ}
    (hC : 1 + ‖A‖ ≤ C) (hη : 0 < η) (hε' : ε ≤ 1)
    (hc : 0 < c) (hsmall : 3 * c + 2 * C * ε ≤ 2 * η * a)
    (hamp : a * ‖w‖ * ‖v‖ ≤ ‖Elliptic.amp A w v‖)
    (hsep : 2 * η ≤ |Real.sin offset|)
    (hangle : |φ' - (φ + offset)| ≤ ε) (hvec : ‖v' - v‖ ≤ ε * ‖v‖)
    (bad : |w (Elliptic.turn A φ v)| < c * ‖w‖ * ‖v‖)
    (bad' : |w (Elliptic.turn A φ' v')| < c * ‖w‖ * ‖v'‖) : False := by
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have center :
      2 * η * a * ‖w‖ * ‖v‖ ≤
        |w (Elliptic.turn A φ v)| + |w (Elliptic.turn A (φ + offset) v)| := by
    rw [Elliptic.eval_turn, Elliptic.eval_turn, abs_mul, abs_mul, abs_norm, ← mul_add]
    have ht := Waiting.abs_sin_sub_le (φ + offset + (Elliptic.amp A w v).arg)
      (φ + (Elliptic.amp A w v).arg)
    rw [show φ + offset + (Elliptic.amp A w v).arg - (φ + (Elliptic.amp A w v).arg) =
      offset by ring, add_comm] at ht
    rw [show 2 * η * a * ‖w‖ * ‖v‖ = a * ‖w‖ * ‖v‖ * (2 * η) by ring]
    exact mul_le_mul hamp (hsep.trans ht) (by positivity) (norm_nonneg _)
  have hv' : ‖v'‖ ≤ 2 * ‖v‖ := by
    linarith only [norm_le_norm_sub_add v' v, hvec,
      mul_le_mul_of_nonneg_right hε' (norm_nonneg v)]
  have herror :
      ‖Elliptic.turn A φ' v' - Elliptic.turn A (φ + offset) v‖ ≤ 2 * C * ε * ‖v‖ := by
    have hdiff : ‖Elliptic.turn A φ' - Elliptic.turn A (φ + offset)‖ ≤ C * ε :=
      (turn_lipschitz ..).trans (mul_le_mul hC hangle (abs_nonneg _) hC0.le)
    have hsplit :
        Elliptic.turn A φ' v' - Elliptic.turn A (φ + offset) v =
          Elliptic.turn A φ' (v' - v) +
            (Elliptic.turn A φ' - Elliptic.turn A (φ + offset)) v := by
      rw [map_sub, show (Elliptic.turn A φ' - Elliptic.turn A (φ + offset)) v =
        Elliptic.turn A φ' v - Elliptic.turn A (φ + offset) v from rfl]
      abel
    rw [hsplit]
    refine (norm_add_le ..).trans ?_
    calc
      _ ≤ C * (ε * ‖v‖) + (C * ε) * ‖v‖ :=
        add_le_add (((Elliptic.turn A φ').le_opNorm _).trans
          (mul_le_mul ((Elliptic.norm_turn_le ..).trans hC) hvec (norm_nonneg _) hC0.le))
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)))
      _ = _ := by ring
  have hwerr :
      |w (Elliptic.turn A (φ + offset) v)| ≤
        ‖w‖ * (2 * C * ε * ‖v‖) + |w (Elliptic.turn A φ' v')| := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
    rw [norm_sub_rev, ← map_sub]
    exact (w.le_opNorm _).trans (mul_le_mul_of_nonneg_left herror (norm_nonneg _))
  have htotal := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall (norm_nonneg w)) (norm_nonneg v)
  linarith only [center, hwerr, bad, bad', htotal,
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ c * ‖w‖ by positivity)]

end Kirchhoff.Gevrey.Causal
