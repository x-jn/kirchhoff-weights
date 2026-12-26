module

public import Kirchhoff.Cascade.Growth

public import Kirchhoff.Cascade.Bands
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous waiting times

A window of `M + 1` consecutive integers suffices for `M` tests. For a fixed
angle and an arbitrary phase shift, two failures would contradict the
positive minimum of the finitely many sine differences. This keeps the
choice of threshold independent of the initial generation parameter and
of the previous waits.
-/

namespace Kirchhoff.Cascade.Waiting

open Finset

/-- Only the first `M` nonzero differences enter the choice of threshold. -/
def Nonresonant (M : ℕ) (θ : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ M → Real.sin (2 * (d : ℝ) * θ) ≠ 0

theorem nonresonant_of_irrational {θ : ℝ} (hθ : Irrational (θ / Real.pi)) (M : ℕ) :
    Nonresonant M θ := by
  intro d hd _
  rw [Real.sin_ne_zero_iff]
  intro n hn
  have hpos : 0 < (2 : ℤ) * d := by omega
  apply (irrational_iff_ne_rational _).mp hθ n (2 * d) hpos.ne'
  rw [div_eq_div_iff Real.pi_ne_zero (Int.cast_ne_zero.mpr hpos.ne')]
  push_cast
  rw [hn]
  ring

/-- One positive separation works for every angle in the finite list.
The list or the difference set may be empty. -/
theorem separation {M : ℕ} {angles : Finset ℝ}
    (hθ : ∀ θ ∈ angles, Nonresonant M θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ ∈ angles, ∀ d : ℕ, 1 ≤ d → d ≤ M →
      2 * η ≤ |Real.sin (2 * (d : ℝ) * θ)| := by
  let S := angles ×ˢ Icc 1 M
  let f : ℝ × ℕ → ℝ := fun p => |Real.sin (2 * (p.2 : ℝ) * p.1)|
  by_cases h : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := exists_min_image S f h
    obtain ⟨hpθ,hpd⟩ := mem_product.mp hp
    obtain ⟨hd,hd'⟩ := mem_Icc.mp hpd
    have hpos : 0 < f p := abs_pos.mpr (hθ p.1 hpθ p.2 hd hd')
    refine ⟨f p / 2, half_pos hpos, ?_⟩
    intro θ ha d hl hu
    rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
    exact hmin (θ,d) (mem_product.mpr ⟨ha, mem_Icc.mpr ⟨hl,hu⟩⟩)
  · refine ⟨1, one_pos, ?_⟩
    intro θ ha d hl hu
    exact (h ⟨(θ,d), mem_product.mpr ⟨ha, mem_Icc.mpr ⟨hl,hu⟩⟩⟩).elim

theorem abs_sin_sub_le (x y : ℝ) :
    |Real.sin (x - y)| ≤ |Real.cos x| + |Real.cos y| := by
  rw [Real.sin_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_comm |Real.cos x|]
  exact add_le_add
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

/-- A second failure within the same window is impossible, uniformly in the phase. -/
theorem separated {M a b : ℕ} {η θ : ℝ} (ζ : ℝ)
    (hsep : ∀ d : ℕ, 1 ≤ d → d ≤ M → 2 * η ≤ |Real.sin (2 * (d : ℝ) * θ)|)
    (hab : a < b) (hgap : b ≤ a + M)
    (ha : |Real.cos (2 * (a : ℝ) * θ + ζ)| < η)
    (hb : |Real.cos (2 * (b : ℝ) * θ + ζ)| < η) : False := by
  have h := hsep (b - a) (by omega) (by omega)
  rw [Nat.cast_sub hab.le,
    show 2 * ((b : ℝ) - a) * θ = (2 * b * θ + ζ) - (2 * a * θ + ζ) by ring] at h
  have hsum := h.trans (abs_sin_sub_le _ _)
  rw [two_mul η] at hsum
  exact (not_lt_of_ge hsum) (add_lt_add hb ha)

/-- Simultaneous choice on a window starting at any integer `A`. -/
theorem pick {ι : Type*} {M : ℕ} {η : ℝ}
    (s : Finset ι) (hcard : s.card ≤ M) (θ ζ : ι → ℝ)
    (hsep : ∀ t ∈ s, ∀ d : ℕ, 1 ≤ d → d ≤ M →
      2 * η ≤ |Real.sin (2 * (d : ℝ) * θ t)|) (A : ℕ) :
    ∃ n ∈ Icc A (A + M), ∀ t ∈ s, η ≤ |Real.cos (2 * (n : ℝ) * θ t + ζ t)| := by
  classical
  let W := Icc A (A + M)
  let bad := fun t => W.filter fun n : ℕ => |Real.cos (2 * (n : ℝ) * θ t + ζ t)| < η
  have hbad : ∀ t ∈ s, (bad t).card ≤ 1 := by
    intro t ht
    rw [card_le_one_iff]
    intro a b ha hb
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    rw [show W = Icc A (A + M) from rfl, mem_Icc] at ha hb
    rcases lt_trichotomy a b with lt | eq | gt
    · exact (separated _ (hsep t ht) lt (by omega) ha' hb').elim
    · exact eq
    · exact (separated _ (hsep t ht) gt (by omega) hb' ha').elim
  have hu : (s.biUnion bad).card < W.card := by
    calc
      _ ≤ ∑ t ∈ s, (bad t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ s, 1 := sum_le_sum hbad
      _ = s.card := by simp
      _ ≤ M := hcard
      _ < W.card := by unfold W; rw [Nat.card_Icc]; omega
  obtain ⟨n, hn, hgood⟩ := exists_mem_notMem_of_card_lt_card hu
  refine ⟨n, hn, ?_⟩
  intro t ht
  exact le_of_not_gt fun h => hgood (mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨hn,h⟩⟩)

/-- Phase shifts may depend on every earlier wait, including those in
previous generations. The type of the history enforces this restriction. -/
abbrev Phases := (m : ℕ) → TestId → (Fin m → ℕ) → ℝ

set_option linter.concreteInstances false
variable [Growth]

/-- Nominal number of returns for a mark, including marks at a join. -/
noncomputable def base (J m : ℕ) := waitBase J (m / 4)

def passes (η : ℝ) (θ : ℕ → TestId → ℝ) (ζ : Phases) (n : ℕ → ℕ)
    (m : ℕ) (t : TestId) : Prop :=
  η ≤ |Real.cos (2 * (n m : ℝ) * θ m t + ζ m t (fun j => n j))|

omit [Growth] in
theorem chronological
    (P : (m : ℕ) → (Fin m → ℕ) → ℕ → Prop)
    (hp : ∀ m past, ∃ k, P m past k) :
    ∃ n : ℕ → ℕ, ∀ m, P m (fun j => n j) (n m) := by
  let step : (m : ℕ) → ((j : ℕ) → j < m → ℕ) → ℕ := fun m prev =>
    (hp m (fun j => prev j j.isLt)).choose
  let n : ℕ → ℕ := fun m => Nat.strongRecOn (motive := fun _ => ℕ) m step
  refine ⟨n, fun m => ?_⟩
  have heq : n m = (hp m (fun j => n j)).choose := Nat.strongRecOn_eq step m
  exact heq.symm ▸ (hp m (fun j => n j)).choose_spec

/-- One threshold for the entire infinite chronology and every finite
truncation. The window has exactly `2 * (2 * K + 1) + 1` choices. -/
theorem choose_waits_of_nonresonant (K : ℕ) {angles : Finset ℝ}
    (hn : ∀ θ ∈ angles, Nonresonant (2 * (2 * K + 1)) θ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (H : Label → ℕ → Prop) (θ : ℕ → TestId → ℝ),
        (∀ m, ∀ t ∈ waitingTests K H m, θ m t ∈ angles) →
        ∀ (ζ : Phases) (J : ℕ), ∃ n : ℕ → ℕ,
          (∀ m, n m ∈ Icc (base J m) (base J m + 2 * (2 * K + 1))) ∧
          (∀ m, ∀ t ∈ waitingTests K H m, passes η θ ζ n m t) ∧
          (∀ N m, ∀ t ∈ finiteTests K N H m, passes η θ ζ n m t) := by
  obtain ⟨η, hη, hsep⟩ := separation hn
  refine ⟨η, hη, ?_⟩
  intro H θ ha ζ J
  let P := fun (m : ℕ) (past : Fin m → ℕ) (k : ℕ) =>
    k ∈ Icc (base J m) (base J m + 2 * (2 * K + 1)) ∧
    ∀ t ∈ waitingTests K H m, η ≤ |Real.cos (2 * (k : ℝ) * θ m t + ζ m t past)|
  have hp : ∀ m past, ∃ k, P m past k := by
    intro m past
    exact pick _ (waitingTests_card_le K H m) (θ m) (fun t => ζ m t past)
      (fun t ht => hsep _ (ha m t ht)) (base J m)
  obtain ⟨n, hn'⟩ := chronological P hp
  have hall : ∀ m, ∀ t ∈ waitingTests K H m, passes η θ ζ n m t :=
    fun m => (hn' m).2
  exact ⟨n, fun m => (hn' m).1, hall, pass_all_truncations hall⟩

/-- Irrational elliptic angles satisfy all the required finite separations. -/
theorem choose_waits (K : ℕ) {angles : Finset ℝ}
    (hθ : ∀ θ ∈ angles, Irrational (θ / Real.pi)) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (H : Label → ℕ → Prop) (θ : ℕ → TestId → ℝ),
        (∀ m, ∀ t ∈ waitingTests K H m, θ m t ∈ angles) →
        ∀ (ζ : Phases) (J : ℕ), ∃ n : ℕ → ℕ,
          (∀ m, n m ∈ Icc (base J m) (base J m + 2 * (2 * K + 1))) ∧
          (∀ m, ∀ t ∈ waitingTests K H m, passes η θ ζ n m t) ∧
          (∀ N m, ∀ t ∈ finiteTests K N H m, passes η θ ζ n m t) :=
  choose_waits_of_nonresonant K (angles := angles)
    fun θ h => nonresonant_of_irrational (hθ θ h) _

end Kirchhoff.Cascade.Waiting
