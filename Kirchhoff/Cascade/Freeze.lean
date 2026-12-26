module

public import Kirchhoff.Cascade.Bands
public import Kirchhoff.Cascade.Gaussian
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Terminal energy offsets and freezing on the trial set

Time on edge `m` is indexed by the nodes `0, …, n m`. The extra index
`(4 * N, 0)` stores the terminal node. None of the estimates below uses a
flow equation or assumes that consecutive short arcs match.
-/

noncomputable section

namespace Kirchhoff.Cascade.Freeze

set_option linter.concreteInstances false

open Finset Filter

/-- A terminal offset. The two labels of generation `N` are excluded. -/
def terminal (N : ℕ) (z : Label → ℝ) : ℝ := ∑ i ∈ terminalLabels N, z i ^ 2

/-- Passive squared amplitude on edge `m`. -/
def passive (N m : ℕ) (z : Label → ℝ) : ℝ := ∑ i ∈ passiveLabels N m, z i ^ 2

/-- Trial constraints needed for a single component. The slow estimate will
use labels that are passive on every subsequent edge. -/
structure TrialBounds (N : ℕ) (n : ℕ → ℕ) (a C : ℝ) (r : ℕ → ℝ)
    (z : ℕ → ℕ → Label → ℝ) : Prop where
  bound : ∀ m < 4 * N, ∀ k ≤ n m, ∀ i ∈ passiveLabels N m, |z m k i| ≤ r i.1
  slow : ∀ m < 4 * N, ∀ k < n m, ∀ i : Label, i.1 < m / 4 →
    |z m (k + 1) i - z m k i| ≤ C * (a ^ i.1 / a ^ (m / 4)) * r i.1
  join : ∀ m < 4 * N, ∀ i ∈ terminalLabels N, z m (n m) i = z (m + 1) 0 i

variable {N m k j : ℕ} {n : ℕ → ℕ} {a C : ℝ} {r : ℕ → ℝ}
  {z : ℕ → ℕ → Label → ℝ} {i : Label}

theorem terminal_nonneg (N : ℕ) (x : Label → ℝ) : 0 ≤ terminal N x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem passive_nonneg (N m : ℕ) (x : Label → ℝ) : 0 ≤ passive N m x :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- The terminal sum is unchanged by arbitrary changes to the final active pair. -/
theorem terminal_congr {x y : Label → ℝ} (h : ∀ i : Label, i.1 < N → x i = y i) :
    terminal N x = terminal N y :=
  sum_congr rfl fun i hi => by rw [h i (mem_terminalLabels.mp hi)]

/-- The last edge is planar, so its passive labels are precisely the terminal labels. -/
theorem last_passive (hN : 0 < N) : passiveLabels N (4 * N - 1) = terminalLabels N := by
  have hlast : 4 * N - 1 = 4 * (N - 1) + 3 := by omega
  rw [passiveLabels, terminal_eq, activeAt, hlast, support_after_G,
    show 4 * (N - 1) + 3 + 1 = 4 * N by omega, support_start, Nat.sub_add_cancel hN,
    union_self]

theorem TrialBounds.at_terminal (hz : TrialBounds N n a C r z) (hi : i ∈ terminalLabels N) :
    |z (4 * N) 0 i| ≤ r i.1 := by
  have hN : 0 < N := by have := mem_terminalLabels.mp hi; omega
  have hlast : 4 * N - 1 < 4 * N := by omega
  have hj := hz.join _ hlast i hi
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 4 * N)] at hj
  rw [← hj]
  exact hz.bound _ hlast _ le_rfl i (by rwa [last_passive hN])

theorem sum_labels (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s ×ˢ (univ : Finset Letter), f i.1) = 2 * ∑ l ∈ s, f l := by
  simp [sum_product, mul_sum]

theorem TrialBounds.offset_bound (hz : TrialBounds N n a C r z)
    (hs : Summable (fun l => r l ^ 2)) :
    terminal N (z (4 * N) 0) ≤ 2 * ∑' l, r l ^ 2 := by
  calc
    _ ≤ ∑ i ∈ terminalLabels N, r i.1 ^ 2 := by
      apply sum_le_sum
      intro i hi
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz.at_terminal hi) _
    _ = 2 * ∑ l ∈ range N, r l ^ 2 := sum_labels _ (fun l => r l ^ 2)
    _ ≤ _ := by gcongr; exact hs.sum_le_tsum _ fun _ _ => sq_nonneg _

/-- Sum a step-wise estimate, starting anywhere on an edge. -/
theorem telescope {f : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hk : k ≤ m)
    (h : ∀ s < m, |f (s + 1) - f s| ≤ D) : |f m - f k| ≤ m * D := by
  rw [← sum_Ico_sub f hk]
  calc
    _ ≤ ∑ s ∈ Ico k m, |f (s + 1) - f s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Ico k m, D := sum_le_sum fun s hs => h s (mem_Ico.mp hs).2
    _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Ico]; gcongr; omega

/-- Cost of the suffix of an edge, including the common copy of its final node. -/
theorem TrialBounds.edge (hz : TrialBounds N n a C r z) (ha : 0 < a) (hC : 0 ≤ C)
    (hm : m < 4 * N) (hk : k ≤ n m) (hi : i.1 < m / 4) :
    |z (m + 1) 0 i - z m k i| ≤
      C * a ^ i.1 * r i.1 * (n m / a ^ (m / 4)) := by
  have hp := slow_passive hi le_rfl hm
  have hr : 0 ≤ r i.1 := (abs_nonneg _).trans (hz.bound m hm k hk _ hp.1)
  rw [← hz.join m hm i hp.2]
  calc
    _ ≤ n m * (C * (a ^ i.1 / a ^ (m / 4)) * r i.1) := by
      exact telescope (f := fun s => z m s i) (by positivity) hk
        fun s hs => hz.slow _ hm s hs i hi
    _ = _ := by ring

/-- At any node in generation `j`, an older component can be compared with
the corresponding terminal component using only the slow trial differences. -/
theorem TrialBounds.old (hz : TrialBounds N n a C r z) (ha : 0 < a) (hC : 0 ≤ C)
    (hm : m < 4 * N) (hk : k ≤ n m) (hi : i.1 < m / 4) :
    |z m k i - z (4 * N) 0 i| ≤
      C * a ^ i.1 * r i.1 * (∑ p ∈ Ico m (4 * N), n p / a ^ (p / 4)) := by
  let f (p : ℕ) := z p 0 i
  let A := C * a ^ i.1 * r i.1
  have hedge (p) (hp : p ∈ Ico (m + 1) (4 * N)) :
      |f (p + 1) - f p| ≤ A * (n p / a ^ (p / 4)) :=
    hz.edge ha hC (mem_Ico.mp hp).2 (Nat.zero_le _) (by
      have := (mem_Ico.mp hp).1; omega)
  calc
    _ = |f (4 * N) - z m k i| := abs_sub_comm _ _
    _ ≤ |f (4 * N) - f (m + 1)| + |f (m + 1) - z m k i| := abs_sub_le _ _ _
    _ ≤ (∑ p ∈ Ico (m + 1) (4 * N), A * (n p / a ^ (p / 4))) +
        A * (n m / a ^ (m / 4)) := by
      refine add_le_add ?_ (hz.edge ha hC hm hk hi)
      rw [← sum_Ico_sub f (by omega : m + 1 ≤ 4 * N)]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hedge)
    _ = _ := by
      rw [← mul_sum, sum_eq_sum_Ico_succ_bot hm, mul_add, add_comm]

/-- Regroup four successive chronological edges into one generation. -/
theorem four_edges (f : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ range (4 * N), f (m / 4)) = 4 * ∑ j ∈ range N, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ N]
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero]
    rw [show 4 * N / 4 = N by omega, show (4 * N + 1) / 4 = N by omega,
      show (4 * N + 2) / 4 = N by omega, show (4 * N + 3) / 4 = N by omega]
    ring

theorem four_edges_Ico (f : ℕ → ℝ) (hj : j ≤ N) :
    (∑ m ∈ Ico (4 * j) (4 * N), f (m / 4)) = 4 * ∑ l ∈ Ico j N, f l := by
  rw [sum_Ico_eq_add_neg _ (by omega), four_edges, four_edges,
    sum_Ico_eq_add_neg _ hj, mul_add, mul_neg]

variable {J : ℕ} {D : ℝ}

/-- A single constant controls the suffix length for every truncation. Add
one extra step to cover observations in the interior of the first short arc. -/
theorem suffix_bound [Growth] (hJ : 1 ≤ J) (ha : 0 < a) (hC : 0 ≤ C) (hm : m < 4 * N)
    (hn : ∀ p < 4 * N, (n p : ℝ) ≤ C * H J (p / 4))
    (ht : Summable (fun l : ℕ => H J (m / 4 + l) / a ^ (m / 4 + l)) ∧
      (∑' l : ℕ, H J (m / 4 + l) / a ^ (m / 4 + l)) ≤
        D * H J (m / 4) * (a ^ (m / 4))⁻¹) :
    (a ^ (m / 4))⁻¹ + (∑ p ∈ Ico m (4 * N), n p / a ^ (p / 4)) ≤
      (1 + 4 * C * D) * (H J (m / 4) * (a ^ (m / 4))⁻¹) := by
  let j := m / 4
  let f (l : ℕ) := H J l / a ^ l
  have hj : j ≤ N := by dsimp [j]; omega
  have hf (l : ℕ) : 0 ≤ f l := div_nonneg (Gaussian.H_nonneg J l) (by positivity)
  have hsum : (∑ p ∈ Ico m (4 * N), n p / a ^ (p / 4)) ≤
      C * (4 * (D * H J j * (a ^ j)⁻¹)) := by
    calc
      _ ≤ ∑ p ∈ Ico m (4 * N), C * f (p / 4) := by
        refine sum_le_sum fun p hp => ?_
        dsimp [f]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hn p (mem_Ico.mp hp).2) (by positivity)
      _ ≤ C * ∑ p ∈ Ico (4 * j) (4 * N), f (p / 4) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
          fun p _ _ => hf _) hC
        exact Ico_subset_Ico (by dsimp [j]; omega) le_rfl
      _ ≤ _ := by
        rw [four_edges_Ico _ hj, sum_Ico_eq_sum_range]
        gcongr
        exact (ht.1.sum_le_tsum _ fun l _ => hf (j + l)).trans ht.2
  calc
    _ ≤ H J j * (a ^ j)⁻¹ + C * (4 * (D * H J j * (a ^ j)⁻¹)) :=
      add_le_add (le_mul_of_one_le_left (by positivity) (Gaussian.H_one_le hJ _)) hsum
    _ = _ := by dsimp [j]; ring

/-- A point on a short arc. At a node the second condition is automatic.
Inside a step it follows by integrating the passive equation over that step. -/
structure Observation (N m : ℕ) (a C : ℝ) (r : ℕ → ℝ) (start now : Label → ℝ) : Prop where
  bound : ∀ i ∈ passiveLabels N m, |now i| ≤ C * r i.1
  step : ∀ i : Label, i.1 < m / 4 →
    |now i - start i| ≤ C * (a ^ i.1 / a ^ (m / 4)) * r i.1

variable {u : Label → ℝ}

theorem TrialBounds.observe (hz : TrialBounds N n a C r z) (ha : 0 < a)
    (hC : 1 ≤ C) (hm : m < 4 * N) (hk : k ≤ n m) :
    Observation N m a C r (z m k) (z m k) where
  bound i hi := by
    have h := hz.bound m hm k hk i hi
    exact h.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h) hC)
  step i hi := by
    have hr : 0 ≤ r i.1 :=
      (abs_nonneg _).trans (hz.bound m hm k hk i (slow_passive hi le_rfl hm).1)
    rw [sub_self, abs_zero]
    have : 0 ≤ C := zero_le_one.trans hC
    positivity

theorem TrialBounds.old_observation (hz : TrialBounds N n a C r z) (ha : 0 < a) (hC : 0 ≤ C)
    (hm : m < 4 * N) (hk : k ≤ n m) (hu : Observation N m a C r (z m k) u)
    (hi : i.1 < m / 4) :
    |u i - z (4 * N) 0 i| ≤ C * a ^ i.1 * r i.1 *
      ((a ^ (m / 4))⁻¹ + (∑ p ∈ Ico m (4 * N), n p / a ^ (p / 4))) := by
  refine (abs_sub_le _ (z m k i) _).trans ?_
  refine (add_le_add (hu.step i hi) (hz.old ha hC hm hk hi)).trans_eq ?_
  ring

theorem abs_sq_sub_bound {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |x ^ 2 - y ^ 2| ≤ 2 * M * |x - y| := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    ((add_le_add hx hy).trans_eq (two_mul M).symm)) (abs_nonneg _)

/-- Squared amplitude error of one old label. -/
theorem TrialBounds.old_sq (hz : TrialBounds N n a C r z) (ha : 0 < a) (hC : 1 ≤ C)
    (hm : m < 4 * N) (hk : k ≤ n m) (hu : Observation N m a C r (z m k) u)
    (hi : i.1 < m / 4) :
    |u i ^ 2 - z (4 * N) 0 i ^ 2| ≤
      2 * C ^ 2 * ((a ^ (m / 4))⁻¹ + (∑ p ∈ Ico m (4 * N), n p / a ^ (p / 4))) *
        (a ^ i.1 * r i.1 ^ 2) := by
  have hp := slow_passive hi le_rfl hm
  have h0 := hz.at_terminal hp.2
  have hr : 0 ≤ r i.1 := (abs_nonneg _).trans h0
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine (abs_sq_sub_bound (hu.bound i hp.1)
    (h0.trans (le_mul_of_one_le_left hr hC))).trans ?_
  refine (mul_le_mul_of_nonneg_left (hz.old_observation ha hC0 hm hk hu hi)
    (by positivity)).trans_eq ?_
  ring

/-- Each generation contributes at most two terms to either high-frequency sum. -/
theorem high_bound {s : Finset Label}
    (hb : ∀ i ∈ s, i.1 ≤ N) (hu : ∀ i ∈ s, |u i| ≤ C * r i.1)
    (hs : Summable (fun l : ℕ => r (j + l) ^ 2)) :
    (∑ i ∈ s \ terminalLabels j, u i ^ 2) ≤
      2 * C ^ 2 * ∑' l : ℕ, r (j + l) ^ 2 := by
  have hsub : s \ terminalLabels j ⊆ Ico j (N + 1) ×ˢ (univ : Finset Letter) := by
    intro i hi
    obtain ⟨him, hit⟩ := mem_sdiff.mp hi
    have h := hb i him
    simp only [mem_terminalLabels] at hit
    exact mem_product.mpr ⟨mem_Ico.mpr (by omega), mem_univ _⟩
  calc
    _ ≤ ∑ i ∈ s \ terminalLabels j, C ^ 2 * r i.1 ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu i (mem_sdiff.mp hi).1) _
    _ ≤ ∑ i ∈ Ico j (N + 1) ×ˢ (univ : Finset Letter), C ^ 2 * r i.1 ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 2 * C ^ 2 * ∑ l ∈ range (N + 1 - j), r (j + l) ^ 2 := by
      rw [sum_labels _ (fun l => C ^ 2 * r l ^ 2), ← mul_sum, sum_Ico_eq_sum_range,
          ← mul_assoc]
    _ ≤ _ := by gcongr; exact hs.sum_le_tsum _ fun _ _ => sq_nonneg _

theorem TrialBounds.low_sum (hz : TrialBounds N n a C r z) (ha : 0 < a) (hC : 1 ≤ C)
    (hm : m < 4 * N) (hk : k ≤ n m) (hu : Observation N m a C r (z m k) u) :
    |terminal (m / 4) u - terminal (m / 4) (z (4 * N) 0)| ≤
      4 * C ^ 2 * ((a ^ (m / 4))⁻¹ + (∑ p ∈ Ico m (4 * N), n p / a ^ (p / 4))) *
        ∑ l ∈ range (m / 4), a ^ l * r l ^ 2 := by
  let S := (a ^ (m / 4))⁻¹ + (∑ p ∈ Ico m (4 * N), n p / a ^ (p / 4))
  unfold terminal
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ terminalLabels (m / 4), 2 * C ^ 2 * S * (a ^ i.1 * r i.1 ^ 2) :=
      sum_le_sum fun i hi => hz.old_sq ha hC hm hk hu (mem_terminalLabels.mp hi)
    _ = _ := by
      rw [← mul_sum, terminalLabels, sum_labels _ (fun l => a ^ l * r l ^ 2)]
      unfold S
      ring

/-- Splitting both finite sums into the same old labels and two different
tails gives an estimate that is valid also at the two global endpoints. -/
theorem TrialBounds.split_bound (hz : TrialBounds N n a C r z) (ha : 0 < a) (hC : 1 ≤ C)
    (hm : m < 4 * N) (hk : k ≤ n m) (hu : Observation N m a C r (z m k) u)
    (hs : Summable (fun l : ℕ => r (m / 4 + l) ^ 2)) :
    |passive N m u - terminal N (z (4 * N) 0)| ≤ 4 * C ^ 2 *
      (((a ^ (m / 4))⁻¹ + (∑ p ∈ Ico m (4 * N), n p / a ^ (p / 4))) *
        (∑ l ∈ range (m / 4), a ^ l * r l ^ 2) + (∑' l : ℕ, r (m / 4 + l) ^ 2)) := by
  have hp : terminalLabels (m / 4) ⊆ passiveLabels N m :=
    fun _ hi => (slow_passive (mem_terminalLabels.mp hi) le_rfl hm).1
  have ht : terminalLabels (m / 4) ⊆ terminalLabels N :=
    fun _ hi => (slow_passive (mem_terminalLabels.mp hi) le_rfl hm).2
  have h₁ := high_bound (N := N) (fun i hi => (mem_passiveLabels.mp hi).1) hu.bound hs
  have h₂ := high_bound (s := terminalLabels N) (u := z (4 * N) 0) (N := N)
    (C := C) (fun _ hi => (mem_terminalLabels.mp hi).le) (fun i hi => by
      have h := hz.at_terminal hi
      exact h.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h) hC)) hs
  have hd := hz.low_sum ha hC hm hk hu
  have ha₁ := sum_sdiff (f := fun i => u i ^ 2) hp
  have ha₂ := sum_sdiff (f := fun i => z (4 * N) 0 i ^ 2) ht
  have hn₁ : 0 ≤ ∑ i ∈ passiveLabels N m \ terminalLabels (m / 4), u i ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hn₂ : 0 ≤ ∑ i ∈ terminalLabels N \ terminalLabels (m / 4), z (4 * N) 0 i ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  unfold passive terminal
  unfold terminal at hd
  obtain ⟨hleft, hright⟩ := abs_sub_le_iff.mp hd
  apply abs_sub_le_iff.mpr
  constructor <;> linarith only [h₁, h₂, hleft, hright, ha₁, ha₂, hn₁, hn₂]

variable {α κ : ℝ}

/-- Explicit §3.4 estimate. The first sum involves only generations strictly
before `m / 4`. The second controls the omitted active labels as well as the
upper edge of the finite cutoff. -/
theorem TrialBounds.freeze [Growth] (hz : TrialBounds N n a C (R α J) z)
    (hJ : 1 ≤ J) (hα : 0 < α) (ha : 0 < a) (hC : 1 ≤ C) (hD : 0 < D)
    (hm : m < 4 * N) (hk : k ≤ n m) (hu : Observation N m a C (R α J) (z m k) u)
    (hn : ∀ p < 4 * N, (n p : ℝ) ≤ C * H J (p / 4))
    (ht : Summable (fun l : ℕ => H J (m / 4 + l) / a ^ (m / 4 + l)) ∧
      (∑' l : ℕ, H J (m / 4 + l) / a ^ (m / 4 + l)) ≤
        D * H J (m / 4) * (a ^ (m / 4))⁻¹) :
    |passive N m u - terminal N (z (4 * N) 0)| ≤ 4 * C ^ 2 * (1 + 4 * C * D) *
      (H J (m / 4) * (a ^ (m / 4))⁻¹ *
        (∑ l ∈ range (m / 4), a ^ l * R α J l ^ 2) +
          (∑' l : ℕ, R α J (m / 4 + l) ^ 2)) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have ht₀ : 0 ≤ ∑' l : ℕ, R α J (m / 4 + l) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have h₁ : 1 ≤ 1 + 4 * C * D := le_add_of_nonneg_right (by positivity)
  refine (hz.split_bound ha hC hm hk hu (Gaussian.summable_tail hα J _)).trans ?_
  rw [mul_assoc (4 * C ^ 2), mul_add (1 + 4 * C * D), ← mul_assoc (1 + 4 * C * D)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_mul_of_one_le_left ht₀ h₁))
    (by positivity)
  exact mul_le_mul_of_nonneg_right (suffix_bound hJ ha hC0 hm hn ht)
    (sum_nonneg fun _ _ => by positivity)

/-- Uniformity of both terminal offsets over all edge counts and allowed tables. -/
theorem offsets_small [Growth] (hα : 0 < α) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} {n : ℕ → ℕ} {a C : ℝ}
      {z : ℕ → ℕ → Label → ℝ}, TrialBounds N n a C (R α J) z →
        0 ≤ terminal N (z (4 * N) 0) ∧ terminal N (z (4 * N) 0) < β / 2 := by
  have h : Tendsto (fun J : ℕ => ∑' l, R α J l ^ 2) atTop (nhds 0) := by
    simpa using Gaussian.weighted_R_sq_tendsto hα (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < β / 4 by positivity)]
    with J hJ N n a C z hz
  have hs : Summable (fun l => R α J l ^ 2) := by simpa using Gaussian.summable_tail hα J 0
  exact ⟨terminal_nonneg _ _, by linarith only [hz.offset_bound hs, hJ]⟩

/-- The error, measured relative to the square of the internal scale,
is uniformly small. Quantification over the truncation, edge lengths,
trial coordinates and observation point comes after choosing `J`. -/
theorem uniform_freeze [Growth] [Speed a] (hα : 0 < α) (ha : 1 < a) (hκ : 0 < κ)
    (h : κ = Real.log a / 3) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ {N m k : ℕ} {n : ℕ → ℕ} {x v : ℕ → ℕ → Label → ℝ}
      {u w : Label → ℝ},
      (∀ p < 4 * N, (n p : ℝ) ≤ C * H J (p / 4)) →
      TrialBounds N n a C (R α J) x → TrialBounds N n a C (R α J) v →
      m < 4 * N → k ≤ n m →
      Observation N m a C (R α J) (x m k) u → Observation N m a C (R α J) (v m k) w →
      |passive N m u - terminal N (x (4 * N) 0)| +
        |passive N m w - terminal N (v (4 * N) 0)| ≤ ε * δ κ J (m / 4) ^ 2 := by
  obtain ⟨D, hD, ht⟩ := Gaussian.duration_bound ha
  let A := 4 * C ^ 2 * (1 + 4 * C * D)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hA : 0 < A := by unfold A; positivity
  have ha0 := zero_lt_one.trans ha
  have hrate : Growth.rate ≤ Real.log a - 2 * κ := by
    linarith only [h, show Growth.rate = Real.log a / 3 from Speed.slope_eq]
  filter_upwards [eventually_ge_atTop 1, Gaussian.freeze_small hα ha hκ hrate
    (show 0 < ε / (2 * A) by positivity)] with J hJ hsmall N m k n x v u w hn hx hv hm hk hu hw
  have hs := (Gaussian.summable_weighted_R_sq hα ha0 J).sum_le_tsum
    (range (m / 4)) (fun _ _ => by positivity)
  have hsum := (add_le_add_left
    (mul_le_mul_of_nonneg_left hs
      (mul_nonneg (Gaussian.H_nonneg J (m / 4)) (by positivity : 0 ≤ (a ^ (m / 4))⁻¹)))
    _).trans (hsmall (m / 4))
  have hsum' := mul_le_mul_of_nonneg_left hsum hA.le
  have h₁ := (hx.freeze hJ hα ha0 hC hD hm hk hu hn (ht J hJ _)).trans hsum'
  have h₂ := (hv.freeze hJ hα ha0 hC hD hm hk hw hn (ht J hJ _)).trans hsum'
  refine (add_le_add h₁ h₂).trans_eq ?_
  field_simp
  ring

/-- In particular the estimate holds on the trial set before solving the
fixed point equations, including both copies of every middle. -/
theorem uniform_nodes [Growth] [Speed a] (hα : 0 < α) (ha : 1 < a) (hκ : 0 < κ)
    (h : κ = Real.log a / 3) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ {N m k : ℕ} {n : ℕ → ℕ} {x v : ℕ → ℕ → Label → ℝ},
      (∀ p < 4 * N, (n p : ℝ) ≤ C * H J (p / 4)) →
      TrialBounds N n a C (R α J) x → TrialBounds N n a C (R α J) v →
      m < 4 * N → k ≤ n m →
      |passive N m (x m k) - terminal N (x (4 * N) 0)| +
        |passive N m (v m k) - terminal N (v (4 * N) 0)| ≤ ε * δ κ J (m / 4) ^ 2 := by
  filter_upwards [uniform_freeze hα ha hκ h hC hε] with J hJ N m k n x v hn hx hv hm hk
  have ha0 := zero_lt_one.trans ha
  exact hJ hn hx hv hm hk (hx.observe ha0 hC hm hk) (hv.observe ha0 hC hm hk)

/-! ## Duration and number of trial arcs -/

/-- A fixed waiting window fits inside twice the prescribed scale for all
sufficiently large starting indices, uniformly in the generation. -/
theorem wait_small [Growth] (W : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ {w : ℕ → ℕ}, (∀ m, (w m : ℝ) ≤ H J (m / 4) + W) →
        ∀ m, (w m : ℝ) ≤ 2 * H J (m / 4) := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop W)] with J hJ hW w hw m
  have h1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h0 : W ≤ H J 0 := by
    refine le_trans ?_ (Gaussian.H_sq_le J 0)
    simp only [Nat.cast_zero, add_zero]
    exact hW.trans (by nlinarith)
  linarith only [hw m, h0, Gaussian.H_mono J (Nat.zero_le (m / 4))]

/-- The last edge of a generation includes half a stay in the next one.
The factor four from changing generations is included in this bound. -/
theorem length_bound [Growth] {w : ℕ → ℕ} (hJ : 1 ≤ J) (hC : 11 ≤ C)
    (hw : ∀ m : ℕ, (w m : ℝ) ≤ 2 * H J (m / 4)) (m : ℕ) :
    ((w m + 1 + w (m + 1) : ℕ) : ℝ) ≤ C * H J (m / 4) := by
  have hnext := Gaussian.H_mono J (show (m + 1) / 4 ≤ m / 4 + 1 by omega)
  have hquad := Gaussian.H_succ_le hJ (m / 4)
  push_cast
  linarith only [hw m, hw (m + 1), hnext, hquad, Gaussian.H_one_le hJ (m / 4),
    mul_le_mul_of_nonneg_right hC (Gaussian.H_nonneg J (m / 4))]

theorem TrialBounds.mono (hz : TrialBounds N n a C r z) (ha : 0 < a) (hCD : C ≤ D) :
    TrialBounds N n a D r z where
  bound := hz.bound
  join := hz.join
  slow m hm k hk i hi := by
    have hr : 0 ≤ r i.1 := (abs_nonneg _).trans (hz.at_terminal (slow_passive hi le_rfl hm).2)
    exact (hz.slow m hm k hk i hi).trans (by gcongr)

theorem Observation.mono {x : Label → ℝ} (hu : Observation N m a C r x u)
    (ha : 0 < a) (hr : ∀ l, 0 ≤ r l) (hCD : C ≤ D) : Observation N m a D r x u where
  bound i hi := (hu.bound i hi).trans (mul_le_mul_of_nonneg_right hCD (hr _))
  step i hi := (hu.step i hi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCD (by positivity)) (hr _))

/-! ## Coefficient jumps before matching -/

/-- A contiguous chain of short arcs, possibly beginning or ending inside an
edge. `L` is the last arc index. The edge and step lists refer to physical
time increasing, independently of the direction of the estimate. -/
structure Traversal (N L : ℕ) (n edge step : ℕ → ℕ) : Prop where
  edge_lt : ∀ i ≤ L, edge i < 4 * N
  step_lt : ∀ i ≤ L, step i < n (edge i)
  next : ∀ i < L,
    (edge (i + 1) = edge i ∧ step (i + 1) = step i + 1) ∨
    (edge (i + 1) = edge i + 1 ∧ step i + 1 = n (edge i) ∧ step (i + 1) = 0)

variable {L : ℕ} {edge step : ℕ → ℕ}

theorem Traversal.strict (ht : Traversal N L n edge step) {p q : ℕ}
    (hpq : p < q) (hq : q ≤ L) :
    edge p < edge q ∨ (edge p = edge q ∧ step p < step q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    have hnext := ht.next q hq
    by_cases hp : p = q
    · subst p; omega
    · have := ih (by omega) (by omega)
      omega

theorem Traversal.injective (ht : Traversal N L n edge step) {p q : ℕ}
    (hp : p ≤ L) (hq : q ≤ L) (he : edge p = edge q) (hs : step p = step q) :
    p = q := by
  rcases lt_trichotomy p q with h | h | h
  · have := ht.strict h hq; omega
  · exact h
  · have := ht.strict h hp; omega

/-- A partial chain cannot visit a step twice. There are four possible
edges in each generation and at most `C * H J j` steps on each. -/
theorem Traversal.count [Growth] (ht : Traversal N L n edge step) (hC : 0 ≤ C)
    (hn : ∀ p < 4 * N, (n p : ℝ) ≤ C * H J (p / 4)) (j : ℕ) :
    (#{i ∈ range (L + 1) | edge i / 4 = j} : ℝ) ≤ 4 * C * H J j := by
  let s := {i ∈ range (L + 1) | edge i / 4 = j}
  let t := Ico (4 * j) (4 * (j + 1)) ×ˢ range ⌊C * H J j⌋₊
  have hi {i} (h : i ∈ s) : i ≤ L :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  have hc : s.card ≤ t.card := by
    apply card_le_card_of_injOn (fun i => (edge i, step i))
    · intro i h
      have hg := (mem_filter.mp h).2
      have hb := hn _ (ht.edge_lt i (hi h))
      rw [hg] at hb
      exact mem_product.mpr ⟨mem_Ico.mpr (by dsimp; omega),
        mem_range.mpr ((ht.step_lt i (hi h)).trans_le (Nat.le_floor hb))⟩
    · intro p hp q hq he
      exact ht.injective (hi hp) (hi hq) (congrArg Prod.fst he) (congrArg Prod.snd he)
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  dsimp [t]
  rw [card_product, Nat.card_Ico, show 4 * (j + 1) - 4 * j = 4 by omega, card_range,
    Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hC (Gaussian.H_nonneg _ _)))
    (by norm_num)

/-- Charge a jump at a generation boundary to the earlier generation. -/
theorem Traversal.sum_cost [Growth] (ht : Traversal N L n edge step) (hC : 0 ≤ C)
    (hn : ∀ p < 4 * N, (n p : ℝ) ≤ C * H J (p / 4)) (hD : 0 ≤ D)
    {jump : ℕ → ℝ} (hjump : ∀ i < L, jump i ≤ D * δ κ J (edge i / 4)) (j : ℕ) :
    (∑ i ∈ range L with edge i / 4 = j, jump i) ≤ 4 * C * D * H J j * δ κ J j := by
  have hs : {i ∈ range L | edge i / 4 = j} ⊆
      {i ∈ range (L + 1) | edge i / 4 = j} :=
    filter_subset_filter _ (range_mono (Nat.le_succ _))
  calc
    _ ≤ ∑ _i ∈ range L with edge _i / 4 = j, D * δ κ J j := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl, hg⟩ := mem_filter.mp hi
      simpa only [hg] using hjump i (mem_range.mp hl)
    _ ≤ 4 * C * H J j * (D * δ κ J j) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card hs)).trans (ht.count hC hn j))
        (mul_nonneg hD (Gaussian.delta_pos _ _ _).le)
    _ = _ := by ring

variable {μ : ℝ} {w : ℕ → ℕ} {start finish mark : ℕ → ℝ} {ref : ℕ → ℕ → ℝ}

/-- A limiting coefficient on each marked orbit is shared by the references
to its left and right. Inside a single edge, the same reference node is used
for the end of one step and the beginning of the next. -/
structure ArcBounds (N L J : ℕ) (κ μ D : ℝ) (n edge step w : ℕ → ℕ)
    (start finish : ℕ → ℝ) (ref : ℕ → ℕ → ℝ) (mark : ℕ → ℝ) : Prop where
  at_start : ∀ i ≤ L,
    |start i - ref (edge i) (step i)| ≤ D * δ κ J (edge i / 4)
  at_finish : ∀ i ≤ L,
    |finish i - ref (edge i) (step i + 1)| ≤ D * δ κ J (edge i / 4)
  before_mark : ∀ p, p + 1 < 4 * N →
    |ref p (n p) - mark (p + 1)| ≤ D * Real.exp (-μ * w (p + 1))
  after_mark : ∀ p, p + 1 < 4 * N →
    |ref (p + 1) 0 - mark (p + 1)| ≤ D * Real.exp (-μ * w (p + 1))

theorem delta_antitone (hκ : 0 ≤ κ) {p q : ℕ} (hpq : p ≤ q) :
    δ κ J q ≤ δ κ J p := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (add_le_add_right (Nat.cast_le.mpr hpq) _) (neg_nonpos.mpr hκ))

/-- Sufficiently many returns absorb the discrepancy of two references at
a common mark. The threshold does not depend on that mark. -/
theorem mark_error [Growth] (hμ : 0 ≤ μ) (hJ : κ ≤ μ * J) {d : ℝ} (hd : H J j ≤ d) :
    Real.exp (-μ * d) ≤ δ κ J j := by
  have h : κ ≤ μ * ((J : ℝ) + j) :=
    hJ.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hμ)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left ((Gaussian.H_sq_le J j).trans hd) hμ,
    mul_le_mul_of_nonneg_right h (show 0 ≤ (J : ℝ) + j by positivity)]

theorem ArcBounds.reference [Growth] (hb : ArcBounds N L J κ μ D n edge step w start finish ref mark)
    (ht : Traversal N L n edge step) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (hD : 0 ≤ D)
    (hJ : κ ≤ μ * J) (hw : ∀ p : ℕ, H J (p / 4) ≤ w p) {s : ℕ} (hs : s < L) :
    |ref (edge s) (step s + 1) - ref (edge (s + 1)) (step (s + 1))| ≤
      2 * D * δ κ J (edge s / 4) := by
  rcases ht.next s hs with ⟨he, hk⟩ | ⟨he, hk, hz⟩
  · rw [he, hk, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Gaussian.delta_pos _ _ _).le
  · have he' : edge s + 1 < 4 * N := he ▸ ht.edge_lt (s + 1) hs
    have hd := (mark_error hμ hJ (hw (edge s + 1))).trans
      (delta_antitone hκ (show edge s / 4 ≤ (edge s + 1) / 4 by omega))
    rw [he, hk, hz]
    refine (abs_sub_le _ (mark (edge s + 1)) _).trans ?_
    rw [abs_sub_comm (mark _)]
    have hinc := mul_le_mul_of_nonneg_left hd hD
    linarith only [(hb.before_mark _ he').trans hinc, (hb.after_mark _ he').trans hinc]

/-- Coefficient jumps in a trial, including the jump from the last edge
of a generation to the first edge of the next one. -/
theorem ArcBounds.jump [Growth] (hb : ArcBounds N L J κ μ D n edge step w start finish ref mark)
    (ht : Traversal N L n edge step) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (hD : 0 ≤ D)
    (hJ : κ ≤ μ * J) (hw : ∀ p : ℕ, H J (p / 4) ≤ w p) {s : ℕ} (hs : s < L) :
    |finish s - start (s + 1)| ≤ 4 * D * δ κ J (edge s / 4) := by
  have he : edge s / 4 ≤ edge (s + 1) / 4 := by have := ht.next s hs; omega
  have hs' := (hb.at_start _ hs).trans (mul_le_mul_of_nonneg_left
    (delta_antitone hκ he) hD)
  refine (abs_sub_le _ (ref (edge s) (step s + 1)) _).trans ?_
  refine (add_le_add (hb.at_finish _ hs.le)
    (abs_sub_le _ (ref (edge (s + 1)) (step (s + 1))) _)).trans ?_
  rw [abs_sub_comm _ (start _)]
  linarith only [hs', hb.reference ht hκ hμ hD hJ hw hs]

/-- The total variation from all joins in any given generation. This estimate
uses no identification of the outgoing trial value with the next input. -/
theorem ArcBounds.jump_sum [Growth] (hb : ArcBounds N L J κ μ D n edge step w start finish ref mark)
    (ht : Traversal N L n edge step) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (hD : 0 ≤ D)
    (hJ : κ ≤ μ * J) (hw : ∀ p : ℕ, H J (p / 4) ≤ w p) (hC : 0 ≤ C)
    (hn : ∀ p < 4 * N, (n p : ℝ) ≤ C * H J (p / 4)) (j : ℕ) :
    (∑ i ∈ range L with edge i / 4 = j, |finish i - start (i + 1)|) ≤
      16 * C * D * H J j * δ κ J j := by
  refine (ht.sum_cost hC hn (show 0 ≤ 4 * D by positivity)
    (jump := fun i => |finish i - start (i + 1)|)
    (fun _ hi => hb.jump ht hκ hμ hD hJ hw hi) j).trans_eq ?_
  ring

/-- The chronological numbering alone forces the required adjacency.
This applies to every contiguous subchain of the finite schedule. -/
theorem Traversal.from_stamp {offset : ℕ → ℕ} {first : ℕ}
    (ho : StrictMono offset) (hs : ∀ m, offset (m + 1) = offset m + n m)
    (he : ∀ i ≤ L, edge i < 4 * N) (hk : ∀ i ≤ L, step i < n (edge i))
    (ht : ∀ i ≤ L, offset (edge i) + step i = first + i) :
    Traversal N L n edge step where
  edge_lt := he
  step_lt := hk
  next i hi := by
    have hk₀ := hk i hi.le
    have hk₁ := hk (i + 1) hi
    have ht₀ := ht i hi.le
    have ht₁ := ht (i + 1) hi
    have hlo : edge i ≤ edge (i + 1) := by
      by_contra! h
      have := ho.monotone (show edge (i + 1) + 1 ≤ edge i from h)
      rw [hs] at this
      omega
    have hhi : edge (i + 1) ≤ edge i + 1 := by
      apply ho.le_iff_le.mp
      rw [hs]
      omega
    by_cases heq : edge (i + 1) = edge i
    · rw [heq] at ht₁
      exact Or.inl ⟨heq, by omega⟩
    · have hne : edge (i + 1) = edge i + 1 := by omega
      rw [hne, hs] at ht₁
      exact Or.inr ⟨hne, by omega, by omega⟩


end Kirchhoff.Cascade.Freeze
