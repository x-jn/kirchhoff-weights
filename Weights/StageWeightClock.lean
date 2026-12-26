module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Chronological nodes for a general waiting schedule

The edge length counts an outgoing half-stay, one flight and the incoming
half-stay at the next mark.  Only marks divisible by four have a long
wait.  The two ends may belong to different generations, so the cost of
one edge is estimated with `H (j + 1)`, never by comparing successive
long waits.  This file handles (W1), the summability part of (W2),
and the node counts used in Lemma 7.4.
-/

noncomputable section
namespace Kirchhoff.Weights.StageWeight

open Real Finset Filter
open scoped Topology

/-- The nominal frequency scale λⱼ. -/
def frequency (a R : ℝ) (j : ℕ) : ℝ := R * a ^ j

/-- The physical time per return, up to bounded factors. -/
def varrho (a R : ℝ) (j : ℕ) : ℝ := (frequency a R j)⁻¹

/-- The short count Sⱼ before rounding. -/
def short (a R : ℝ) (j : ℕ) : ℝ := √(frequency a R j)

/-- The series in (W2). Its summability is part of `Waits`. -/
def budget (a R : ℝ) (H : ℕ → ℝ) : ℝ := ∑' j, H j / frequency a R j

/-- A generation cost which includes the long arrival at the next generation. -/
def cost (a R : ℝ) (H : ℕ → ℝ) (j : ℕ) : ℝ := H (j+1) * varrho a R j

/-- The shifted time budget D_R. Its summability follows in `Waits.cost_summable`. -/
def total (a R : ℝ) (H : ℕ → ℝ) : ℝ := ∑' j, cost a R H j

/-- The numerical hypotheses on a single schedule at a fixed scale R. -/
structure Waits (a R : ℝ) (H : ℕ → ℝ) : Prop where
  growth : 1 < a
  scale : 1 ≤ R
  lower : ∀ j, short a R j ≤ H j
  mono : Monotone H
  finite : Summable (fun j => H j / frequency a R j)

/-- Each outgoing count is the rounded minimum plus an integer in [0,W]. -/
def wait (a R : ℝ) (H : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m % 4 = 0 then H (m/4) else short a R (m/4)

def steps (a R : ℝ) (H : ℕ → ℝ) (extra : ℕ → ℕ) (m : ℕ) : ℕ :=
  ⌈wait a R H m⌉₊ + extra m + 1 + ⌈wait a R H (m+1)⌉₊

/-- The only two edge-length inequalities used below.  Both are proved for
the actual integer counts in `Waits.clock`. -/
structure Clock (a R : ℝ) (H : ℕ → ℝ) (L : ℕ → ℕ) : Prop where
  waits : Waits a R H
  lower : ∀ m, short a R (m/4) ≤ (L m : ℝ)
  upper : ∀ m, (L m : ℝ) ≤ 6 * H (m/4+1)

/-- The chronological index sₘ of the middle Cₘ. -/
def mark (L : ℕ → ℕ) (m : ℕ) : ℕ := ∑ e ∈ range m, L e

/-- Assignment of a middle to its outgoing edge, including at a truncation. -/
def edge (L : ℕ → ℕ) (s : ℕ) : ℕ := Nat.findGreatest (fun m => mark L m ≤ s) s

def gen (L : ℕ → ℕ) (s : ℕ) : ℕ := edge L s / 4

variable {a R α : ℝ} {H : ℕ → ℝ} {L : ℕ → ℕ} {s t m n : ℕ}

namespace Waits

theorem a_pos (h : Waits a R H) : 0 < a := zero_lt_one.trans h.growth

theorem R_pos (h : Waits a R H) : 0 < R := zero_lt_one.trans_le h.scale

theorem frequency_ge (h : Waits a R H) (j : ℕ) : R ≤ frequency a R j :=
  le_mul_of_one_le_right h.R_pos.le (one_le_pow₀ h.growth.le)

theorem frequency_pos (h : Waits a R H) (j : ℕ) : 0 < frequency a R j :=
  h.R_pos.trans_le (h.frequency_ge j)

theorem frequency_mono (h : Waits a R H) : Monotone (frequency a R) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.growth.le hij) h.R_pos.le

theorem varrho_pos (h : Waits a R H) (j : ℕ) : 0 < varrho a R j :=
  inv_pos.mpr (h.frequency_pos j)

theorem varrho_anti (h : Waits a R H) : Antitone (varrho a R) :=
  fun _ _ hij => inv_anti₀ (h.frequency_pos _) (h.frequency_mono hij)

theorem varrho_le_one (h : Waits a R H) (j : ℕ) : varrho a R j ≤ 1 :=
  inv_le_one_of_one_le₀ (h.scale.trans (h.frequency_ge _))

theorem varrho_shift (h : Waits a R H) (j k : ℕ) :
    varrho a R j = a ^ k * varrho a R (j+k) := by
  have ha := h.a_pos
  have hR := h.R_pos
  rw [varrho, varrho, frequency, frequency, pow_add]
  field_simp

theorem short_mono (h : Waits a R H) : Monotone (short a R) :=
  fun _ _ hij => Real.sqrt_le_sqrt (h.frequency_mono hij)

theorem short_ge (h : Waits a R H) (j : ℕ) : √R ≤ short a R j :=
  Real.sqrt_le_sqrt (h.frequency_ge _)

theorem one_le_short (h : Waits a R H) (j : ℕ) : 1 ≤ short a R j :=
  (by simpa using Real.sqrt_le_sqrt h.scale : (1:ℝ) ≤ √R).trans (h.short_ge j)

theorem one_le_H (h : Waits a R H) (j : ℕ) : 1 ≤ H j :=
  (h.one_le_short j).trans (h.lower j)

theorem H_pos (h : Waits a R H) (j : ℕ) : 0 < H j := zero_lt_one.trans_le (h.one_le_H j)

theorem cost_nonneg (h : Waits a R H) (j : ℕ) : 0 ≤ cost a R H j :=
  mul_nonneg (h.H_pos _).le (h.varrho_pos _).le

theorem varrho_le_cost (h : Waits a R H) (j : ℕ) : varrho a R j ≤ cost a R H j :=
  le_mul_of_one_le_left (h.varrho_pos _).le (h.one_le_H _)

theorem cost_eq (h : Waits a R H) (j : ℕ) :
    cost a R H j = a * (H (j+1) / frequency a R (j+1)) := by
  rw [cost, h.varrho_shift j 1, pow_one, div_eq_mul_inv, varrho]
  ring

theorem cost_summable (h : Waits a R H) : Summable (cost a R H) := by
  have hf := ((summable_nat_add_iff 1).mpr h.finite).mul_left a
  exact hf.congr fun j => (h.cost_eq j).symm

theorem total_nonneg (h : Waits a R H) : 0 ≤ total a R H :=
  tsum_nonneg h.cost_nonneg

theorem total_le (h : Waits a R H) : total a R H ≤ a * budget a R H := by
  have he : cost a R H = fun j => a * (H (j+1) / frequency a R (j+1)) :=
    funext h.cost_eq
  rw [total, he, tsum_mul_left, budget]
  apply mul_le_mul_of_nonneg_left _ h.a_pos.le
  have ht := h.finite.sum_add_tsum_nat_add 1
  exact (le_add_of_nonneg_left (sum_nonneg (fun j _ =>
    div_nonneg (h.H_pos j).le (h.frequency_pos j).le))).trans_eq ht

theorem cost_le_total (h : Waits a R H) (j : ℕ) : cost a R H j ≤ total a R H :=
  h.cost_summable.le_tsum j (fun i _ => h.cost_nonneg i)

theorem band_cost (h : Waits a R H) (l K : ℕ) :
    H (l+K+1) * varrho a R l ≤ a ^ K * total a R H := by
  rw [h.varrho_shift l K, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.cost_le_total (l+K)) (pow_nonneg h.a_pos.le _)

theorem wait_bounds (h : Waits a R H) (m : ℕ) :
    short a R (m/4) ≤ wait a R H m ∧ wait a R H m ≤ H (m/4) := by
  unfold wait
  split
  · exact ⟨h.lower _, le_rfl⟩
  · exact ⟨le_rfl, h.lower _⟩

/-- The ceiling errors and the bounded choice window cost a fixed factor.
No comparison of H (j+1) to H j from above is needed. -/
theorem clock (h : Waits a R H) {W : ℕ} (hW : (W : ℝ) ≤ √R)
    {extra : ℕ → ℕ} (hw : ∀ m, extra m ≤ W) : Clock a R H (steps a R H extra) := by
  refine ⟨h, ?_, ?_⟩
  · intro m
    refine (h.wait_bounds m).1.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr ?_))
    unfold steps
    omega
  · intro m
    have hu (n : ℕ) (hn : n/4 ≤ m/4+1) :
        (⌈wait a R H n⌉₊ : ℝ) ≤ H (m/4+1) + 1 :=
      (Nat.ceil_lt_add_one ((sqrt_nonneg _).trans (h.wait_bounds n).1)).le.trans
        (add_le_add_left ((h.wait_bounds n).2.trans (h.mono hn)) 1)
    have hw' : (extra m : ℝ) ≤ H (m/4+1) :=
      (Nat.cast_le.mpr (hw m)).trans (hW.trans ((h.short_ge _).trans (h.lower _)))
    rw [steps, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith only [hu m (by omega), hu (m+1) (by omega), hw', h.one_le_H (m/4+1)]

end Waits

@[simp] theorem mark_zero (L : ℕ → ℕ) : mark L 0 = 0 := by simp [mark]

theorem mark_succ (L : ℕ → ℕ) (m : ℕ) : mark L (m+1) = mark L m + L m :=
  Finset.sum_range_succ ..

/-- Repeating every term four times, with no loss at generation boundaries. -/
theorem sum_blocks (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range (4*n), f (m/4) = 4 * ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ f]
    have he : ∑ k ∈ range 4, f ((4*n+k)/4) = ∑ _k ∈ range 4, f n := by
      refine sum_congr rfl fun k hk => ?_
      rw [show (4*n+k)/4 = n by have := mem_range.mp hk; omega]
    rw [he, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, mul_add]

theorem sum_blocks_le {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ j, 0 ≤ f j) (n : ℕ) :
    ∑ m ∈ range n, f (m/4) ≤ 4 * ∑' j, f j := by
  calc
    _ ≤ ∑ m ∈ range (4*n), f (m/4) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => hn _)
    _ = _ := sum_blocks f n
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hf.sum_le_tsum _ (fun j _ => hn j)) (by norm_num)

namespace Clock

theorem pos (h : Clock a R H L) (m : ℕ) : 0 < L m :=
  Nat.cast_pos.mp (zero_lt_one.trans_le ((h.waits.one_le_short _).trans (h.lower m)))

theorem strictMono (h : Clock a R H L) : StrictMono (mark L) :=
  strictMono_nat_of_lt_succ fun m => by
    rw [mark_succ]
    exact Nat.lt_add_of_pos_right (h.pos _)

theorem mark_le (L : ℕ → ℕ) (s : ℕ) : mark L (edge L s) ≤ s :=
  Nat.findGreatest_spec (P := fun m => mark L m ≤ s) (Nat.zero_le s) (by simp)

theorem le_edge (h : Clock a R H L) (hm : mark L m ≤ s) : m ≤ edge L s :=
  Nat.le_findGreatest (P := fun k => mark L k ≤ s) ((h.strictMono.id_le _).trans hm) hm

theorem before_next (h : Clock a R H L) (s : ℕ) : s < mark L (edge L s + 1) :=
  lt_of_not_ge (fun hs => Nat.not_succ_le_self _ (h.le_edge hs))

theorem edge_mono (h : Clock a R H L) : Monotone (edge L) :=
  fun s _ hst => h.le_edge ((mark_le L s).trans hst)

theorem edge_of_bounds (h : Clock a R H L) (hl : mark L m ≤ s)
    (hu : s < mark L (m+1)) : edge L s = m := by
  apply le_antisymm _ (h.le_edge hl)
  exact Nat.le_of_lt_succ (h.strictMono.lt_iff_lt.mp ((mark_le L s).trans_lt hu))

theorem edge_mark (h : Clock a R H L) (m : ℕ) : edge L (mark L m) = m :=
  h.edge_of_bounds le_rfl (h.strictMono (Nat.lt_succ_self m))

theorem gen_mark (h : Clock a R H L) (m : ℕ) : gen L (mark L m) = m/4 := by
  rw [gen, h.edge_mark]

theorem gen_mono (h : Clock a R H L) : Monotone (gen L) :=
  fun _ _ hst => Nat.div_le_div_right (h.edge_mono hst)

theorem gen_step (h : Clock a R H L) (s : ℕ) :
    gen L s ≤ gen L (s+1) ∧ gen L (s+1) ≤ gen L s + 1 := by
  refine ⟨h.gen_mono (Nat.le_succ s), ?_⟩
  have hmk := (mark_le L (s+1)).trans (h.before_next s)
  have he := h.strictMono.le_iff_le.mp hmk
  unfold gen
  omega

theorem gen_until (h : Clock a R H L) (hs : s ≤ mark L (m+1)) :
    gen L s ≤ m / 4 + 1 := by
  have hg := h.gen_mono hs
  rw [h.gen_mark] at hg
  omega

theorem gap_mark (h : Clock a R H L) (hmn : m ≤ n) :
    ((n : ℝ) - m) * √R ≤ (mark L n : ℝ) - mark L m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have hl := (h.waits.short_ge _).trans (h.lower n)
    rw [Nat.cast_succ, mark_succ, Nat.cast_add]
    linarith only [ih, hl]

/-- A complete intervening edge costs at least √R steps. -/
theorem gap (h : Clock a R H L) (hst : s ≤ t) :
    (((gen L t : ℝ) - gen L s) - 1) * √R ≤ (t : ℝ) - s := by
  by_cases he : edge L s + 1 ≤ edge L t
  · have hn : gen L t + (edge L s + 1) ≤ edge L t + gen L s + 1 := by
      unfold gen
      omega
    have hr : (gen L t : ℝ) + ((edge L s : ℝ) + 1) ≤ (edge L t : ℝ) + gen L s + 1 := by
      exact_mod_cast hn
    have h₁ : (s : ℝ) ≤ mark L (edge L s + 1) := Nat.cast_le.mpr (h.before_next s).le
    have h₂ : (mark L (edge L t) : ℝ) ≤ t := Nat.cast_le.mpr (mark_le L t)
    apply le_trans (b := ((edge L t : ℝ) - (↑(edge L s + 1) : ℝ)) * √R)
    · apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hr]
    · linarith only [h.gap_mark he, h₁, h₂]
  · have hg : gen L t ≤ gen L s := Nat.div_le_div_right (by omega : edge L t ≤ edge L s)
    exact (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [show (gen L t : ℝ) ≤ gen L s from Nat.cast_le.mpr hg])
      (sqrt_nonneg _)).trans (sub_nonneg.mpr (Nat.cast_le.mpr hst))

/-- Distance to the newly extended edge before an old band's outer endpoint.
Here `l+K+3 ≤ M/4` means the label is among the old labels of Step 1. -/
theorem old_distance (h : Clock a R H L) {l K M : ℕ} (hl : l+K+3 ≤ M/4)
    (hs : s ≤ mark L (4 * (l+K+1))) :
    short a R (M/4 - (K+2)) ≤ ((mark L M - s : ℕ) : ℝ) := by
  let q := M/4 - 2
  have h₁ : s ≤ mark L (4*q) := hs.trans (h.strictMono.monotone (by unfold q; omega))
  have h₂ := h.strictMono.monotone (show 4*q+1 ≤ M by unfold q; omega)
  rw [mark_succ] at h₂
  have hlo := h.lower (4*q)
  rw [show 4*q/4 = q by omega] at hlo
  exact (h.waits.short_mono (show M/4 - (K+2) ≤ q by unfold q; omega)).trans
    (hlo.trans (Nat.cast_le.mpr (by omega)))

theorem sum_varrho_mark (h : Clock a R H L) (n : ℕ) :
    ∑ s ∈ range (mark L n), varrho a R (gen L s) =
      ∑ m ∈ range n, (L m : ℝ) * varrho a R (m/4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mark_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    calc
      _ = ∑ _ ∈ range (L n), varrho a R (n/4) := by
        refine sum_congr rfl fun i hi => ?_
        have he : edge L (mark L n + i) = n :=
          h.edge_of_bounds (Nat.le_add_right _ _)
            (by rw [mark_succ]; exact Nat.add_lt_add_left (mem_range.mp hi) _)
        rw [gen, he]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Uniform time bound for a prefix of an arbitrary number of nodes. -/
theorem sum_varrho (h : Clock a R H L) (n : ℕ) :
    ∑ s ∈ range n, varrho a R (gen L s) ≤ 24 * total a R H := by
  calc
    _ ≤ ∑ s ∈ range (mark L n), varrho a R (gen L s) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (h.strictMono.id_le n))
        (fun _ _ _ => (h.waits.varrho_pos _).le)
    _ = _ := h.sum_varrho_mark n
    _ ≤ 6 * ∑ m ∈ range n, cost a R H (m/4) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun m _ => ?_
      rw [cost, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.upper m) (h.waits.varrho_pos _).le
    _ ≤ 6 * (4 * total a R H) :=
      mul_le_mul_of_nonneg_left
        (sum_blocks_le h.waits.cost_summable h.waits.cost_nonneg n) (by norm_num)
    _ = _ := by ring

theorem varrho_summable (h : Clock a R H L) : Summable (fun s => varrho a R (gen L s)) :=
  summable_of_sum_range_le (fun _ => (h.waits.varrho_pos _).le) h.sum_varrho

end Clock
end Kirchhoff.Weights.StageWeight

