module

public import Weights.OldBlock
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# One generation of the old passive path

A path can start or end anywhere in a stay. The left part uses the
outgoing half at mark 4j, the right part the incoming half at 4j+4.
Between them we charge all four flights and all the six short halves.
Empty pieces are allowed. All hypotheses on the coefficients are local.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.PassiveTransfer Cascade.Products Gevrey.Averaging
open Finset Real Period

variable {M ρ r S : ℝ} {n : ℕ}

/-- At most six short halves and four flights. The two longer halves
can have unrelated lengths. -/
theorem number_short {W : ℕ} (hW : (W:ℝ) + 1 ≤ S)
    (hn : n ≤ 6 * ⌈S⌉₊ + 3*W + 4) : (n:ℝ) ≤ 16*S := by
  have hw : 0 ≤ (W:ℝ) := by positivity
  have hS : 0 ≤ S := by linarith
  have he := Nat.ceil_lt_add_one hS
  have h : (n:ℝ) ≤ 6 * (⌈S⌉₊ : ℝ) + 3 * W + 4 := by exact_mod_cast hn
  linarith

/-- Local data for an arbitrary interval contained in one generation.
The time unit is that of the generation, including the final half stay. -/
structure Generation where
  left : ℕ
  middle : ℕ
  right : ℕ
  arc : ℕ → Period
  firstOrbit : ℕ → Period
  lastOrbit : ℕ → Period
  b : ℕ → ℝ
  e : ℕ → ℝ

namespace Generation

def cut (g : Generation) := g.left + g.middle

def length (g : Generation) := g.cut + g.right

def action (g : Generation) (ρ : ℝ) := product g.arc ρ g.length

def drift (g : Generation) := ∑ k ∈ range g.length, g.e k

/-- Coefficient and duration estimates for the part of a long stay
which lies in the interval. The ideal changes are measured on this
same part, with a value at its terminal node. -/
structure Follows (g : Generation) (M r : ℝ) (s n : ℕ) (p : ℕ → Period) : Prop where
  regular : ∀ k ≤ n, Period.Valid M (p k)
  mean : ∀ k ≤ n, (p k).meanValue = g.b (s+k)
  close : ∀ k < n, Close (g.arc (s+k)) (p k) (M * fade r n k + g.e (s+k))
  move : ∀ k < n, Close (p (k+1)) (p k) (g.e (s+k))

/-- The same sequence b is used at all interfaces. Its values on short
steps are the continued long-orbit means at the current parameters.
There is no constraint on either long length. -/
structure Valid (g : Generation) (M r S : ℝ) : Prop where
  actual : ∀ k < g.length, Period.Valid M (g.arc k)
  mean : ∀ k ≤ g.length, Admissible M (g.b k)
  nonneg : ∀ k < g.length, 0 ≤ g.e k
  longStart : g.Follows M r 0 g.left g.firstOrbit
  longEnd : g.Follows M r g.cut g.right g.lastOrbit
  short : ∀ k < g.middle, |g.b (g.left+k+1) - g.b (g.left+k)| ≤ g.e (g.left+k)
  count : (g.middle:ℝ) ≤ 16*S

variable {g : Generation}

theorem Valid.drift_nonneg (h : g.Valid M r S) : 0 ≤ g.drift :=
  sum_nonneg fun k hk => h.nonneg k (mem_range.mp hk)

theorem Valid.long_part (h : g.Valid M r S) (hM : Real.exp 1 ≤ M) (hs : Period.Slow M ρ)
    (hr : 0 ≤ r) (hr' : r < 1) {s n : ℕ} {p : ℕ → Period}
    (hp : g.Follows M r s n p) (hend : s+n ≤ g.length) (z : Pair) :
    Distortion
      (longRate M r * ρ + driftRate M * (∑ k ∈ range n, g.e (s+k)))
      (E (g.b s) z)
      (E (g.b (s+n)) (product (fun k => g.arc (s+k)) ρ n z)) := by
  have ht := long_block (a := fun k => g.arc (s+k)) (e := fun k => g.e (s+k))
    hM hs hr hr' (fun k hk => h.actual _ (by omega)) hp.regular
    (fun k hk => h.nonneg _ (by omega)) hp.close hp.move z
  rw [hp.mean 0 (Nat.zero_le n), hp.mean n le_rfl, Nat.add_zero] at ht
  exact ht

theorem Valid.short_part (h : g.Valid M r S) (hM : Real.exp 1 ≤ M)
    (hs : Period.Slow M ρ) (z : Pair) :
    Distortion (shortRate M * ρ * g.middle +
      driftRate M * (∑ k ∈ range g.middle, g.e (g.left+k)))
      (E (g.b g.left) z)
      (E (g.b g.cut) (product (fun k => g.arc (g.left+k)) ρ g.middle z)) := by
  have ht := short_block (a := fun k => g.arc (g.left+k))
    (b := fun k => g.b (g.left+k)) (e := fun k => g.e (g.left+k)) (n := g.middle)
    hM hs (fun k hk => h.actual _ (by unfold length cut; omega))
    (fun k hk => h.mean _ (by unfold length cut; omega))
    (fun k hk => by rw [← Nat.add_assoc]; exact h.short k hk) z
  rw [Nat.add_zero] at ht
  exact ht

/-- Uniform coefficient of ρ S in the exponent for squared energy. -/
def rate (M r : ℝ) := 2 * longRate M r + 16 * shortRate M

theorem rate_nonneg (hM : 0 ≤ M) (hr : r < 1) : 0 ≤ rate M r := by
  have hl := longRate_nonneg hM hr
  have hs := shortRate_nonneg hM
  unfold rate
  positivity

theorem Valid.distortion (h : g.Valid M r S) (hM : Real.exp 1 ≤ M)
    (hs : Period.Slow M ρ) (hS : 1 ≤ S) (hr : 0 ≤ r) (hr' : r < 1) (z : Pair) :
    Distortion (rate M r * ρ * S + driftRate M * g.drift)
      (E (g.b 0) z) (E (g.b g.length) (g.action ρ z)) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  have hρ := hs.1
  let y := product g.arc ρ g.left z
  let x := product (fun k => g.arc (g.left+k)) ρ g.middle y
  have hL := h.long_part hM hs hr hr' h.longStart (by unfold length cut; omega) z
  simp only [Nat.zero_add] at hL
  have hS' := h.short_part hM hs y
  have hR := h.long_part hM hs hr hr' h.longEnd (le_refl _) x
  have hcat := (hL.trans hS').trans hR
  have heq : g.action ρ z = product (fun k => g.arc (g.cut+k)) ρ g.right x := by
    rw [action, length, product_append]
    have he : product g.arc ρ g.cut = product (fun k => g.arc (g.left+k)) ρ g.middle *
        product g.arc ρ g.left := product_append .. 
    rw [he]
    rfl
  rw [heq]
  refine hcat.mono (E_nonneg hm (h.mean _ (Nat.zero_le _)) _)
    (E_nonneg hm (h.mean _ le_rfl) _) ?_
  have hcount := mul_le_mul_of_nonneg_left h.count
    (mul_nonneg (shortRate_nonneg hm0) hρ.le)
  have hlong := le_mul_of_one_le_right (mul_nonneg (longRate_nonneg hm0 hr') hρ.le) hS
  have hd : g.drift = (∑ k ∈ range g.left, g.e k) +
      (∑ k ∈ range g.middle, g.e (g.left+k)) + ∑ k ∈ range g.right, g.e (g.cut+k) := by
    unfold drift length
    rw [sum_range_add, show (∑ k ∈ range g.cut, g.e k) =
      (∑ k ∈ range g.left, g.e k) + (∑ k ∈ range g.middle, g.e (g.left+k)) from
        sum_range_add g.e g.left g.middle]
  rw [hd, rate]
  linarith only [hcount,hlong]

end Generation
end Kirchhoff.Weights.Old
