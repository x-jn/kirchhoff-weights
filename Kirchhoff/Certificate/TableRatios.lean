module

public import Kirchhoff.Certificate.TableChecks
public import Kirchhoff.Certificate.TableWindow
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# From enclosed arc integrals to strict word windows

The functions supplied to the four final theorems are the actual arc integrals.
Each hypothesis asks for its containment in a specified, checked row.
Summation preserves the denominator, including on the ninety-hit word.
-/

namespace Kirchhoff.Certificate.Table

open Itinerary

theorem total_mem {p : Output → I} {w : List Node} {a : Node → ℝ}
    (h : ∀ i ∈ w, (p (output i)).Mem (a i)) :
    (total p w).Mem (w.map a).sum := by
  induction w with
  | nil => simp [total, I.point, I.Mem, I.Holds]
  | cons i w ih =>
    have h₁ := h i (List.mem_cons_self ..)
    have h₂ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, total, I.Mem, add_mul]
    exact I.Holds.add h₁ h₂

theorem RatioTest.sound {k : ℕ} {ci di : I} {C D : ℝ} (h : RatioTest k ci di)
    (hc : ci.Mem C) (hd : di.Mem D) : Window k C D := by
  obtain ⟨hn, hp, hl, hu⟩ := h
  have hC : C < 0 := by
    apply (mul_lt_mul_iff_left₀ unit_pos_real).mp
    rw [zero_mul]
    exact hc.2.trans_lt (by exact_mod_cast hn)
  have hD : 0 < D := by
    apply (mul_lt_mul_iff_left₀ unit_pos_real).mp
    rw [zero_mul]
    exact lt_of_lt_of_le (by exact_mod_cast hp) hd.1
  have hdC : 0 < -C := neg_pos.mpr hC
  have hten : (0 : ℝ) < 10000 ^ 2 := by norm_num
  refine ⟨hC, hD, Real.sq_sqrt (div_pos hD hdC).le, ?_, ?_⟩
  · apply Real.lt_sqrt_of_sq_lt
    rw [div_pow, div_lt_div_iff₀ hten hdC]
    apply (mul_lt_mul_iff_left₀ unit_pos_real).mp
    calc
      _ = (k : ℝ) ^ 2 * (-(C * unit)) := by ring
      _ ≤ (k : ℝ) ^ 2 * (-(ci.lo : ℝ)) :=
        mul_le_mul_of_nonneg_left (neg_le_neg hc.1) (sq_nonneg _)
      _ < 10000 ^ 2 * (di.lo : ℝ) := by exact_mod_cast hl
      _ ≤ 10000 ^ 2 * (D * unit) := mul_le_mul_of_nonneg_left hd.1 hten.le
      _ = _ := by ring
  · apply (Real.sqrt_lt' (by positivity)).mpr
    rw [div_pow, div_lt_div_iff₀ hdC hten]
    apply (mul_lt_mul_iff_left₀ unit_pos_real).mp
    calc
      _ = (10000 : ℝ) ^ 2 * (D * unit) := by ring
      _ ≤ 10000 ^ 2 * (di.hi : ℝ) := mul_le_mul_of_nonneg_left hd.2 hten.le
      _ < ((k : ℝ) + 1) ^ 2 * (-(ci.hi : ℝ)) := by exact_mod_cast hu
      _ ≤ ((k : ℝ) + 1) ^ 2 * (-(C * unit)) :=
        mul_le_mul_of_nonneg_left (neg_le_neg hc.2) (sq_nonneg _)
      _ = _ := by ring

theorem word_A_f {c d : Node → ℝ}
    (hc : ∀ i ∈ Itinerary.A, (output i).Cf.Mem (c i))
    (hd : ∀ i ∈ Itinerary.A, (output i).Df.Mem (d i)) :
    Window 11711 (Itinerary.A.map c).sum (Itinerary.A.map d).sum :=
  check_A_f.sound (total_mem hc) (total_mem hd)

theorem word_A_g {c d : Node → ℝ}
    (hc : ∀ i ∈ Itinerary.A, (output i).Cg.Mem (c i))
    (hd : ∀ i ∈ Itinerary.A, (output i).Dg.Mem (d i)) :
    Window 2115 (Itinerary.A.map c).sum (Itinerary.A.map d).sum :=
  check_A_g.sound (total_mem hc) (total_mem hd)

theorem word_B_f {c d : Node → ℝ}
    (hc : ∀ i ∈ Itinerary.B, (output i).Cf.Mem (c i))
    (hd : ∀ i ∈ Itinerary.B, (output i).Df.Mem (d i)) :
    Window 11733 (Itinerary.B.map c).sum (Itinerary.B.map d).sum :=
  check_B_f.sound (total_mem hc) (total_mem hd)

theorem word_B_g {c d : Node → ℝ}
    (hc : ∀ i ∈ Itinerary.B, (output i).Cg.Mem (c i))
    (hd : ∀ i ∈ Itinerary.B, (output i).Dg.Mem (d i)) :
    Window 2090 (Itinerary.B.map c).sum (Itinerary.B.map d).sum :=
  check_B_g.sound (total_mem hc) (total_mem hd)

end Kirchhoff.Certificate.Table
