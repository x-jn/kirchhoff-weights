module

public import Kirchhoff.Gevrey.ComparePassiveInterval

@[expose] public section

/-!
# Relative-frequency sum and band length on the actual common clock
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Aligned Finset
open Cascade.Directions (Plane Pair)

variable {m W L N N' K J : ℕ} {w v v' : ℕ → ℕ} {B : Box} {b C D : ℝ}
  {s u t : Node L w} {i : Mode L}

def relativeFactor (B : Box) := (3 + 4 * B.a) * 4 * 2 * (FarSum.total B.shift)
def spanFactor (B : Box) (K : ℕ) := 4 * (2 * (K:ℝ) + 1) * ((3 + 4 * B.a) * (2 * B.a ^ K))

theorem relativeFactor_pos (B : Box) : 0 < relativeFactor B := by
  have := B.ha₀
  have := FarSum.total_pos B.shift
  unfold relativeFactor
  positivity

theorem spanFactor_pos (B : Box) (K : ℕ) : 0 < spanFactor B K := by
  have := B.ha₀
  unfold spanFactor
  positivity

theorem length_le (P : Plan m W L N w v) (hv : Scale.Waits B.a B.shift K J v) (e : ℕ) :
    (length w e : ℝ) ≤ (3 + 4 * B.a) * B.H J (e/4) := by
  have := P.lo e
  have := P.lo (e+1)
  exact (Nat.cast_le.mpr (show length w e ≤ length v e by unfold length; omega)).trans (hv.steps e)

theorem sum_four (f : ℕ → ℝ) (n : ℕ) :
    (∑ e ∈ range (4*n), f (e/4)) = 4 * ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ f n]
    have he (i : ℕ) (hi : i ∈ range 4) : f ((4*n+i)/4) = f n :=
      congrArg f (by have := mem_range.mp hi; omega)
    rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

theorem sum_clock (P : Plan m W L N w v) (hv : Scale.Waits B.a B.shift K J v)
    (hJ : 1 ≤ J) (l : ℕ) :
    (∑ k ∈ range (offset w (4*L)), B.a^l / B.a^chronologicalGen w k) ≤
      relativeFactor B * (J:ℝ)^2 * B.a^l := by
  have ha := B.ha₀
  rw [sum_generations (g := fun j => B.a^l / B.a^j)]
  apply (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (length_le P hv j)
    (by positivity : 0 ≤ B.a^l / B.a^(j/4)))).trans
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_four (f := fun j => B.H J j * (B.a^l / B.a^j))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Scale.sum_relative B.ha B.hshift B.hratio hJ (range L) l)
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity : (0:ℝ) ≤ 3 + 4 * B.a)).trans_eq
    (by unfold relativeFactor; ring)

theorem sum_matched (P : Plan m W L N w v) (hv : Scale.Waits B.a B.shift K J v)
    (hJ : 1 ≤ J) (hC : 0 ≤ C) (hD : 0 ≤ D) (l : ℕ) {a t : ℕ}
    (ht : t ≤ offset w (4*L)) :
    (∑ k ∈ Ico a t, C * (B.a^l / B.a^chronologicalGen w k) * D) ≤
      C * (relativeFactor B * (J:ℝ)^2 * B.a^l) * D := by
  have ha := B.ha₀
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right _ hD
  apply mul_le_mul_of_nonneg_left _ hC
  exact (sum_le_sum_of_subset_of_nonneg
    (show Ico a t ⊆ range (offset w (4*L)) from fun _ h =>
      mem_range.mpr ((mem_Ico.mp h).2.trans_le ht)) (fun _ _ _ => by positivity)).trans
      (sum_clock P hv hJ l)

theorem span_le (P : Plan m W L N w v) (hv : Scale.Waits B.a B.shift K J v)
    (hJ : 1 ≤ J) (hK : 0 < K) (hi : i.val ∉ activeAt (edge s)) :
    (spanLength (bandEnd K s i) (stamp (anchor s i)) : ℝ) ≤
      spanFactor B K * B.H J i.val.1 := by
  let d := 4 * (i.val.1 - K)
  let e := 4 * (i.val.1 + K + 1)
  have hde : d ≤ e := by unfold d e; omega
  have hd : offset w e = offset w d + ∑ j ∈ range (e-d), length w (d+j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hde]
    exact sum_range_add _ _ _
  have hu : spanLength (bandEnd K s i) (stamp (anchor s i)) ≤
      ∑ j ∈ range (e-d), length w (d+j) := by
    have hlo : offset w d ≤ min (stamp (anchor s i)) (bandEnd K s i) :=
      (band_window hK hi).1
    have hhi : max (stamp (anchor s i)) (bandEnd K s i) ≤ offset w e :=
      (band_window hK hi).2
    unfold spanLength
    omega
  have ha := B.ha₀
  have hh := Scale.H_nonneg B.a B.shift J i.val.1
  have hs (j : ℕ) (hj : j ∈ range (e-d)) :
      (length w (d+j) : ℝ) ≤ (3+4*B.a) * (2 * B.a^K * B.H J i.val.1) := by
    have := mem_range.mp hj
    have hle : (d+j)/4 ≤ i.val.1 + K := by unfold e at *; omega
    exact (length_le P hv (d+j)).trans (mul_le_mul_of_nonneg_left
      ((Scale.H_mono B.ha B.hshift B.hratio J hle).trans
        (Scale.H_add_le B.ha B.hshift B.hratio hJ _ _)) (by positivity))
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_sum] at hu'
  apply (hu'.trans (sum_le_sum hs)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have hd' : ((e-d : ℕ) : ℝ) ≤ 4 * (2 * (K:ℝ) + 1) := by
    exact_mod_cast (show e-d ≤ 4 * (2*K+1) by unfold e d; omega)
  exact (mul_le_mul_of_nonneg_right hd' (by positivity :
    0 ≤ (3+4*B.a) * (2 * B.a^K * B.H J i.val.1))).trans_eq (by unfold spanFactor; ring)

/-- Waiting-clock estimates for omitted returns and retained band steps. -/
theorem relative_le {a : ℝ} (ha : 1 < a) {j k l n : ℕ} (h : k ≤ j + n) :
    a^l / a^j ≤ a^n * (a^l / a^k) := by
  have ha' := zero_lt_one.trans ha
  have hu := pow_le_pow_right₀ ha.le h
  rw [pow_add] at hu
  field_simp
  exact hu

theorem band_ratio {a : ℝ} (ha : 1 < a) {j l : ℕ} (h : l ≤ j + K) :
    a^l / a^j ≤ a^K := by
  have ha' := zero_lt_one.trans ha
  rw [div_le_iff₀ (by positivity), mul_comm, ← pow_add]
  exact pow_le_pow_right₀ ha.le h

#print axioms sum_matched
#print axioms span_le

end Kirchhoff.Gevrey.ComparePassive
