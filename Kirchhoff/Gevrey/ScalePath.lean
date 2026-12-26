module

public import Kirchhoff.Gevrey.ScaleWindow
public import Kirchhoff.Gevrey.AlignedClock

@[expose] public section

/-!
# Costs on chronological paths

The generation bounds are lifted to actual source stamps. The upper
bound on edge lengths suffices, so a common prefix shortened at a
central return and cut in the last half-stay has the same estimates.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter Finset
open Cascade (Label BandSide WithinBand pastBand futureBand)
open Cascade.Trial (length offset)
open Aligned (chronologicalGen)

variable {a : ℝ} {L : Shift} {δ : ℝ} {K J N l : ℕ} {w v : ℕ → ℕ}

theorem four_sum (f : ℕ → ℝ) (N : ℕ) :
    (∑ e ∈ range (4*N), f (e/4)) = 4 * ∑ j ∈ range N, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ f N]
    have h (i : ℕ) (hi : i ∈ range 4) : f ((4*N+i)/4) = f N := by
      have := mem_range.mp hi
      rw [show (4*N+i)/4 = N by omega]
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
    ring

/-- The bound is only needed on the finite itinerary in use. -/
def StepCap (a : ℝ) (L : Shift) (J N : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ e < 4*N, (length v e : ℝ) ≤ (3+4*a) * H a L J (e/4)

theorem Waits.stepCap (hw : Waits a L K J w) (N : ℕ) : StepCap a L J N w :=
  fun e _ => hw.steps e

theorem Waits.shorter (hw : Waits a L K J w) (hv : ∀ m ≤ 4*N, v m ≤ w m) :
    StepCap a L J N v := by
  intro e he
  have h : length v e ≤ length w e := by
    unfold length
    exact Nat.add_le_add (Nat.add_le_add_right (hv e he.le) 1) (hv (e+1) he)
  exact (Nat.cast_le.mpr h).trans (hw.steps e)

/-- Any subset of steps, including either orientation of a partial path. -/
theorem StepCap.sum (hv : StepCap a L J N v) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j)
    {s : Finset ℕ} (hs : s ⊆ range (offset v (4*N))) :
    (∑ t ∈ s, g (chronologicalGen v t)) ≤
      4 * (3+4*a) * ∑ j ∈ range N, H a L J j * g j := by
  refine (sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => hg (chronologicalGen v t))).trans ?_
  rw [Aligned.sum_generations g N]
  refine (sum_le_sum (s := range (4*N)) (fun e he =>
    mul_le_mul_of_nonneg_right (hv e (mem_range.mp he)) (hg (e/4)))).trans_eq ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [four_sum (fun j => H a L J j * g j)]
  ring

theorem StepCap.relative (hv : StepCap a L J N v) (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J) (l : ℕ)
    {s : Finset ℕ} (hs : s ⊆ range (offset v (4*N))) :
    (∑ t ∈ s, a^l / a^(chronologicalGen v t)) ≤
      8 * (3+4*a) * (FarSum.total L) * (J:ℝ)^2 * a^l := by
  have ha' := zero_lt_one.trans ha
  apply (hv.sum (fun j => a^l/a^j) (fun _ => by positivity) hs).trans
  apply (mul_le_mul_of_nonneg_left (sum_relative ha hL hg hJ (range N) l)
    (by positivity : 0 ≤ 4 * (3+4*a))).trans_eq
  ring

theorem StepCap.tolerances (hv : StepCap a L J N v) (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J)
    {s : Finset ℕ} (hs : s ⊆ range (offset v (4*N))) :
    (∑ t ∈ s, tol a J (chronologicalGen v t)) ≤
      8 * (3+4*a) * (FarSum.total L) * ((J:ℝ)^2 * eps J) := by
  have ha' := zero_lt_one.trans ha
  apply (hv.sum (tol a J) (fun j => (tol_pos ha' J j).le) hs).trans
  apply (mul_le_mul_of_nonneg_left (sum_H_tol ha hL hg hJ (range N))
    (by positivity : 0 ≤ 4 * (3+4*a))).trans_eq
  ring

theorem eventually_path_tolerances (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} {v : ℕ → ℕ}, StepCap a L J N v →
      ∀ s ⊆ range (offset v (4*N)), (∑ t ∈ s, tol a J (chronologicalGen v t)) ≤ δ := by
  filter_upwards [eventually_ge_atTop 1, eventually_pow_eps 2 (8 * (3+4*a) * (FarSum.total L)) hδ]
    with J hJ h N v hv s hs
  exact (hv.tolerances ha hL hg hJ hs).trans h

/-- Uniform constant for either passive band. -/
def bandCost (a : ℝ) (K : ℕ) : ℝ := (4*(K:ℝ)+3) * ((3+4*a) * (2*a^K))

theorem bandCost_pos (ha : 1 < a) (K : ℕ) : 0 < bandCost a K := by
  have ha' := zero_lt_one.trans ha
  unfold bandCost
  positivity

theorem Waits.band_steps (hw : Waits a L K J w) (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J) (i : Label) (S : Finset ℕ)
    (hc : S.card ≤ 4*K+3) (hs : ∀ e ∈ S, WithinBand K i e) :
    ((∑ e ∈ S, length w e : ℕ) : ℝ) ≤ bandCost a K * H a L J i.1 := by
  have ha' := zero_lt_one.trans ha
  have hh := H_nonneg a L J i.1
  have hu (e : ℕ) (he : e ∈ S) :
      (length w e : ℝ) ≤ (3+4*a) * (2*a^K * H a L J i.1) :=
    (hw.steps e).trans (mul_le_mul_of_nonneg_left
      ((H_mono ha hL hg J (hs e he).2).trans (H_add_le ha hL hg hJ i.1 K)) (by positivity))
  rw [Nat.cast_sum]
  apply (sum_le_sum hu).trans
  rw [sum_const, nsmul_eq_mul]
  have hc' : (S.card : ℝ) ≤ 4 * (K:ℝ) + 3 := by exact_mod_cast hc
  apply (mul_le_mul_of_nonneg_right hc' (by positivity :
    0 ≤ (3+4*a) * (2*a^K * H a L J i.1))).trans_eq
  rw [bandCost]
  ring

theorem Waits.band (hw : Waits a L K J w) (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J) (i : Label) (N : ℕ) (d : BandSide) :
    ((∑ e ∈ (match d with
      | .past => pastBand K i
      | .future => futureBand K N i), length w e : ℕ) : ℝ) ≤ bandCost a K * H a L J i.1 := by
  cases d with
  | past =>
    exact hw.band_steps ha hL hg hJ i _ ((Cascade.past_card_le K i).trans (by omega))
      (fun e he => ((Cascade.mem_past_iff ..).mp he).1)
  | future =>
    exact hw.band_steps ha hL hg hJ i _ (Cascade.future_card_le K N i)
      (fun e he => ((Cascade.mem_future_iff ..).mp he).1)

#print axioms StepCap.relative
#print axioms eventually_path_tolerances
#print axioms Waits.band

end Kirchhoff.Gevrey.Scale
