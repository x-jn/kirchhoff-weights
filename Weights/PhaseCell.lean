module

public import Weights.PhaseTame
public import Unified.SelectPath

@[expose] public section

/-!
# Criteria on the chronological one-step cells

The same cell and parameter path serve both orientations. At an
outgoing cut only the order of the factors and the adjugates change.
The additive perturbation is charged once by its sum, even for long
stays.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Unified.Select Finset
open Unified.Forecast (Parameter)
open scoped Classical

def orient (d : HalfStay.Data) (Z : Op) := if d.out then adjugate Z else Z

def timeAt (d : HalfStay.Data) (n k : ℕ) := if d.out then n-(k+1) else k

structure CellBounds (f : Cell) (d : HalfStay.Data) (p : Parameter) (R C q ζ : ℝ) : Prop where
  arc : ∀ u, ‖u-p‖ ≤ R → ∀ k, ‖f.arc k u - orient d (d.A k)‖ ≤ C * (‖u-p‖ + ζ)
  flight : d.out → ∀ u, ‖u-p‖ ≤ R → ‖f.flight u - d.flight‖ ≤ C * (‖u-p‖ + ζ)
  lip : ∀ u, ‖u-p‖ ≤ R → ∀ v, ‖v-p‖ ≤ R →
    ‖f.period u - f.period v‖ ≤ C * ‖u-v‖
  tail : ∀ u, ‖u-p‖ ≤ R → ∀ k, ‖f.arc k u - f.period u‖ ≤ C * q^k

variable {f : Cell} {d : HalfStay.Data} {p : Parameter} {U : ℕ → Op} {E : ℕ → ℝ}
    {s n k : ℕ} {R C q ζ ε W δ : ℝ} {u : ℕ → Parameter}

theorem CellBounds.outgoing (h : Controlled f d p R C q ζ) (ho : d.out) :
    CellBounds f d p R C q ζ := by
  refine ⟨?_,fun _ => h.flight,h.lip,h.tail⟩
  intro x hx j
  rw [orient,ite_eq_left ho]
  exact (h.arc x hx j).2

theorem timeAt_lt (d : HalfStay.Data) (hk : k < n) : timeAt d n k < n := by
  unfold timeAt
  split <;> omega

theorem timeAt_sum (d : HalfStay.Data) (n : ℕ) (E : ℕ → ℝ) :
    ∑ k ∈ range n, E (timeAt d n k) = ∑ k ∈ range n, E k := by
  by_cases ho : d.out
  · rw [← sum_range_reflect E n]
    refine sum_congr rfl fun j _ => ?_
    rw [timeAt,ite_eq_left ho,show n-(j+1) = n-1-j by omega]
  simp only [timeAt,ite_eq_right ho]

theorem orient_sub (d : HalfStay.Data) (X Y : Op) :
    ‖orient d X - orient d Y‖ = ‖X - Y‖ := by
  unfold orient
  split
  · exact norm_adjugate_sub ..
  rfl

theorem orient_twice (d : HalfStay.Data) (X : Op) : orient d (orient d X) = X := by
  unfold orient
  split
  · exact adjugate_adjugate _
  rfl

theorem orient_det (d : HalfStay.Data) (X : Op) : (orient d X).det = X.det := by
  unfold orient
  split
  · exact det_adjugate _
  rfl

theorem sample_time (d : HalfStay.Data) (U : ℕ → Op) (s : ℕ) (hk : k < n) :
    (sample d U s n).A k = orient d (U (s+timeAt d n k)) := by
  by_cases ho : d.out
  · simp only [sample,orient,timeAt,ite_eq_left ho,reverseOp,mirror,
      show s+n-(k+1) = s+(n-(k+1)) by omega]
  simp only [sample,orient,timeAt,ite_eq_right ho,shift]

def periodAt (d : HalfStay.Data) (f : Cell) (u : ℕ → Parameter) (n k : ℕ) :=
  orient d (f.period (u (timeAt d n k)))

theorem CellBounds.variation (h : CellBounds f d p R C q ζ)
    (hu : ∀ j < n, ‖u j-p‖ ≤ R) :
    Gevrey.MovingProduct.variation (periodAt d f u n) 0 n ≤
      C * Unified.Forecast.variation u (n-1) := by
  have he : Gevrey.MovingProduct.variation (periodAt d f u n) 0 n =
      Gevrey.MovingProduct.variation (fun k => f.period (u k)) 0 n := by
    by_cases ho : d.out
    · have hx : periodAt d f u n = reverseOp (fun k => f.period (u k)) n := by
        funext k
        simp only [periodAt,orient,timeAt,ite_eq_left ho,reverseOp,mirror]
      rw [hx,variation_reverse]
    have hx : periodAt d f u n = (fun k => f.period (u k)) := by
      funext k
      simp only [periodAt,orient,timeAt,ite_eq_right ho]
    rw [hx]
  rw [he,Gevrey.MovingProduct.variation,Unified.Forecast.variation,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have := mem_range.mp hj
  rw [zero_add,norm_sub_rev]
  exact h.lip _ (hu _ (by omega)) _ (hu _ (by omega))

theorem CellBounds.regular (h : CellBounds f d p R C q ζ)
    (hc : 0 ≤ C) (hε : ε ≤ R) (hd : ∀ j, (U j).det = 1)
    (hu : ∀ j ≤ n, ‖u j-p‖ ≤ ε)
    (hv : C * Unified.Forecast.variation u (n-1) ≤ δ)
    (hadd : W + C * (ε + ζ) ≤ δ) (hsmall : W ≤ δ)
    (he : ∀ j, 0 ≤ E j) (hs : ∑ j ∈ range n, E j ≤ W)
    (harc : ∀ k < n, ‖U (s+timeAt d n k) - f.arc k (u (timeAt d n k))‖ ≤ E (timeAt d n k))
    (hf : d.out → ‖U (s+n) - f.flight (u n)‖ ≤ W) :
    Regular d (sample d U s n) (periodAt d f u n) (fun j => E (timeAt d n j)) C q δ := by
  have hr (j) (hj : j ≤ n) := (hu j hj).trans hε
  have he' (k) (hk : k < n) : E (timeAt d n k) ≤ W :=
    (single_le_sum (f := E) (fun j _ => he j) (mem_range.mpr (timeAt_lt d hk))).trans hs
  refine ⟨?_,?_,?_,(h.variation (fun j hj => hr j hj.le)).trans hv,fun _ => he _,?_,?_⟩
  · intro j hj
    rw [sample_time d U s (show j < n from hj),orient_det,hd]
  · intro j hj
    have hj' := (timeAt_lt d (show j < n from hj)).le
    rw [sample_time d U s (show j < n from hj),← orient_sub d,orient_twice]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f.arc j (u (timeAt d n j))) _).trans
      ((add_le_add ((harc j hj).trans (he' j hj)) ?_).trans hadd)
    exact (h.arc _ (hr _ hj') _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu _ hj') le_rfl) hc)
  · intro ho
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f.flight (u n)) _).trans
      ((add_le_add (hf ho) ?_).trans hadd)
    exact (h.flight ho _ (hr n le_rfl)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu _ le_rfl) le_rfl) hc)
  · change ∑ j ∈ range n, E (timeAt d n j) ≤ δ
    rw [timeAt_sum]
    exact hs.trans hsmall
  · intro j hj
    have hj' := (timeAt_lt d (show j < n from hj)).le
    rw [sample_time d U s (show j < n from hj),periodAt,orient_sub,add_comm (C * q^j)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f.arc j (u (timeAt d n j))) _).trans
      (add_le_add (harc j hj) (h.tail _ (hr _ hj') _))

theorem CellBounds.regular_exact (h : CellBounds f d p R C q ζ)
    (hc : 0 ≤ C) (hε : ε ≤ R) (hd : ∀ j, (U j).det = 1)
    (hu : ∀ j ≤ n, ‖u j-p‖ ≤ ε)
    (hv : C * Unified.Forecast.variation u (n-1) ≤ δ)
    (hadd : C * (ε + ζ) ≤ δ) (hδ : 0 ≤ δ)
    (harc : ∀ k < n, U (s+timeAt d n k) = f.arc k (u (timeAt d n k)))
    (hf : d.out → U (s+n) = f.flight (u n)) :
    ∃ P E, Regular d (sample d U s n) P E C q δ := by
  refine ⟨_,_,h.regular (E := 0) hc hε hd hu hv ((zero_add _).le.trans hadd) hδ
    (fun _ => le_rfl) (by simp) ?_ ?_⟩
  · intro k hk
    simp only [harc k hk,sub_self,norm_zero,Pi.zero_apply,le_refl]
  intro ho
  simp only [hf ho,sub_self,norm_zero,le_refl]

end Kirchhoff.Weights.Phase
