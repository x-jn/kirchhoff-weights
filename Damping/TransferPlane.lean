module

public import Damping.TransferWidth
public import Weights.OldPlane
public import Weights.PhaseProducts

@[expose] public section

/-!
# The actual products in the Euclidean phase convention

Identity padding permits the use of a total sequence of determinant-one
maps after a finite stopping time. Padding is absent on the given path.
-/

noncomputable section
namespace Damping.Transfer

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.Products
open Kirchhoff.Weights.Old (Period Controlled Area)
open Kirchhoff.Weights.Phase (ProductBound)
open Damping.Waits Real

variable {T : ℕ → PairOp} {n s t u : ℕ} {M k a R ω C : ℝ} {A : ℕ → Period}
variable {S H : ℕ → ℝ} {p : ℕ → ℕ}

def plane (T : ℕ → PairOp) (n u : ℕ) : Op :=
  if u < n then ofPairOp (T u) else 1

theorem plane_eq (T : ℕ → PairOp) (hu : u < n) : plane T n u = ofPairOp (T u) :=
  ite_eq_left hu

theorem plane_segment (T : ℕ → PairOp) (hs : s+t ≤ n) :
    segment (plane T n) s t = ofPairOp (segment T s t) := by
  induction t with
  | zero => rw [segment_zero, segment_zero, map_one]
  | succ t ih =>
    rw [segment_succ, segment_succ, ih (by omega), plane_eq _ (by omega), map_mul]

theorem plane_bound (ht : t ≤ n) (h : ∀ u v, s ≤ u → u ≤ v → v ≤ t →
    Controlled C (segment T u (v-u))) : ProductBound (plane T n) s t C := by
  intro u l hu hl
  rw [plane_segment T (hl.trans ht)]
  have hc := h u (u+l) hu (Nat.le_add_right _ _) hl
  rw [Nat.add_sub_cancel_left] at hc
  exact hc.plane_norm

theorem reduced_area {d : Period} (hm : 1 ≤ M) (hk : k^2 ≤ (2*M)⁻¹)
    (hd : Period.Valid M d) (ρ : ℝ) : Area (reduced k d ρ) := by
  intro x y
  rw [reduced_apply, reduced_apply, shear_area (-k)]
  exact ((shift_valid hm hk hd).area ρ _ _).trans (shear_area k x y)

theorem plane_det (hm : 1 ≤ M) (hk : k^2 ≤ (2*M)⁻¹)
    (ha : ∀ u < n, Period.Valid M (A u)) (a R ω : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (u : ℕ) :
    (plane (reducedStep A a R ω k S H p) n u).det = 1 := by
  by_cases hu : u < n
  · rw [plane_eq _ hu]
    exact (reduced_area hm hk (ha u hu) _).plane_det
  · rw [plane, ite_eq_right hu]
    change LinearMap.det ((1 : Op).toLinearMap) = 1
    rw [ContinuousLinearMap.toLinearMap_one, map_one]

end Damping.Transfer
