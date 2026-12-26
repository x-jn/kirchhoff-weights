module

public import Damping.ArcsMotion
public import Unified.StageLossTail

@[expose] public section

/-!
# Two old stops in the same section

Both paths may carry additional passive coordinates at zero.
The section distance includes a genuine energy discrepancy and
the weighted passive discrepancy. The two comparison estimates use
exactly the same distance as the active equation.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Arcs Cascade Finset Damping.Waits Real

structure Old (r : ℝ) where
  A : Finset Label
  I : Finset Label
  i : Label
  j : Label
  β : ℝ
  H : ℝ
  T : ℝ
  m : ℝ
  ν : ℝ
  τ : ℝ
  a : ℝ
  σ : ℝ
  D : ℝ
  t : ℝ
  s : ℝ
  W : Label → ℝ
  L : Label → ℝ
  ρ : Label → ℝ
  d : Label → ℝ
  x : Label → ℝ → ℝ
  v : Label → ℝ → ℝ
  y : Label → ℝ → ℝ
  w : Label → ℝ → ℝ
  sectionData : OnSection I A L x v y w i m D
  left : Bounded (I ∪ A) β H T r W ρ d x v
  right : Bounded (I ∪ A) β H T r W ρ d y w
  scales : Scale (I ∪ A) H r W ρ d L
  arrive : j ∈ A
  hit : Hit T τ a σ ν (ρ j) (x j) (v j) t
  hit' : Hit T τ a σ ν (ρ j) (y j) (w j) s

namespace Old

variable {r z B C α : ℝ} {S : ℕ → ℝ} (b : Old r)

def δ : ℝ := sectionDelta (b.I ∪ b.A) b.I b.β b.L b.x b.v b.y b.w b.D

def actual : ℝ := loss (b.I ∪ b.A) b.d b.v 0 b.t
def reference : ℝ := loss (b.I ∪ b.A) b.d b.w 0 b.s

theorem nonneg : 0 ≤ b.δ := b.sectionData.nonneg.trans
  (b.sectionData.parts (fun k hk => b.scales.nonneg k (Finset.subset_union_left hk)) b.β).1

theorem compare (hz : 0 ≤ z) (he : b.δ ≤ C*z)
    (hB : |lossLip b.H b.T b.m b.ν| * C ≤ B) :
    |b.actual - b.reference| ≤ B * (r*z) := by
  have hr := b.left.scale
  refine (b.sectionData.loss b.left b.right b.scales b.arrive b.hit b.hit').trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hr) he b.nonneg
    (mul_nonneg (abs_nonneg _) hr)).trans
    ((by ring : |lossLip b.H b.T b.m b.ν| * r * (C*z) =
      |lossLip b.H b.T b.m b.ν| * C * (r*z)).trans_le
      (mul_le_mul_of_nonneg_right hB (mul_nonneg hr hz)))

theorem duration (hz : 0 ≤ z) (he : b.δ ≤ C*z)
    (hB : |durationLip b.H b.T b.m b.ν| * C ≤ B) :
    |b.t - b.s| ≤ B * z := by
  refine (b.sectionData.duration b.left b.right b.scales b.arrive b.hit b.hit').trans ?_
  exact (mul_le_mul (le_abs_self _) he b.nonneg (abs_nonneg _)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hB hz))

def actualReduced (k ρ : ℝ) := Rop k (curve (b.I ∪ b.A) b.β b.T b.x) ρ b.t
def modelReduced (k ρ : ℝ) := Rop k (curve (b.I ∪ b.A) b.β b.T b.y) ρ b.s

theorem reduced (hz : 0 ≤ z) (he : b.δ ≤ C*z)
    (hB : |reducedLip b.H b.T b.m b.ν| * C ≤ B)
    {k : ℝ} (hk : |k| ≤ 1) (hk₂ : 2*k^2 ≤ b.β) (ρ : ℝ) :
    ‖b.actualReduced k ρ - b.modelReduced k ρ‖ ≤ B * |ρ| * z := by
  refine (b.sectionData.transfer b.left b.right b.scales b.arrive b.hit b.hit' hk hk₂ ρ).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)) he b.nonneg
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
    ((by ring : |reducedLip b.H b.T b.m b.ν| * |ρ| * (C*z) =
      |reducedLip b.H b.T b.m b.ν| * C * |ρ| * z).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (abs_nonneg _)) hz))

end Old
end Kirchhoff.Unified.Stage.Loss
