module

public import Weights.CutReference

@[expose] public section

/-!
# The derivative estimate in the original return index

The forward sequence starts one step after the central flight.
The displacement at the central node can nonetheless be measured
from either mark. Its estimate with the forward mark follows by
compactness and does not require shifting the stated index.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference.Reference

open Filter Set Metric Modal Modal.Mark Cascade Cascade.MarkTemplates CutAssembly
open scoped ContDiff BoundedContinuousFunction

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {r : Fin 4} {h : Rates r}
    {m : MovingMarks β E B V y T} {P : Family a f g β E y T r} (X : Reference m P h)

def deviation (d : Bool) (n : ℕ) (p : MovingMarks.Base r) :=
  if d then X.x p n - m.right P h p else X.x p (-(n:ℤ)) - m.left P h p

theorem deviation_smooth (d : Bool) (n : ℕ) {p}
    (hp : p ∈ closedBall ((β,E),h) X.d) :
    ContDiffAt ℝ 2 (X.deviation d n) p := by
  have hs := X.smooth p hp
  have he (i : ℤ) : ContDiffAt ℝ 2 (fun q => X.x q i) p :=
    (BoundedContinuousFunction.evalCLM ℝ i : (ℤ →ᵇ Chart r) →L[ℝ] Chart r).contDiff.contDiffAt.comp p hs.1
  cases d
  · exact (he (-(n:ℤ))).sub hs.2.1
  · exact (he n).sub hs.2.2

def size (d : Bool) (n : ℕ) (p : MovingMarks.Base r) :=
  ‖X.deviation d n p‖ + ‖fderiv ℝ (X.deviation d n) p‖

private theorem bounded_zero : ∃ C : ℝ,
    ∀ p ∈ closedBall ((β,E),h) X.d, X.size true 0 p ≤ C := by
  have hl : ContinuousOn (X.size true 0) (closedBall ((β,E),h) X.d) := by
    intro p hp
    have hs := X.deviation_smooth true 0 hp
    exact (hs.continuousAt.norm.add (hs.continuousAt_fderiv (by decide)).norm).continuousWithinAt
  obtain ⟨p,_,hp⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    ⟨_,mem_closedBall_self X.radius.le⟩ hl
  exact ⟨_,fun _ hq => hp hq⟩

private theorem tail_size {p} (hp : p ∈ closedBall ((β,E),h) X.d)
    (d : Bool) (n : ℕ) (hn : d = true → 0 < n) :
    X.size d n p ≤ 2 * X.C * Real.exp X.μ * Real.exp (-X.μ * n) := by
  let i : ℤ := if d then n else -(n:ℤ)
  have hd : X.deviation d n = Inverse.tailAt X.x (m.left P h) (m.right P h) i := by
    funext q
    cases d
    · simp [deviation,Inverse.tailAt,Inverse.markAt,i]
    · simp [deviation,Inverse.tailAt,Inverse.markAt,i,(hn rfl).ne']
  have hb : ‖X.deviation d n p‖ ≤ X.C * Real.exp (-X.μ * UniformInverse.Profile.distance i) := by
    rw [hd,Inverse.tailAt,Inverse.markAt]
    split
    · next hi => exact (X.control.size p hp).left_profile_bound le_rfl hi
    · next hi => exact (X.control.size p hp).right_profile_bound le_rfl (lt_of_not_ge hi)
  have hD : (n:ℝ) - 1 ≤ UniformInverse.Profile.distance i := by
    cases d
    · simp [UniformInverse.Profile.distance,i]
    · simp [UniformInverse.Profile.distance,i,(hn rfl).ne']
  have hc : ‖fderiv ℝ (X.deviation d n) p‖ ≤
      X.C * Real.exp (-X.μ * UniformInverse.Profile.distance i) := by
    rw [hd]
    exact X.control.derivative i p hp
  unfold size
  refine (add_le_add hb hc).trans ?_
  rw [← two_mul,← mul_assoc,mul_assoc (2 * X.C),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) X.bound.le)
  rw [Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hD X.rate.le]

/-- The rate is uniform in all scalar parameters and active frequencies.
The norm here controls the derivative in the full native parameter space. -/
theorem decay : ∃ C : ℝ, 0 < C ∧
    ∀ p ∈ closedBall ((β,E),h) X.d, ∀ d n,
      X.size d n p ≤ C * Real.exp (-X.μ * n) := by
  obtain ⟨A,hA⟩ := X.bounded_zero
  let C := 2 * X.C * Real.exp X.μ
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) X.bound) (Real.exp_pos _)
  refine ⟨max A C,lt_max_of_lt_right hC,?_⟩
  intro p hp d n
  by_cases hn : d = true → 0 < n
  · exact (X.tail_size hp d n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  push Not at hn
  obtain ⟨rfl,hn⟩ := hn
  have he : n = 0 := by omega
  subst n
  simpa only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] using
    (hA p hp).trans (le_max_left A C)

end Kirchhoff.Weights.CutReference.Reference
