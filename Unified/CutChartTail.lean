module

public import Unified.ForecastSigned
public import Unified.StageReturnBounds
public import Unified.InverseReference

@[expose] public section

/-!
# Exponential closeness in the signed section

Compare the chosen trajectory to the trajectory at the measured
frequencies first. The latter has the required moving end exactly.
Both estimates use the same uniform constants of the four cuts.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Factors Cascade.EdgeTypes Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Metric
open Forecast (Parameter)
open UniformInverse.Profile (distance)
open Damping.Extension (cutDistance)

variable {p : ℕ} [NeZero p] {a f g β E δ D μ ε : ℝ} {V : Set Key}
    {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p} {q : Parameter}

theorem signedValue_tail (h : Room X δ D) (ha : 0 < a)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) δ)
    (hμ : μ ≤ δ) (hq : q ∈ closedBall (β,E) δ)
    (k : K p Bool) {v : Axis k → ℝ}
    (hv : ‖v - EdgeTypes.freq a f g b k‖ ≤ ε) (hε : ε ≤ δ)
    (i : ℤ) (j : S k) :
    ‖signedValue b X hf k i q j - included k (movingPoint m P k (Restore.side i) (q,v)) j‖ ≤
      D * (Real.exp (-μ * distance i) + ε) := by
  let w := EdgeTypes.freq a f g b k
  let Y := signedReference X hf k
  have hc := branch_control h ha hf hb k
  have hp : (q,v) ∈ closedBall ((β,E),w) δ := by
    rw [mem_closedBall,Prod.dist_eq,dist_eq_norm v w]
    exact max_le (mem_closedBall.mp hq) (hv.trans hε)
  have hd : ‖(q,w) - (q,v)‖ ≤ ε := by
    rw [← dist_eq_norm,dist_comm,Prod.dist_eq,dist_self,dist_eq_norm v w]
    exact max_le ((norm_nonneg _).trans hv) hv
  have hl : ‖Y (q,w) i - Y (q,v) i‖ ≤ D * ε :=
    ((Y (q,w) - Y (q,v)).norm_coe_le_norm i).trans
      ((hc.ordinary _ (base_mem _ hq) _ hp).trans (mul_le_mul_of_nonneg_left hd h.bound.le))
  have ht : ‖Y (q,v) i - included k (movingPoint m P k (Restore.side i) (q,v))‖ ≤
      D * Real.exp (-μ * distance i) := by
    by_cases hi : i ≤ 0
    · rw [show Restore.side i = false by simp [Restore.side,hi],← signedLeft_eq]
      exact (hc.size _ hp).left_profile_bound hμ hi
    · rw [show Restore.side i = true by simp [Restore.side,lt_of_not_ge hi],
        ← signedRight_eq m P hf]
      exact (hc.size _ hp).right_profile_bound hμ (lt_of_not_ge hi)
  rw [add_comm _ ε,mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Y (q,v) i j) _).trans
    (add_le_add ((norm_le_pi_norm _ j).trans hl) ((norm_le_pi_norm _ j).trans ht))

/-- The two zero-distance indices of a signed profile are precisely
the two chronological stamps adjacent to its central flight. -/
theorem Restore.Clock.chart_distance {σ : Type} {M : ℕ} (c : Restore.Clock σ p M)
    (e : Fin M) (i : c.Time e) :
    distance i.val = (cutDistance (c.center e.val + c.out e.val) (c.stamp e i) : ℝ) := by
  rw [c.stamp_eq,show c.out e.val = c.m.left e from rfl]
  have hi := i.property.1
  have hd : (cutDistance (c.center e.val + c.m.left e)
      (c.center e.val + (i.val + (c.m.left e:ℤ)).toNat) : ℤ) =
      if i.val ≤ 0 then -i.val else i.val - 1 := by
    unfold cutDistance
    split_ifs <;> omega
  have hc := congrArg (fun z : ℤ => (z : ℝ)) hd.symm
  by_cases h : i.val ≤ 0
  · simpa only [distance,ite_eq_left h,Int.cast_neg,Int.cast_natCast] using hc
  · simpa only [distance,ite_eq_right h,Int.cast_sub,Int.cast_one,Int.cast_natCast] using hc

end Kirchhoff.Unified.Stage
