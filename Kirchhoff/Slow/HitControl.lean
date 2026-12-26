module

public import Kirchhoff.Slow.Forced

@[expose] public section

/-!
# One-step derivative bounds on the matching box

The Jacobian bound is along the whole two-sided sequence, including the
finite set of visits straddling changes of the prescribed word.
-/

noncomputable section

namespace Kirchhoff.Slow.Matching.System.LocalBounds

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : System Z V} {ε M C₀ L H T R : ℝ} {x : Pair Z V}
  (h : S.LocalBounds ε M C₀ L H T)

include h

theorem fast_fast_bound (hx : Box ε M x) (i : ℤ) (v : Z) :
    ‖S.fastDerivative ε x i (v,0)‖ ≤ C₀ * (M + 1) * ε ^ 2 * ‖v‖ := by
  let z := x.1 i
  let u := S.slowAt ε x i
  have hz := (x.1.norm_coe_le_norm i).trans hx.1
  have h₁ := (h.fast_smooth i _ hz u).hasFDerivAt
  have h₂ : HasFDerivAt (fun t => (t,u)) (ContinuousLinearMap.inl ℝ Z V) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const u z)
  have h₃ : HasFDerivAt (fun a => S.Q i a u)
      ((S.fastDerivative ε x i).comp (ContinuousLinearMap.inl ℝ Z V)) z :=
    by
    have h₄ := h₁.comp z h₂
    exact h₄
  have hb := (fderiv ℝ (fun a => S.Q i a u) z).le_opNorm v
  have hu := h.fast_z i z hz u
  have hd := hb.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  rw [h₃.fderiv] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) h.constant).trans_eq (by ring))
    (norm_nonneg _))

theorem fast_bound (hx : Box ε M x) (i : ℤ) (v : Z × V) :
    ‖S.fastDerivative ε x i v‖ ≤ C₀ * (M + 2) * ε ^ 2 * ‖v‖ := by
  have hM := h.radius
  have hc := h.constant
  have hv : (v.1, (0:V)) + ((0:Z), v.2) = v := by simp
  conv_lhs => rw [← hv, map_add]
  exact (norm_add_le _ _).trans ((add_le_add
    ((h.fast_fast_bound hx i _).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity)))
    ((h.fast_slow_bound hx i _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) (by positivity)))
    ).trans_eq (by ring))

theorem hit_bound (he : 0 ≤ ε) (hx : Box ε M x) (hA : ∀ i, ‖S.A i‖ ≤ R) (i : ℤ) :
    ‖fderiv ℝ (S.hit ε i) (S.point ε x i)‖ ≤ max (R + C₀ * (M+2) * ε^2) (1+ε*L) := by
  have hR := (norm_nonneg _).trans (hA i)
  have hL := h.first
  rw [(h.jacobian_spec hx i).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ((show 0 ≤ 1+ε*L by positivity).trans
    (le_max_right _ _)) ?_
  intro v
  rw [jacobian_apply]
  apply norm_prod_le_iff.mpr
  constructor
  · refine (norm_add_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [add_mul]
    exact add_le_add (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hA i) (norm_fst_le v))
      (h.fast_bound hx i v)
  · exact ContinuousLinearMap.le_of_opNorm_le_of_le _
      ((h.slow_bound he x i).trans (le_max_right _ _)) le_rfl

end Kirchhoff.Slow.Matching.System.LocalBounds
