module

public import Kirchhoff.Gevrey.IdealTaylorMarks

@[expose] public section

/-!
# Uniform invertibility of the terminal displacement

The right marked monodromy has no fixed nonzero vector. This persists,
with one inverse bound over the finite profile set, for all Jacobians
sufficiently far down the right tail. We use the full marked chart.
-/
noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Cascade Cascade.UniformInverse Filter
open scoped Topology

section Linear
variable {S : Type*} [Fintype S] {μ : ℝ} {A : Operator S}

private theorem fixed_zero {E : Space S ≃L[ℝ] Space S}
    {u s : S → ℝ} (hμ : 0 < μ) (hg : Profile.Gap μ u s)
    (hd : ∀ v, A (E v) = E (Profile.diagonal u s v)) (x : Space S) (hx : A x = x) :
    x = 0 := by
  obtain ⟨v,rfl⟩ := E.surjective x
  rw [hd] at hx
  have he := E.injective hx
  suffices v = 0 by rw [this, map_zero]
  funext j
  have hj : (u j * (v j).1,s j * (v j).2) = v j := congrFun he j
  have hu : u j - 1 ≠ 0 := by
    intro h
    have hm := (hg j).1
    rw [sub_eq_zero.mp h, abs_one] at hm
    exact (Real.one_lt_exp_iff.mpr hμ).not_ge hm
  have hs : s j - 1 ≠ 0 := by
    intro h
    have hm := (hg j).2
    rw [sub_eq_zero.mp h, abs_one] at hm
    exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ)).not_ge hm
  apply Prod.ext
  · apply (mul_eq_zero.mp (show (u j - 1) * (v j).1 = 0 by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact congrArg Prod.fst hj)).resolve_left hu
  · apply (mul_eq_zero.mp (show (s j - 1) * (v j).2 = 0 by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact congrArg Prod.snd hj)).resolve_left hs

private theorem bound_of_no_fixed (h : ∀ x : Space S, A x = x → x = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, ‖x‖ ≤ D * ‖x - A x‖ := by
  let L := ContinuousLinearMap.id ℝ (Space S) - A
  have hi : Function.Injective L.toLinearMap := by
    intro x y hxy
    have he : L (x - y) = 0 := (map_sub _ x y).trans (sub_eq_zero.mpr hxy)
    exact sub_eq_zero.mp (h _ (sub_eq_zero.mp (show x-y-A (x-y) = 0 from he)).symm)
  let F := (LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv
  refine ⟨‖F.symm.toContinuousLinearMap‖ + 1, by positivity, ?_⟩
  intro x
  calc
    ‖x‖ = ‖F.symm (F x)‖ := by rw [F.symm_apply_apply]
    _ ≤ ‖F.symm.toContinuousLinearMap‖ * ‖F x‖ := F.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ (‖F.symm.toContinuousLinearMap‖ + 1) * ‖F x‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ = _ := rfl

private theorem perturb_bound {D : ℝ} (hD : 0 < D)
    (h : ∀ x, ‖x‖ ≤ D * ‖x - A x‖)
    (P : Operator S) (hp : ‖P - A‖ ≤ (1/2) / D) (x : Space S) :
    ‖x‖ ≤ 2 * D * ‖x - P x‖ := by
  have hh : ‖P x - A x‖ ≤ (1/2) / D * ‖x‖ :=
    ((P-A).le_opNorm x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have ha := (h x).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le_norm_sub_add_norm_sub x (P x) (A x)).trans
      (add_le_add le_rfl hh)) hD.le)
  rw [mul_add, ← mul_assoc D, mul_div_cancel₀ _ hD.ne'] at ha
  linarith only [ha]

end Linear

variable {B : Box} {K : ℕ}

/-- A lower displacement estimate that is uniform across all types and
all sufficiently large signed indices on the right. -/
theorem eventually_displacement (p : Pattern B K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i : ℤ in atTop, ∀ k x, ‖x‖ ≤ D * ‖x - p.jac k i x‖ := by
  have h (k : EdgeTypes.K p.p Bool) :
      ∃ D : ℝ, 0 < D ∧ ∀ x, ‖x‖ ≤ D * ‖x - p.rightJac k x‖ := by
    obtain ⟨u,s,hg,hd⟩ := p.rightJac_diagonal k
    exact bound_of_no_fixed (fixed_zero B.hμ hg hd)
  choose M _ hM using h
  have hall : ∀ᶠ D in atTop, ∀ k, M k ≤ D :=
    eventually_all.mpr fun k => eventually_ge_atTop (M k)
  obtain ⟨D,hD,hbound⟩ := ((eventually_gt_atTop 0).and hall).exists
  refine ⟨2 * D, by positivity, eventually_all.mpr (fun k => ?_)⟩
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp (p.rightJac_limit k)).eventually_le_const
    (show 0 < (1/2) / D by positivity)] with i hi
  exact perturb_bound hD (fun x => (hM k x).trans
    (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _))) _ hi

theorem terminal_displacement {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V →L[ℝ] V} {C M D δ τ : ℝ} (hc : 0 < C)
    (h : ∀ x, ‖x‖ ≤ C * ‖x - A x‖)
    {x x' y y' : V} (hx : ‖x' - x‖ ≤ M * τ) (hy : ‖y' - y‖ ≤ M * τ)
    (he : ‖x' - y' - A (x-y)‖ ≤ δ / C * D) :
    ‖x-y‖ ≤ (2 * C * M) * τ + δ * D := by
  apply (h (x-y)).trans
  have h₀ : x-y-A (x-y) = (x - x') + (y' - y) + (x' - y' - A (x-y)) := by abel
  rw [h₀]
  have h₁ : ‖x - x'‖ ≤ M * τ := by rwa [norm_sub_rev]
  calc
    _ ≤ C * ((M * τ + M * τ) + δ / C * D) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ hy)) he)) hc.le
    _ = _ := by field_simp; ring

end Kirchhoff.Gevrey.Joint
