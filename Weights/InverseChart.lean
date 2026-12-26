module

public import Weights.InverseJoint

@[expose] public section

/-!
# Applying the joint bounds to active sections

The geometric center of the derivative table, the reference at the
current parameters and the active input to the trial map can all
differ. Smallness of a mixed increment is only tested at two points.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Set Metric Cascade.UniformInverse Filter
open scoped Topology

variable {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype J]

structure ShotDomain (K : Set (P × Space J)) (R C : ℝ)
    (F : P → Space J → Space J) (M : J → P → Space J → Transfer) (s : J → ℝ) : Prop where
  value : Joint K R C F
  transfer : ∀ j, Joint K R C (M j)
  row : ∀ j, s j < 1 → ∀ q y, F q y j = M j q y (y j)

/-- The two stopped maps are compared with the energy and the passive
pairs fixed. No derivative of the perturbed pulse is requested. -/
structure Mixed (F : Space J → Space J) (M : J → Space J → Transfer)
    (s : J → ℝ) (f : Space J → Space J) (x y : Space J) (η : ℝ) : Prop where
  ordinary : ‖(f y-f x)-(F y-F x)‖ ≤ η * ‖y-x‖
  exterior : ∀ j, s j < 1 → ∃ T : Space J → Transfer,
    f x j = T x (x j) ∧ f y j = T y (y j) ∧ ‖T y-M j y‖ ≤ η ∧
    ‖(T y-T x)-(M j y-M j x)‖ ≤ η * ‖y-x‖

variable {K : Set (P × Space J)} {R C H B r w η δ : ℝ}
    {p q q' : P} {x y z : Space J} {F : P → Space J → Space J}
    {M : J → P → Space J → Transfer} {f : Space J → Space J} {s : J → ℝ}

namespace ShotDomain

theorem mono {R' C' : ℝ} (h : ShotDomain K R C F M s) (hR : R' ≤ R) (hC : C ≤ C') :
    ShotDomain K R' C' F M s :=
  ⟨h.value.mono hR hC,fun j => (h.transfer j).mono hR hC,h.row⟩

theorem mixed_self (h : ShotDomain K R C F M s) (q : P) (x y : Space J) :
    Mixed (F q) (fun j => M j q) s (F q) x y 0 := by
  refine ⟨by simp,fun j hj => ⟨M j q,h.row j hj _ _,h.row j hj _ _,?_,?_⟩⟩ <;> simp


theorem parameters (h : ShotDomain K R C F M s)
    (h₁ : (q,y) ∈ cthickening R K) (h₂ : (q',y) ∈ cthickening R K)
    (hB : C * ‖q-q'‖ ≤ w * B) :
    OutputComparison s y (F q y) (F q' y) (w*B) :=
  ⟨(h.value.parameter h₁ h₂).trans hB, fun j hj =>
    ⟨M j q y,M j q' y,h.row j hj _ _,h.row j hj _ _,
      ((h.transfer j).parameter h₁ h₂).trans hB⟩⟩

theorem linearize (h : ShotDomain K R C F M s) (hC : 0 ≤ C) (hH : C ≤ H)
    (hz : (p,z) ∈ K) (hr : r ≤ R) (hq : ‖q-p‖ ≤ r) (hx : ‖x-z‖ ≤ r) (hy : ‖y-z‖ ≤ r)
    (hsize : ∀ j, s j < 1 → ‖x j‖ ≤ H * s j ∧ ‖x j-z j‖ ≤ δ * s j)
    (hm : Mixed (F q) (fun j => M j q) s f x y η) (hδ : C*r+η ≤ δ) :
    LocalComparison f (fderiv ℝ (F p) z) x y z s H δ := by
  have hz' : (p,z) ∈ cthickening R K := self_subset_cthickening K hz
  refine ⟨h.value.variation hC hz hr hq hx hy hm.ordinary hδ,fun j hj => ?_⟩
  obtain ⟨T,ht₁,ht₂,ht₃,ht₄⟩ := hm.exterior j hj
  have hrow : ∀ᶠ u in 𝓝 z, F p u j = M j p u (u j) :=
    Eventually.of_forall (h.row j hj p)
  refine ⟨(hsize j hj).1,(hsize j hj).2,T,M j p z,fderiv ℝ (M j p) z,
    Cascade.Residual.row_derivative (h.value.smooth hz') ((h.transfer j).smooth hz') hrow,
    ht₁,ht₂,?_,((h.transfer j).first.size _ hz').trans hH,
    (h.transfer j).variation hC hz hr hq hx hy ht₄ hδ⟩
  have he := ((h.transfer j).value.change _ (joint_mem hz hr hq hy) _ hz').trans
    (mul_le_mul_of_nonneg_left (joint_dist hq hy) hC)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (M j q y) _).trans
  rw [add_comm]
  exact (add_le_add he ht₃).trans hδ


/-- The first comparison has the trial parameters and the second
moves to the model parameters. Both use the physical trial input. -/
theorem new_edge (h : ShotDomain K R C F M s) (hC : 0 ≤ C) (hH : C ≤ H)
    (hz : (p,z) ∈ K) (hr : r ≤ R) (hq : ‖q-p‖ ≤ r) (hq' : ‖q'-p‖ ≤ r)
    (hx : ‖x-z‖ ≤ r) (hy : ‖y-z‖ ≤ r)
    (hsize : ∀ j, s j < 1 → ‖x j‖ ≤ H * s j ∧ ‖x j-z j‖ ≤ δ * s j)
    (htrial : ∀ j, s j < 1 → ‖y j‖ ≤ H * s j) (hδ : C*r ≤ δ)
    {X x' : Space J} (h₁ : OutputComparison s y X (F q' y) (w*B))
    (h₂ : C * ‖q'-q‖ ≤ w * B) (h₄ : ∀ j, ‖(F q x-x') j‖ ≤ s j * (w*B)) :
    ShotComparison s (fderiv ℝ (F p) z) x x' y X H B δ w := by
  refine ⟨htrial,F q,z,F q' y,h₁,
    h.parameters (joint_mem hz hr hq' hy) (joint_mem hz hr hq hy) h₂,?_,h₄⟩
  exact h.linearize hC hH hz hr hq hx hy hsize (h.mixed_self q x y) (by simpa using hδ)

end ShotDomain
end Kirchhoff.Weights.Inverse
