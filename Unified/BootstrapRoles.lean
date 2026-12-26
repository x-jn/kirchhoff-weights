module

public import Unified.BootstrapShot
public import Unified.BootstrapJump
public import Unified.BootstrapParameter

@[expose] public section

/-!
# Changes of passive roles at an internal middle

The same physical state is read on two adjacent edges. Each pair
changing roles is an external coordinate in one reading. We bound
these pairs by the coarse (S1) inequality before making any estimate
on the jump of the reference.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Damping.Arcs Damping.Waits Real

variable {K : Type} {S : K → Type} {M W : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k}
    {μ α H L D Z : ℝ} {w : Fin M → ℤ → ℝ}
    {Y : m.States S} {E : Type} {P : Reference m S E} {q : Parameters m E} {Q : Set E}

theorem ExternalSize.weaken (he : ExternalSize P I μ L Q)
    (hL : 0 ≤ L) (hH : L ≤ H) (hα : α ≤ μ) :
    ExternalSize P I α H Q := by
  intro e i j hj x hx
  exact (he e i j hj x hx).trans (mul_le_mul hH
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hα)
      (Profile.distance_nonneg _))) (exp_pos _).le (hL.trans hH))

theorem ExternalSize.actual (he : ExternalSize P I α (H-1) Q)
    (hy : NodeBound m I α w (Y - evaluate P q) D)
    (hsmall : ∀ e (i : Times m e), w e i.val * D ≤ 1)
    (hq : ∀ e i, q e i ∈ Q)
    {e : Fin M} (i : Times m e) {j : S (m.kind e)} (hj : j ≠ I (m.kind e)) :
    ‖Y e i j‖ ≤ H * exp (-α * Profile.distance i.val) := by
  have h : Profile.weight α (Cascade.Wiring.external I (m.kind e)) i.val j =
      exp (-α * Profile.distance i.val) := by
    simp [Profile.weight,Profile.exponent,Cascade.Wiring.external_other _ hj]
  rw [← h]
  exact exterior_size hy hsmall (by rw [h]; exact he e i j hj _ (hq e i))

/-- At most two labels on either side, independently of which of
the adjacent edges is planar. The label set can be arbitrarily large. -/
def RoleChange (ι : Type) [DecidableEq ι] (m : Layout K (Fin M)) (I : ∀ k, S k)
    (Y : m.States S) (q : Parameters m (ℝ × ℝ)) (Z : ℝ) : Prop :=
  ∀ e f : Fin M, f.val = e.val+1 →
    ∃ (A B C : Finset ι) (x v : ι → ℝ → ℝ) (β t : ℝ),
      0 ≤ β ∧ stiffness B β x t ≤ Z ∧ stiffness C β x t ≤ Z ∧
      q e (last _ _) = parameter A B β x v t ∧
      q f (first _ _) = parameter A C β x v t ∧
      (B \ C).card ≤ 2 ∧ (C \ B).card ≤ 2 ∧
      (∀ i ∈ B \ C, ∃ j, j ≠ I (m.kind f) ∧ (x i t,v i t) = Y f (first _ _) j) ∧
      (∀ i ∈ C \ B, ∃ j, j ≠ I (m.kind e) ∧ (x i t,v i t) = Y e (last _ _) j)

def jumpFactor (Z H : ℝ) := (1+Z) * 2 * H^2

theorem RoleChange.drift {ι : Type} [DecidableEq ι] {P : Reference m S (ℝ × ℝ)}
    {q : Parameters m (ℝ × ℝ)} {Q : Set (ℝ × ℝ)}
    (hrole : RoleChange ι m I Y q Z) (he : ExternalSize P I α (H-1) Q)
    (hy : NodeBound m I α w (Y - evaluate P q) D)
    (hsmall : ∀ e (i : Times m e), w e i.val * D ≤ 1)
    (hq : ∀ e i, q e i ∈ Q) (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hw : ∀ e f : Fin M, f.val = e.val+1 → m.right e ≤ m.left f) :
    SwitchDrift q α (jumpFactor Z H) := by
  intro e f hef
  obtain ⟨A,B,C,x,v,β,t,hβ,h₁,h₂,h₃,h₄,h₅,h₆,hin,hout⟩ := hrole e f hef
  have hwait := hw e f hef
  have hp : Profile.distance (first (m.left f) (m.right f)).val = (m.left f:ℝ) := by
    change Profile.distance (-(m.left f:ℤ)) = _
    simp [Profile.distance]
  have hm : Profile.distance (last (m.left e) (m.right e)).val = (m.right e:ℝ) := by
    change Profile.distance ((m.right e:ℤ)+1) = _
    rw [Profile.distance,ite_eq_right (by omega : ¬ (m.right e:ℤ)+1 ≤ 0)]
    simp
  rw [h₃,h₄]
  refine (parameter_switch (r := H * exp (-α * (m.right e:ℝ)))
    A hβ h₁ h₂ h₅ h₆ ?_ ?_).trans_eq ?_
  · intro i hi
    obtain ⟨j,hj,ht⟩ := hin i hi
    rw [amp,ht]
    have ha := he.actual hy hsmall hq (first _ _) hj
    rw [hp] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left
      (exp_le hα le_rfl (Nat.cast_nonneg _) (Nat.cast_le.mpr hwait)) hH)
  · intro i hi
    obtain ⟨j,hj,ht⟩ := hout i hi
    rw [amp,ht]
    have ha := he.actual hy hsmall hq (last _ _) hj
    rwa [hm] at ha
  · rw [jumpFactor,mul_pow,sq (exp _),← exp_add,
      show -α * (m.right e:ℝ) + -α * (m.right e:ℝ) =
        -(2*α) * (m.right e:ℝ) by ring]
    norm_num
    ring

end Kirchhoff.Unified.Stage.Bootstrap
