module

public import Kirchhoff.Dynamics.Symplectic
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-!
# Physical periods, frequency dilation and invariant supports

Independent sign changes of the modal pairs commute with the unforced
flow. A signed return becomes periodic in physical variables after at most
two copies. A common dilation of all active frequencies changes only the
clock. Zero extension embeds a subsystem with unchanged coefficient and energy.
-/

noncomputable section

namespace Kirchhoff.Modal

open Set

variable {ι κ : Type*} {e : ι → ℝ}

theorem reflect_involution (he : ∀ i, e i ^ 2 = 1) (z : State ι) :
    reflectPairs e (reflectPairs e z) = z := by
  ext i <;> simp [reflectPairs, ← mul_assoc, ← sq, he]

theorem reflect_mul (a b : ι → ℝ) (z : State ι) :
    reflectPairs (a * b) z = reflectPairs a (reflectPairs b z) := by
  ext i <;> simp [reflectPairs, mul_assoc]

theorem reflect_commute (a b : ι → ℝ) (z : State ι) :
    reflectPairs a (reflectPairs b z) = reflectPairs b (reflectPairs a z) := by
  rw [← reflect_mul, ← reflect_mul, mul_comm]

section Signs

variable [Fintype ι] {β : ℝ} {h : ι → ℝ} {z : State ι} {p : ℝ}

theorem flow_reflect (he : ∀ i, e i ^ 2 = 1) (β : ℝ) (h : ι → ℝ) (z : State ι) (t : ℝ) :
    flow β h (reflectPairs e z) t = reflectPairs e (flow β h z t) :=
  congrFun (flow_unique (u := fun r => reflectPairs e (flow β h z r)) (by simp)
    (fun r => reflect_solution he (hasDerivAt_flow β h z r))).symm t

theorem signed_translate (he : ∀ i, e i ^ 2 = 1) (hp : flow β h z p = reflectPairs e z)
    (t : ℝ) : flow β h z (t + p) = reflectPairs e (flow β h z t) := by
  rw [add_comm, flow_add, hp, flow_reflect he]

theorem periodic_of_signed (he : ∀ i, e i ^ 2 = 1) (hp : flow β h z p = reflectPairs e z) :
    Function.Periodic (flow β h z) (2 * p) := by
  intro t
  rw [two_mul, ← add_assoc, signed_translate he hp, signed_translate he hp,
    reflect_involution he]

theorem periodic_of_return (hp : flow β h z p = z) :
    Function.Periodic (flow β h z) p := by
  intro t
  rw [add_comm, flow_add, hp]

theorem field_dilate (β a : ℝ) (h : ι → ℝ) (z : State ι) :
    field β (a • h) z = a • field β h z := by
  ext i <;> simp [field, mul_assoc]

theorem flow_dilate (β a : ℝ) (h : ι → ℝ) (z : State ι) (t : ℝ) :
    flow β (a • h) z t = flow β h z (a * t) := by
  refine congrFun (flow_unique (u := fun r => flow β h z (a * r)) (by simp) ?_).symm t
  intro r
  rw [field_dilate]
  simpa only [mul_one, Function.comp_def] using
    (hasDerivAt_flow β h z (a * r)).scomp r ((hasDerivAt_id' r).const_mul a)

theorem periodic_dilate {a : ℝ} (ha : a ≠ 0) (hp : Function.Periodic (flow β h z) p) :
    Function.Periodic (flow β (a • h) z) (p / a) := by
  intro t
  rw [flow_dilate, flow_dilate, mul_add, mul_div_cancel₀ _ ha, hp]

theorem signed_dilate_phase {a : ℝ} (ha : a ≠ 0) (he : ∀ i, e i ^ 2 = 1)
    (hp : flow β h z p = reflectPairs e z) (s : ℝ) :
    flow β (a • h) (flow β h z s) (p / a) = reflectPairs e (flow β h z s) := by
  rw [flow_dilate, mul_div_cancel₀ _ ha, ← flow_add, signed_translate he hp]

end Signs

section Extension

variable (j : ι ↪ κ)

/-- Embeddings preserve the physical phase coordinates on their image. -/
def liftState (z : State ι) : State κ :=
  (Function.extend j z.1 0, Function.extend j z.2 0)

@[simp] theorem liftState_fst (z : State ι) (i : ι) :
    (liftState j z).1 (j i) = z.1 i :=
  j.injective.extend_apply z.1 0 i

@[simp] theorem liftState_snd (z : State ι) (i : ι) :
    (liftState j z).2 (j i) = z.2 i :=
  j.injective.extend_apply z.2 0 i

theorem liftState_fst_zero (z : State ι) {k : κ} (hk : k ∉ range j) :
    (liftState j z).1 k = 0 :=
  Function.extend_apply' (f := j) z.1 0 k hk

theorem liftState_snd_zero (z : State ι) {k : κ} (hk : k ∉ range j) :
    (liftState j z).2 k = 0 :=
  Function.extend_apply' (f := j) z.2 0 k hk

theorem liftState_injective : Function.Injective (liftState j) := by
  intro x y hxy
  ext i
  · simpa using congrArg (fun u => u.1 (j i)) hxy
  · simpa using congrArg (fun u => u.2 (j i)) hxy

/-- Extend a sign convention arbitrarily to absent modes. -/
theorem liftState_reflect (d : κ → ℝ) (z : State ι) :
    liftState j (reflectPairs (d ∘ j) z) = reflectPairs d (liftState j z) := by
  ext k
  · by_cases hk : k ∈ range j
    · obtain ⟨i,rfl⟩ := hk
      rw [liftState_fst]
      simp [reflectPairs]
    · rw [liftState_fst_zero _ _ hk]
      simp [reflectPairs, liftState_fst_zero _ _ hk]
  · by_cases hk : k ∈ range j
    · obtain ⟨i,rfl⟩ := hk
      rw [liftState_snd]
      simp [reflectPairs]
    · rw [liftState_snd_zero _ _ hk]
      simp [reflectPairs, liftState_snd_zero _ _ hk]

variable [Fintype ι] [Fintype κ] {β : ℝ} {h : ι → ℝ} {z : State ι} {p : ℝ}

theorem liftState_xsq (z : State ι) :
    (∑ k, (liftState j z).1 k ^ 2) = ∑ i, z.1 i ^ 2 := by
  symm
  exact Fintype.sum_of_injective j j.injective _ _
    (fun k hk => by rw [liftState_fst_zero _ _ hk]; norm_num)
    (fun i => by rw [liftState_fst])

theorem liftState_vsq (z : State ι) :
    (∑ k, (liftState j z).2 k ^ 2) = ∑ i, z.2 i ^ 2 := by
  symm
  exact Fintype.sum_of_injective j j.injective _ _
    (fun k hk => by rw [liftState_snd_zero _ _ hk]; norm_num)
    (fun i => by rw [liftState_snd])

@[simp] theorem coeff_liftState (β : ℝ) (z : State ι) :
    coeff β (liftState j z) = coeff β z := by
  simp only [coeff, liftState_xsq]

@[simp] theorem energy_liftState (β : ℝ) (z : State ι) :
    energy β (liftState j z) = energy β z := by
  simp only [energy, liftState_xsq, liftState_vsq]

variable {H : κ → ℝ}

/-- Extra frequencies in the ambient system are unrestricted. -/
theorem flow_lift (hh : ∀ i, H (j i) = h i) (β : ℝ) (z : State ι) (t : ℝ) :
    flow β H (liftState j z) t = liftState j (flow β h z t) := by
  refine congrFun (flow_unique (u := fun r => liftState j (flow β h z r)) (by simp) ?_).symm t
  intro r
  obtain ⟨hx,hv⟩ := hasDerivAt_field_iff.mp (hasDerivAt_flow β h z r)
  apply hasDerivAt_field_iff.mpr
  constructor <;> intro k <;> by_cases hk : k ∈ range j
  · obtain ⟨i,rfl⟩ := hk
    simpa only [liftState_fst, liftState_snd, hh] using hx i
  · simp only [liftState_fst_zero _ _ hk, liftState_snd_zero _ _ hk, mul_zero]
    exact hasDerivAt_const r 0
  · obtain ⟨i,rfl⟩ := hk
    simpa only [liftState_fst, liftState_snd, hh, coeff_liftState] using hv i
  · simp only [liftState_fst_zero _ _ hk, liftState_snd_zero _ _ hk, mul_zero]
    exact hasDerivAt_const r 0

theorem periodic_lift (hh : ∀ i, H (j i) = h i) (hp : Function.Periodic (flow β h z) p) :
    Function.Periodic (flow β H (liftState j z)) p := by
  intro t
  rw [flow_lift j hh, flow_lift j hh, hp]

end Extension

end Kirchhoff.Modal
