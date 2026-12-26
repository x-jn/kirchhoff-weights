module

public import Kirchhoff.PDE.Topology
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# The normalized Dirichlet transform with a zero slot

The Dirichlet basis is indexed from one. The spectral measure on all
natural numbers used in the damping construction includes a dummy slot.
This map is an isometry onto the closed subspace with that slot zero.
-/

noncomputable section
open MeasureTheory Kirchhoff
open scoped lp

namespace Damping.Friction

abbrev StringSpace := Kirchhoff.Dirichlet.H

/-- Slot zero represents no Dirichlet eigenvector. -/
def slots (x : StringSpace) : ℕ → ℝ
  | 0 => 0
  | n+1 => sineBasis.repr x n

theorem slots_sum (x : StringSpace) : HasSum (fun n => slots x n ^ 2) (‖x‖^2) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, slots, zero_pow (by decide : 2 ≠ 0),
    sub_zero]
  exact Dirichlet.hasSum_repr_sq sineBasis x

def slotsLp (x : StringSpace) : ℓ²(ℕ, ℝ) :=
  ⟨slots x, by apply memℓp_gen; simpa using (slots_sum x).summable⟩

theorem slotsLp_norm (x : StringSpace) : ‖slotsLp x‖ = ‖x‖ := by
  have hs : ‖slotsLp x‖^2 = ∑' n, slots x n ^ 2 := by
    simpa [slotsLp] using lp.norm_rpow_eq_tsum (by norm_num) (slotsLp x)
  rw [(slots_sum x).tsum_eq] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

/-- The coefficient map on the actual real string space. -/
def sineCoord : StringSpace →ₗᵢ[ℝ] ℓ²(ℕ, ℝ) where
  toFun := slotsLp
  map_add' x y := by
    apply lp.ext
    funext n
    change slots (x + y) n = slots x n + slots y n
    cases n with
    | zero => simp only [slots, zero_add]
    | succ n => simp only [slots, map_add, FunLike.coe_add, Pi.add_apply]
  map_smul' c x := by
    apply lp.ext
    funext n
    change slots (c • x) n = c * slots x n
    cases n with
    | zero => simp only [slots, mul_zero]
    | succ n => simp only [slots, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  norm_map' := slotsLp_norm

@[simp] theorem sineCoord_zero (x : StringSpace) : sineCoord x 0 = 0 := rfl

theorem sineCoord_succ (x : StringSpace) (n : ℕ) :
    sineCoord x (n+1) = sineBasis.repr x n := rfl

theorem sineCoord_integral {f : ℝ → ℝ} (h : MemLp f 2 stringMeasure) (n : ℕ) :
    sineCoord (h.toLp f) (n+1) = Kirchhoff.coeff f n :=
  sineBasis_repr_toLp h n

theorem exists_sineCoord {a : ℕ → ℝ} (h₀ : a 0 = 0)
    (h : Summable (fun n => a n ^ 2)) :
    ∃ x : StringSpace, ⇑(sineCoord x) = a := by
  obtain ⟨x, hx⟩ := Dirichlet.repr_onto sineBasis (a := fun n => a (n+1))
    ((summable_nat_add_iff 1).mpr h)
  refine ⟨x, ?_⟩
  funext n
  cases n with
  | zero => exact h₀.symm
  | succ n => exact hx n

theorem sineCoord_range (a : ℓ²(ℕ, ℝ)) :
    a ∈ Set.range sineCoord ↔ a 0 = 0 := by
  refine ⟨?_, fun ha => ?_⟩
  · rintro ⟨x, rfl⟩
    exact sineCoord_zero x
  · have hs : Summable (fun n => a n ^ 2) := by
      simpa using (lp.hasSum_norm (by norm_num) a).summable
    obtain ⟨x, hx⟩ := exists_sineCoord ha hs
    exact ⟨x, lp.ext hx⟩

/-- The nonnegative power domain of a coefficient vector, measured with
the genuine Dirichlet operator on real L²(0,π). -/
theorem power_domain_iff (x : StringSpace) (q : ℝ) :
    (∃ y, Dirichlet.Power q x y) ↔
      Summable (fun n : ℕ => (n : ℝ)^(4*q) * sineCoord x n ^ 2) := by
  have shift : (fun n : ℕ => ((n+1 : ℕ) : ℝ)^(4*q) * sineCoord x (n+1) ^ 2) =
      (fun n => (Kirchhoff.freq n ^ (2*q) * sineBasis.repr x n)^2) := by
    funext n
    rw [mul_pow, sineCoord_succ, ← Real.rpow_mul_natCast (Kirchhoff.freq_pos n).le]
    rw [show ((n+1 : ℕ) : ℝ) = Kirchhoff.freq n by simp [Kirchhoff.freq]]
    congr 2
    push_cast
    ring
  rw [← summable_nat_add_iff 1, shift]
  constructor
  · rintro ⟨y, hy⟩
    change ∀ n, sineBasis.repr y n = Kirchhoff.freq n ^ (2*q) * sineBasis.repr x n at hy
    simp_rw [← hy]
    exact (Dirichlet.hasSum_repr_sq sineBasis y).summable
  · exact Dirichlet.repr_onto sineBasis

end Damping.Friction
