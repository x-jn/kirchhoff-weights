module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two-parameter damped generator

The spectral parameter is (ω, 2 √β γ(ω)), the path parameter is
(D, D c(D z)) and the physical time unit r is 1/λ_j. This form
makes the mixed difference in frequency and path explicit.
-/

noncomputable section
namespace Damping.Clusters

abbrev Plane := ℝ × ℝ
abbrev EndPlane := Plane →L[ℝ] Plane

/-- Full damped generator in the unit-interval parametrization of an arc. -/
def generator (r : ℝ) (p h : Plane) : EndPlane :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let V := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((r * p.1 * h.1) • V).prod
    ((-(r * p.1 * h.2)) • X + (-(r * p.2 * h.1)) • V)

theorem generator_apply (r : ℝ) (p h z : Plane) :
    generator r p h z =
      (r * p.1 * h.1 * z.2, -(r * p.1 * h.2) * z.1 + -(r * p.2 * h.1) * z.2) := rfl

theorem generator_damped (r ω d D c x v : ℝ) :
    generator r (ω, 2 * d) (D, D * c) (x,v) =
      (r * D * (ω * v), r * D * (-ω * c * x - 2 * d * v)) := by
  rw [generator_apply]
  apply Prod.ext <;> simp only <;> ring

theorem generator_sub_left (r : ℝ) (p q h : Plane) :
    generator r p h - generator r q h = generator r (p-q) h := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [FunLike.coe_sub, Pi.sub_apply, generator_apply, Prod.fst_sub, Prod.snd_sub]
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

theorem generator_sub_right (r : ℝ) (p h k : Plane) :
    generator r p h - generator r p k = generator r p (h-k) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [FunLike.coe_sub, Pi.sub_apply, generator_apply, Prod.fst_sub, Prod.snd_sub]
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

theorem generator_mixed (r : ℝ) (p q h k : Plane) :
    generator r p h - generator r q h - (generator r p k - generator r q k) =
      generator r (p-q) (h-k) := by
  rw [generator_sub_left, generator_sub_left, generator_sub_right]

theorem generator_norm {r : ℝ} (hr : 0 ≤ r) (p h : Plane) :
    ‖generator r p h‖ ≤ 2 * r * ‖p‖ * ‖h‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have rr : ‖r‖ ≤ r := by rw [Real.norm_eq_abs, abs_of_nonneg hr]
  have first := norm_mul_le_of_le (norm_mul_le_of_le
    (norm_mul_le_of_le rr (norm_fst_le p)) (norm_fst_le h)) (norm_snd_le z)
  have left := norm_mul_le_of_le (norm_mul_le_of_le
    (norm_mul_le_of_le rr (norm_fst_le p)) (norm_snd_le h)) (norm_fst_le z)
  have right := norm_mul_le_of_le (norm_mul_le_of_le
    (norm_mul_le_of_le rr (norm_snd_le p)) (norm_fst_le h)) (norm_snd_le z)
  rw [generator_apply, Prod.norm_mk]
  refine max_le ?_ ?_
  · exact first.trans (by
      have h0 : 0 ≤ r * ‖p‖ * ‖h‖ * ‖z‖ := by positivity
      linarith)
  · rw [neg_mul, neg_mul]
    simp only [← neg_add, norm_neg]
    exact (norm_add_le_of_le left right).trans_eq (by ring)

theorem generator_bound {r K A : ℝ} (hr : 0 ≤ r) {p h : Plane}
    (hp : ‖p‖ ≤ K) (hh : ‖h‖ ≤ A) :
    ‖generator r p h‖ ≤ 2 * r * K * A := by
  have hk := (norm_nonneg _).trans hp
  exact (generator_norm hr p h).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hp (by positivity)) hh (norm_nonneg _) (by positivity))

theorem generator_mixed_bound {r a d : ℝ} (hr : 0 ≤ r) {p q h k : Plane}
    (hp : ‖p-q‖ ≤ a) (hh : ‖h-k‖ ≤ d) :
    ‖generator r p h - generator r q h - (generator r p k - generator r q k)‖ ≤
      2 * r * a * d := by
  rw [generator_mixed]
  exact generator_bound hr hp hh

/-- Two arcs may have different durations. Here c and c' are evaluated at the
same fraction of each arc, hence at different rescaled times in general. -/
theorem phase_change {D D' c c' M e : ℝ} (hm : 1 ≤ M)
    (hD : |D| ≤ M) (hc' : |c'| ≤ M)
    (hD' : |D - D'| ≤ e) (hc : |c-c'| ≤ e) :
    ‖((D, D*c) : Plane) - (D', D'*c')‖ ≤ 2 * M * e := by
  have he := (abs_nonneg _).trans hD'
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  apply max_le
  · exact hD'.trans (by nlinarith)
  · rw [show D*c - D'*c' = D*(c-c') + (D-D')*c' by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul hD hc (abs_nonneg _) (by linarith))
      (mul_le_mul hD' hc' (abs_nonneg _) he)).trans_eq (by ring)

/-- Uniformly small variation of both coordinates of the spectral parameter. -/
theorem spectral_change {ω ω' γ γ' β b : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hw : |ω-ω'| ≤ b) (hg : |γ-γ'| ≤ b) :
    ‖((ω, 2 * β * γ) : Plane) - (ω', 2 * β * γ')‖ ≤ 2 * b := by
  have hb := (abs_nonneg _).trans hw
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  refine max_le (by linarith) ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*β)]
  exact mul_le_mul (by linarith) hg (abs_nonneg _) (by norm_num)

end Damping.Clusters
