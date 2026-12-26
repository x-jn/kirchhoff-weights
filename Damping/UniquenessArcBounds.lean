module

public import Damping.UniquenessResponse

@[expose] public section

/-!
# Compactness constants from the finite energy

The initial packets are constant on their parameter balls. A bound for
their common values follows from probability normalization. Thereafter
one only uses the energy bound for the scalar coefficient.
-/

noncomputable section
namespace Damping.Clusters

open MeasureTheory Set Kirchhoff.Weights Kirchhoff.Weights.Cluster

variable {ι : Type*} [Fintype ι] {β E B T : ℝ}
  {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ i, Measure (Band (σ i) (r i))} [∀ i, IsProbabilityMeasure (ν i)]

theorem constant_label_bound {g : Packets σ r} {z : Pair} {i : ι}
    (hβ : 0 ≤ β) (he : energy ν β 0 g ≤ E) (hz : ∀ q, g i q = z) :
    ‖z‖ ≤ 1 + 2*E := by
  have hx : z.1 ^ 2 ≤ strain ν 0 g := by
    have hm : moment (ν i) 0 (first (g i)) = z.1 ^ 2 := by
      rw [moment_integral]
      change (∫ q, (0 + (g i q).1)^2 ∂ν i) = _
      simp [hz]
    rw [← hm]
    exact Finset.single_le_sum (f := fun j => moment (ν j) 0 (first (g j)))
      (fun _ _ => moment_nonneg _ _ _) (Finset.mem_univ i)
  have hv : z.2 ^ 2 ≤ kinetic ν 0 g := by
    have hm : moment (ν i) 0 (second (g i)) = z.2 ^ 2 := by
      rw [moment_integral]
      change (∫ q, (0 + (g i q).2)^2 ∂ν i) = _
      simp [hz]
    rw [← hm]
    exact Finset.single_le_sum (f := fun j => moment (ν j) 0 (second (g j)))
      (fun _ _ => moment_nonneg _ _ _) (Finset.mem_univ i)
  have hE := (energy_nonneg ν hβ g).trans he
  have hc := (abs_le.mp (coefficient_of_energy ν hβ he)).2
  rw [coefficient] at hc
  rw [energy,potential] at he
  have hp := mul_nonneg hβ (Cluster.strain_nonneg ν 0 g)
  have hv' : z.2 ^ 2 ≤ E := by linarith [sq_nonneg (strain ν 0 g)]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  constructor
  · constructor <;> linarith [sq_nonneg (z.1 - 1),sq_nonneg (z.1 + 1)]
  constructor <;> linarith [sq_nonneg (z.2 - 1),sq_nonneg (z.2 + 1)]

def coefficientBound (β E : ℝ) := 2 * (1 + (β + (1 + 2*E)))

private theorem finite_response_deriv {W : ℝ → Packets σ r}
    (hW : OnArc ν β (phase σ r 1) W (Icc 0 T))
    (i : ι) (q : Band (σ i) (r i)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => W u i q)
      (Cluster.generator (1,coefficient ν β (W t)) q.val (W t i q)) (Icc 0 T) t := by
  rw [Cluster.generator_apply,generator_apply]
  apply (hW.pointwise ht i q).congr_deriv
  apply Prod.ext <;> simp [phase]
  ring

theorem finite_response {W : ℝ → Packets σ r}
    (hβ : 0 ≤ β) (hₜ : 0 ≤ T) (hT : T ≤ B)
    (hW : OnArc ν β (phase σ r 1) W (Icc 0 T))
    (hp : dissipative ν (phase σ r 1)) (he : energy ν β 0 (W 0) ≤ E)
    (i : ι) {z : Pair} (hz : ∀ q, W 0 i q = z) :
    let Λ := ‖σ i‖ + 2
    let a := coefficientBound β E
    let P := 1 + 2*E
    let Y := fun t => W (projIcc 0 T hₜ t) i
    LipschitzWith (responseLip Λ a B P)
      (fun p : ↥(Icc 0 B) × Band (σ i) (r i) => Y p.1.val p.2) ∧
    ∀ t, ∀ q, ‖Y t q‖ ≤ responseRadius Λ a B P := by
  let Λ := ‖σ i‖ + 2
  let a := coefficientBound β E
  let X := fun t => W t i
  let A := fun t => Cluster.generator (1,coefficient ν β (W t))
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  have hE := (energy_nonneg ν hβ (W 0)).trans he
  have ha : 0 ≤ a := by unfold a coefficientBound; positivity
  have hQ (q : Band (σ i) (r i)) : ‖q.val‖ ≤ Λ := by
    have h := (mem_interval_iff.mp q.property).trans (radius_le_two _)
    unfold Λ
    linarith [norm_le_norm_sub_add q.val (σ i)]
  have hA (t : ℝ) (ht : t ∈ Icc 0 T) : ‖A t‖ ≤ a := by
    have hc := coefficient_of_energy ν hβ ((hW.energy_le hp ht).trans he)
    refine (Cluster.generator_bound (1,coefficient ν β (W t))).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
    exact max_le (le_add_of_nonneg_right (by positivity)) (hc.trans (le_add_of_nonneg_left zero_le_one))
  have hX (q : Band (σ i) (r i)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun u => X u q) (A t q.val (X t q)) (Icc 0 T) t := by
    exact finite_response_deriv hW i q t ht
  have hP := constant_label_bound (i := i) (z := z) hβ he hz
  exact ⟨response_lipschitz (X := X) (A := A) hΛ ha hₜ hT hQ hA hP hz hX,
    fun t q => (response_bounds (X := X) (A := A) hΛ ha hT hQ hA hP hz hX).1 _
      (projIcc 0 T hₜ t).property q⟩

end Damping.Clusters
