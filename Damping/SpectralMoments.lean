module

public import Damping.SpectralFamily
public import Damping.SpectralCurve
public import Weights.ClusterEnergy

@[expose] public section

/-!
# Exact moments of reconstructed spectral profiles

The finite reconstruction uses the cluster law of each carrier. The
same moment identities hold as convergent sums on the infinite family.
-/

noncomputable section
namespace Damping.Clusters.Windows
open MeasureTheory Set Kirchhoff.Weights Kirchhoff.Weights.Cluster

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} (S : Windows ι U ω)
  {Ω : ι → Type*} [∀ i, TopologicalSpace (Ω i)]
  (κ : ∀ i, C(↥(S.cell i), Ω i))

/-- Reading the scalar component along its physical parameter curve. -/
def readProfile (f : ∀ i, C(Ω i, ℝ)) : S.Profile := fun i => (f i).comp (κ i)

theorem readProfile_apply (f : ∀ i, C(Ω i, ℝ)) (i : ι) (z : ↥(S.cell i)) :
    S.readProfile κ f i z = f i (κ i z) := rfl

variable [∀ i, CompactSpace (Ω i)]

def position (z : ι → Pair) (h : Curves Ω) : S.Profile :=
  S.readProfile κ fun i => ContinuousMap.const _ (z i).1 + first (h i)

def velocity (z : ι → Pair) (h : Curves Ω) : S.Profile :=
  S.readProfile κ fun i => ContinuousMap.const _ (z i).2 + second (h i)

theorem position_apply (z : ι → Pair) (h : Curves Ω) (i : ι) (t : ↥(S.cell i)) :
    S.position κ z h i t = (z i).1 + (h i (κ i t)).1 := rfl

theorem velocity_apply (z : ι → Pair) (h : Curves Ω) (i : ι) (t : ↥(S.cell i)) :
    S.velocity κ z h i t = (z i).2 + (h i (κ i t)).2 := rfl

theorem position_bound (z : ι → Pair) (h : Curves Ω) (i : ι) :
    ‖S.position κ z h i‖ ≤ ‖z i‖ + ‖h i‖ := by
  refine (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (fun t => ?_)
  rw [position_apply]
  exact (norm_add_le _ _).trans (add_le_add (norm_fst_le _)
    ((norm_fst_le _).trans ((h i).norm_coe_le_norm _)))

theorem velocity_bound (z : ι → Pair) (h : Curves Ω) (i : ι) :
    ‖S.velocity κ z h i‖ ≤ ‖z i‖ + ‖h i‖ := by
  refine (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (fun t => ?_)
  rw [velocity_apply]
  exact (norm_add_le _ _).trans (add_le_add (norm_snd_le _)
    ((norm_snd_le _).trans ((h i).norm_coe_le_norm _)))

variable [∀ i, MeasurableSpace (Ω i)] [∀ i, BorelSpace (Ω i)]

def law (i : ι) : Measure (Ω i) :=
  curveMeasure U ω (S.g i) (S.ordered i) (κ i)

instance law_probability (i : ι) : IsProbabilityMeasure (S.law κ i) :=
  curveMeasure_probability U ω S.meas (S.g i) (S.ordered i) (κ i) (S.unit i)

theorem position_sq (z : ι → Pair) (h : Curves Ω) (i : ι) :
    ‖S.piece (S.position κ z h) i‖^2 = moment (S.law κ i) (z i).1 (first (h i)) := by
  rw [moment_integral]
  exact curveCLM_norm_sq U ω S.meas (S.g i) (S.ordered i) (κ i)
    (ContinuousMap.const _ (z i).1 + first (h i))

theorem velocity_sq (z : ι → Pair) (h : Curves Ω) (i : ι) :
    ‖S.piece (S.velocity κ z h) i‖^2 = moment (S.law κ i) (z i).2 (second (h i)) := by
  rw [moment_integral]
  exact curveCLM_norm_sq U ω S.meas (S.g i) (S.ordered i) (κ i)
    (ContinuousMap.const _ (z i).2 + second (h i))

theorem position_hasSum (z : ι → Pair) (h : Curves Ω)
    (hs : Summable (S.piece (S.position κ z h))) :
    HasSum (fun i => moment (S.law κ i) (z i).1 (first (h i)))
      (‖S.total (S.position κ z h)‖^2) :=
  (S.total_sq hs).congr_fun fun i => (S.position_sq κ z h i).symm

theorem velocity_hasSum (z : ι → Pair) (h : Curves Ω)
    (hs : Summable (S.piece (S.velocity κ z h))) :
    HasSum (fun i => moment (S.law κ i) (z i).2 (second (h i)))
      (‖S.total (S.velocity κ z h)‖^2) :=
  (S.total_sq hs).congr_fun fun i => (S.velocity_sq κ z h i).symm

variable [Fintype ι]

theorem position_strain (z : ι → Pair) (h : Curves Ω) :
    ‖S.total (S.position κ z h)‖^2 = strain (S.law κ) z h := by
  rw [← (S.position_hasSum κ z h ((hasSum_fintype _).summable)).tsum_eq, tsum_fintype, strain]

theorem velocity_kinetic (z : ι → Pair) (h : Curves Ω) :
    ‖S.total (S.velocity κ z h)‖^2 = kinetic (S.law κ) z h := by
  rw [← (S.velocity_hasSum κ z h ((hasSum_fintype _).summable)).tsum_eq, tsum_fintype, kinetic]

theorem total_energy (β : ℝ) (z : ι → Pair) (h : Curves Ω) :
    ‖S.total (S.velocity κ z h)‖^2 + potential β (‖S.total (S.position κ z h)‖^2) =
      energy (S.law κ) β z h := by
  rw [velocity_kinetic, position_strain, energy]

end Damping.Clusters.Windows
