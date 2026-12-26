module

public import Damping.UniquenessArcBounds
public import Damping.SpectralPrefix

@[expose] public section

/-!
# A radius choice uniform over finite horizons

Only the central modes are known to obey the passive bound. The
finite-time Lipschitz estimate for the full parameter response costs
a constant depending on a single label, the energy and the common
upper bound for physical time. We can therefore choose every radius
before extracting any finite solution.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cluster Damping.Clusters Damping.Clusters.Narrow MeasureTheory Set
open scoped NNReal

variable {ι : Type*} {β T B E : ℝ} {γ : ℝ → ℝ} {c r b : ι → ℝ}

def lip (β E B : ℝ) (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  responseLip (‖spectralParam β γ x‖ + 2) (coefficientBound β E) B (1 + 2*E)

def NarrowEnough (β E B : ℝ) (γ : ℝ → ℝ) (c r b : ι → ℝ) : Prop :=
  ∀ i, lip β E B γ (c i) * Cluster.radius (r i) ≤ b i

theorem radii (β E B : ℝ) (γ : ℝ → ℝ) (c : ι → ℝ) (hb : ∀ i, 0 < b i) :
    ∃ r, NarrowEnough β E B γ c r b := by
  refine ⟨fun i => 2 * lip β E B γ (c i) / b i, fun i => ?_⟩
  let x := 2 * lip β E B γ (c i) / b i
  have h : x ≤ Real.exp (x^2) := by
    linarith [sq_nonneg (x - 1/2), Real.add_one_le_exp (x^2)]
  unfold Cluster.radius
  rw [Real.exp_neg,← mul_assoc,mul_inv_le_iff₀ (Real.exp_pos _),mul_comm (b i) _,
    mul_comm _ (2:ℝ)]
  exact (div_le_iff₀ (hb i)).mp h

variable {I : Finset ι}
  {ν : ∀ i : I, Measure (Band (spectralParam β γ (c i.val)) (r i.val))}
  [∀ i, IsProbabilityMeasure (ν i)]
  {W : ℝ → partialCurves β γ c r I}

theorem NarrowEnough.bound (h : NarrowEnough β E B γ c r b)
    (hβ : 0 ≤ β) (hT : 0 ≤ T) (hB : T ≤ B)
    (hw : OnArc ν β (phase (centres β γ c I) (fun i => r i.val) 1) W (Icc 0 T))
    (hp : dissipative ν (phase (centres β γ c I) (fun i => r i.val) 1))
    (he : energy ν β 0 (W 0) ≤ E) (i : I) {z : Pair} (hz : ∀ q, W 0 i q = z)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hc : ‖W t i (origin β γ c r i.val)‖ ≤ b i.val) :
    ‖W t i‖ ≤ 2 * b i.val := by
  have hb := (norm_nonneg _).trans hc
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro q
  let u : ↥(Icc 0 B) := ⟨t,ht.1,ht.2.trans hB⟩
  let v := origin β γ c r i.val
  have hw' := (finite_response hβ hT hB hw hp he i hz).1.dist_le_mul (u,q) (u,v)
  simp only [u,projIcc_of_mem _ ht,Prod.dist_eq,dist_self,max_eq_right (norm_nonneg _),
    Subtype.dist_eq,dist_eq_norm] at hw'
  have hh : ‖W t i q - W t i v‖ ≤ b i.val := hw'.trans
    ((mul_le_mul_of_nonneg_left (mem_interval_iff.mp q.property)
      (show 0 ≤ lip β E B γ (c i.val) from NNReal.coe_nonneg _)).trans (h i.val))
  rw [two_mul]
  exact (norm_le_norm_sub_add _ (W t i v)).trans (add_le_add hh hc)

end Kirchhoff.Weights.Phase.Atomic
