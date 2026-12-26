module

public import Weights.ClusterStability
public import Weights.ClusterPackets

@[expose] public section

/-!
# Input distances for two central paths

The moment involving the squares of the frequency weights is computed
from the two initial packets. It absorbs the frequency weight multiplying
the sup norm of the difference of their corrections. There is no inverse
power of the diameter or of the amplitude of any packet.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (Control feedback factor factor_nonneg)

variable {ι : Type*} {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]

def initialSize (z y : ι → Pair) (κ : ι → ℝ) (j : ι) :=
  ‖z j‖ + ‖y j‖ + 2 * κ j

def initialGap (z y : ι → Pair) (h g : Curves Ω) (j : ι) :=
  ‖z j - y j‖ + ‖h j - g j‖

theorem initialGap_nonneg (z y : ι → Pair) (h g : Curves Ω) (j : ι) :
    0 ≤ initialGap z y h g j := by unfold initialGap; positivity

theorem initialSize_bound {z y : ι → Pair} {h g : Curves Ω} {κ : ι → ℝ} {j : ι}
    (hh : ‖h j‖ ≤ κ j) (hg : ‖g j‖ ≤ κ j) (q : Ω j) :
    ‖assemble z h j q‖ + ‖assemble y g j q‖ ≤ initialSize z y κ j := by
  rw [assemble_apply,assemble_apply,initialSize]
  linarith [norm_add_le (z j) (h j q), norm_add_le (y j) (g j q),
    (h j).norm_coe_le_norm q, (g j).norm_coe_le_norm q]

theorem initialGap_bound (z y : ι → Pair) (h g : Curves Ω) (j : ι) (q : Ω j) :
    ‖assemble z h j q - assemble y g j q‖ ≤ initialGap z y h g j := by
  rw [assemble_apply,assemble_apply,show z j + h j q - (y j + g j q) =
    (z j - y j) + (h j q - g j q) by abel]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((h j - g j).norm_coe_le_norm q))

variable [Fintype ι] {M : ℝ} {L P U : ι → ℝ}

/-- The central distance and the unweighted sum of packet discrepancies. -/
def pathGap (L κ : ι → ℝ) (z y : ι → Pair) (h g : Curves Ω) :=
  (∑ j, L j * (‖z j‖ + ‖y j‖ + κ j) * ‖z j - y j‖) + ∑ j, ‖h j - g j‖

theorem pathGap_nonneg (hL : ∀ j, 1 ≤ L j) {κ : ι → ℝ} (hκ : ∀ j, 0 ≤ κ j)
    (z y : ι → Pair) (h g : Curves Ω) :
    0 ≤ pathGap L κ z y h g := by
  refine add_nonneg (sum_nonneg ?_) (sum_nonneg fun _ _ => norm_nonneg _)
  intro j _
  have hl := zero_le_one.trans (hL j)
  have hk := hκ j
  positivity

theorem single_moment (hm : (∑ j, L j ^ 2 * P j ^ 2) ≤ M) (j : ι) :
    L j * P j ≤ M + 1 := by
  have h := (single_le_sum (f := fun i => L i ^ 2 * P i ^ 2)
    (fun _ _ => by positivity) (mem_univ j)).trans hm
  linarith [sq_nonneg (L j * P j - 1/2)]

theorem distance_bound {κ : ι → ℝ} (z y : ι → Pair) (h g : Curves Ω)
    (hL : ∀ j, 1 ≤ L j) (hκ : ∀ j, 0 ≤ κ j) (hM : 0 ≤ M)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M) :
    (∑ j, L j * initialSize z y κ j * initialGap z y h g j) ≤
    (M+2) * pathGap L κ z y h g := by
  unfold pathGap
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro j _
  rw [initialGap,mul_add]
  have hl := zero_le_one.trans (hL j)
  have hk := hκ j
  have ht : L j * initialSize z y κ j ≤ (M+2) * L j * (‖z j‖ + ‖y j‖ + κ j) := by
    rw [mul_assoc (M+2)]
    refine le_trans (b := 2 * (L j * (‖z j‖ + ‖y j‖ + κ j))) ?_
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [mul_left_comm (2 : ℝ) (L j)]
    refine mul_le_mul_of_nonneg_left ?_ hl
    unfold initialSize
    linarith [norm_nonneg (z j),norm_nonneg (y j)]
  rw [← mul_assoc (M+2) _ ‖z j-y j‖, ← mul_assoc (M+2) (L j)]
  exact add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((single_moment hm j).trans (by linarith)) (norm_nonneg _))

theorem weight_dominates (hL : ∀ j, 1 ≤ L j) (hP : ∀ j, 0 ≤ P j) (hU : ∀ j, 0 ≤ U j) :
    (∑ j, P j * U j) ≤ ∑ j, L j * P j * U j :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (hP j) (hL j)) (hU j)

theorem weight_moment (hL : ∀ j, 1 ≤ L j) (P : ι → ℝ) :
    (∑ j, L j * P j ^ 2) ≤ ∑ j, L j ^ 2 * P j ^ 2 := by
  refine sum_le_sum ?_
  intro j _
  exact mul_le_mul_of_nonneg_right (by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans (hL j)) (hL j)) (sq_nonneg _)

variable [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)}
  {H β T r : ℝ} {p : Curves Ω}

/-- L is one on active labels and the frequency scale on the passive labels. -/
structure ParameterScale (ν : ∀ j, Measure (Ω j)) (H r : ℝ)
    (p : Curves Ω) (L : ι → ℝ) : Prop where
  one : ∀ j, 1 ≤ L j
  scale : 0 ≤ r
  freq : ∀ j, ∀ᵐ q ∂ν j, |(p j q).1| ≤ H*L j
  damp : ∀ j, ∀ᵐ q ∂ν j, 0 ≤ (p j q).2 ∧ (p j q).2 ≤ 2*r*L j

omit [Fintype ι] [∀ j, OpensMeasurableSpace (Ω j)] in
theorem ParameterScale.envelopes (b : ParameterScale ν H r p L)
    {κ : ι → ℝ} (z y : ι → Pair) {h g : Curves Ω}
    (hh : ∀ j, ‖h j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j) :
    Envelopes ν p (assemble z h) (assemble y g) (fun j => H*L j)
      (initialSize z y κ) (initialGap z y h g) := by
  intro j
  filter_upwards [b.freq j,b.damp j] with q hq hd
  exact ⟨hd.1,hq,initialSize_bound (hh j) (hg j) q,initialGap_bound _ _ _ _ _ _⟩

end Kirchhoff.Weights.Cluster
