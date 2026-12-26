module

public import Unified.PacketSampleBudget
public import Weights.ClusterExternal

@[expose] public section

/-!
# Corrected section parameters at an old node

Only the model stiffness must be bounded in advance. The displacement
of the stiffness then controls the nonlinear potential correction.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Finset MeasureTheory
open scoped Classical
open Damping.Arcs (amp_le le_amp_fst le_amp_snd)

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
    [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    {A : Finset ι} {x y : ι → Pair} {κ : ι → ℝ} {f g : Curves Ω}
    {R T S β w E : ℝ}

private theorem parameter_cost {a b u v c d : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 2) (he : |c-d| ≤ E*w)
    (hq : |β+a| ≤ 2) (hx : |a-b| ≤ w/4) (hv : |u-v| ≤ w/4) :
    dist (β+a,c-u-potential β a) (β+b,d-v-potential β b) ≤ w*(E+1) := by
  have hwe := (abs_nonneg _).trans he
  have hp : |β+a - (a-b)/2| ≤ 3 := by
    refine (abs_sub ..).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hq,hx,hw']
  have hp' : |potential β a - potential β b| ≤ 3*(w/4) := by
    rw [show potential β a - potential β b = (β+a-(a-b)/2)*(a-b)
        by unfold potential; ring,abs_mul]
    exact mul_le_mul hp hx (abs_nonneg _) (by norm_num)
  rw [dist_eq_norm]
  apply amp_le
  · change |β+a-(β+b)| ≤ _
    rw [add_sub_add_left_eq_sub]
    linarith only [hx,hw,hwe]
  change |c-u-potential β a - (d-v-potential β b)| ≤ _
  rw [sub_sub_sub_comm,sub_sub_sub_comm c]
  refine (abs_sub ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
  linarith only [he,hv,hp']

theorem parameters_change
    (hR : 0 < R) (hT : 0 ≤ T) (hS : 0 ≤ S) (hw : 0 ≤ w)
    (hw' : w ≤ 2) (hr : 4*(4+2*T+2*S) ≤ R)
    (hy : ∀ j, ‖y j‖ ≤ S)
    (hf : ∀ j, ‖f j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j) (hκ : ∀ j, κ j ≤ 1)
    (ha : ∀ j, ‖f j‖ * ‖x j - y j‖ ≤ κ j * (T*w))
    (hp : ∀ j ∉ A, ‖x j‖ ≤ κ j ∧ ‖y j‖ ≤ κ j ∧ ‖x j - y j‖ ≤ w)
    (hm : R * ∑ j, κ j ≤ 1) (hd : R * ∑ j, ‖f j - g j‖ ≤ w)
    (he : |energy ν β x f - energy ν β y g| ≤ E*w)
    (hq : |(parameters ν A β x f).1| ≤ 2) :
    dist (parameters ν A β x f) (parameters ν A β y g) ≤ w*(E+1) := by
  have hqtr (d : ℝ) (h : R * d ≤ (4+2*T+2*S)*w) : d ≤ w/4 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [h, mul_le_mul_of_nonneg_right hr hw]
  apply parameter_cost hw hw' he hq
  · refine hqtr _ (adjustment_change ν (A := A)
      (s := fun j => (x j).1) (t := fun j => (y j).1)
      (f := fun j => first (f j)) (g := fun j => first (g j))
      hR hT hS hw (fun j => (le_amp_fst ..).trans (hy j))
      (fun j => (first_norm _).trans (hf j)) (fun j => (first_norm _).trans (hg j)) hκ
      ?_ ?_ hm ?_)
    · exact fun j => (mul_le_mul (first_norm _) (le_amp_fst ..)
        (abs_nonneg _) (norm_nonneg _)).trans (ha j)
    · exact fun j hj => ⟨(le_amp_fst ..).trans (hp j hj).1,
        (le_amp_fst ..).trans (hp j hj).2.1,(le_amp_fst ..).trans (hp j hj).2.2⟩
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hR.le) hd
    intro j _
    rw [← map_sub]
    exact first_norm _
  refine hqtr _ (adjustment_change ν (A := A)
    (s := fun j => (x j).2) (t := fun j => (y j).2)
    (f := fun j => second (f j)) (g := fun j => second (g j))
    hR hT hS hw (fun j => (le_amp_snd ..).trans (hy j))
    (fun j => (second_norm _).trans (hf j)) (fun j => (second_norm _).trans (hg j)) hκ
    ?_ ?_ hm ?_)
  · exact fun j => (mul_le_mul (second_norm _) (le_amp_snd ..)
      (abs_nonneg _) (norm_nonneg _)).trans (ha j)
  · exact fun j hj => ⟨(le_amp_snd ..).trans (hp j hj).1,
      (le_amp_snd ..).trans (hp j hj).2.1,(le_amp_snd ..).trans (hp j hj).2.2⟩
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hR.le) hd
  intro j _
  rw [← map_sub]
  exact second_norm _

end Kirchhoff.Weights.Cluster
