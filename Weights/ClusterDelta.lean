module

public import Weights.ClusterDistances

@[expose] public section

/-!
# The loss and coefficient bounds in the weighted path distance

The two constants are independent of the cardinality and the maximal
frequency of the packets. The loss comparison retains the complete
small damping scale even at different stopping times.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (Control feedback factor factor_nonneg)

variable {ι : Type*} [Fintype ι] {L P U : ι → ℝ} {H T r t s M A β : ℝ}

theorem scaled_moment (hH : 0 ≤ H) (hL : ∀ j, 1 ≤ L j)
    (hm : (∑ j, L j ^ 2 * P j ^ 2) ≤ M) : (∑ j, H * L j * P j ^ 2) ≤ H * M := by
  simp_rw [mul_assoc H]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((weight_moment hL P).trans hm) hH

theorem scaled_mixed (hr : 0 ≤ r) (hH : 0 ≤ H)
    (hm : (∑ j, L j ^ 2 * P j ^ 2) ≤ M) :
    (∑ j, 2*r*L j*(H*L j)*P j^2) ≤ 2*r*H*M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*r*H))
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl (fun _ _ => by ring))

theorem scaled_pair (hr : 0 ≤ r) (ha : (∑ j, L j * P j * U j) ≤ A) :
    (∑ j, 2*r*L j*P j*U j) ≤ 2*r*A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*r))
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl (fun _ _ => by ring))

def stiffnessConstant (H T M : ℝ) := feedback H T (H*M) * factor H T ^ 2 * (M+2)

def lossConstant (H T M : ℝ) :=
  4 * (factor H T ^ 2 * (M+2) +
    factor H T ^ 3 * H * M * integratedBound H T (M+2) (H*M))

def durationConstant (H T M : ℝ) := 4 * factor H T ^ 2 * M

variable {Ω : ι → Type*} [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {p : Curves Ω} {Z Y : ℝ → Curves Ω}
  {κ : ι → ℝ} {z y : ι → Pair} {f g : Curves Ω}

theorem OnArc.stiffness_delta (h : OnArc ν β p Z (Icc 0 T)) (k : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    (b : ParameterScale ν H r p L)
    (hz : Z 0 = assemble z f) (hy : Y 0 = assemble y g)
    (hf : ∀ j, ‖f j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j)
    (hM : 0 ≤ M) (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M)
    (ht : t ∈ Icc 0 T) :
    |rigidity ν β Z t - rigidity ν β Y t| ≤ stiffnessConstant H T M * pathGap L κ z y f g := by
  have h0 := b.envelopes z y hf hg
  rw [← hz,← hy] at h0
  have hκ := fun j => (norm_nonneg _).trans (hf j)
  have hp (j) : 0 ≤ initialSize z y κ j := by
    unfold initialSize
    have := hκ j
    positivity
  have hD := pathGap_nonneg b.one hκ z y f g
  have hH := hc.pos.le
  have ha := (weight_dominates b.one hp (initialGap_nonneg z y f g)).trans
    (distance_bound z y f g b.one hκ hM hm)
  exact (h.stable k hc hd h0 (by positivity) (by positivity) ha
    (scaled_moment hH b.one hm) ht).trans_eq (by unfold stiffnessConstant; ring)

theorem OnArc.loss_delta (h : OnArc ν β p Z (Icc 0 T)) (k : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    (b : ParameterScale ν H r p L)
    (hz : Z 0 = assemble z f) (hy : Y 0 = assemble y g)
    (hf : ∀ j, ‖f j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j)
    (hM : 0 ≤ M) (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |loss ν p Z 0 t - loss ν p Y 0 s| ≤
      r * (lossConstant H T M * pathGap L κ z y f g * t + durationConstant H T M * |t-s|) := by
  have h0 := b.envelopes z y hf hg
  rw [← hz,← hy] at h0
  have hκ := fun j => (norm_nonneg _).trans (hf j)
  have hp (j) : 0 ≤ initialSize z y κ j := by
    unfold initialSize
    have := hκ j
    positivity
  have hD := pathGap_nonneg b.one hκ z y f g
  have hH := hc.pos.le
  have hr := b.scale
  have hf' := factor_nonneg hH T
  have hdist := distance_bound z y f g b.one hκ hM hm
  have ha := (weight_dominates b.one hp (initialGap_nonneg z y f g)).trans hdist
  have hmix : 0 ≤ ∑ j, 2*r*L j*(H*L j)*initialSize z y κ j^2 := by
    refine sum_nonneg ?_
    intro j _
    have := zero_le_one.trans (b.one j)
    positivity
  have hB : 0 ≤ integratedBound H T ((M+2)*pathGap L κ z y f g) (H*M) := by
    unfold integratedBound
    positivity
  refine (h.loss_comparison k hc hd h0 b.damp hmix (by positivity) (by positivity) ha
    (scaled_moment hH b.one hm) ht hs).trans ?_
  have h1 := scaled_pair hr hdist
  have h2 := scaled_mixed hr hH hm
  have h3 := scaled_moment (mul_nonneg zero_le_two hr) b.one hm
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg (factor H T)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
        (show 0 ≤ factor H T ^ 3 by positivity)) hB)) zero_le_two) ht.1)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
      (show 0 ≤ 2 * factor H T ^ 2 by positivity)) (abs_nonneg (t-s)))).trans_eq (by
        unfold lossConstant durationConstant integratedBound
        ring)

end Kirchhoff.Weights.Cluster
