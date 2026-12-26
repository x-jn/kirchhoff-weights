module

public import Weights.ClusterControls
public import Weights.ClusterEnergyDelta

@[expose] public section

/-!
# Initial weighted moment of a packet flight

Active packets carry L = 1. A single sum controls the passive central
data and the contribution of the corrections, including the active
packets. This estimates both the load in the a priori bound and the
moment used in the distance estimate.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (boost ceiling_ge)

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
  {z y : ι → Pair} {h g : Curves Ω} {κ L : ι → ℝ} {M : ℝ}

def excess (L : ι → ℝ) (j : ι) := L j ^ 2 - 1

def initialBudget (L κ : ι → ℝ) (z : ι → Pair) : ℝ :=
  ∑ j, (excess L j * ‖z j‖ ^ 2 + L j ^ 2 * κ j ^ 2)

omit [Fintype ι] in
theorem excess_nonneg (hL : ∀ j, 1 ≤ L j) (j : ι) : 0 ≤ excess L j := by
  unfold excess
  nlinarith [hL j]

theorem pair_sq_bounds (x w : Pair) {k : ℝ} (hw : ‖w‖ ≤ k) :
    ‖x‖ ^ 2 / 2 - k ^ 2 ≤ (x+w).1 * (x+w).1 + (x+w).2 * (x+w).2 ∧
    (x+w).1 * (x+w).1 + (x+w).2 * (x+w).2 ≤ 4 * (‖x‖ ^ 2 + k ^ 2) := by
  have ht : ‖x‖ ≤ ‖x+w‖ + k := by
    have hh := norm_sub_le (x+w) w
    rw [add_sub_cancel_right] at hh
    exact hh.trans (add_le_add le_rfl hw)
  have ht' : ‖x+w‖ ≤ ‖x‖ + k := (norm_add_le _ _).trans (add_le_add le_rfl hw)
  have hx := Damping.Arcs.le_amp_fst (x+w).1 (x+w).2
  have hv := Damping.Arcs.le_amp_snd (x+w).1 (x+w).2
  constructor
  · have hs : ‖x+w‖ ^ 2 ≤ (x+w).1 ^ 2 + (x+w).2 ^ 2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_choice |(x+w).1| |(x+w).2| with h | h <;>
        rw [h,sq_abs] <;> nlinarith [sq_nonneg (x+w).1,sq_nonneg (x+w).2]
    nlinarith only [hs,pow_le_pow_left₀ (norm_nonneg x) ht 2,sq_nonneg (‖x+w‖-k)]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx.trans ht') 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (hv.trans ht') 2
  rw [sq_abs] at h1 h2
  nlinarith only [h1,h2,sq_nonneg (‖x‖-k)]

omit [Fintype ι] in
theorem pair_average (z : ι → Pair) (hh : ∀ j, ‖h j‖ ≤ κ j) (j : ι) :
    ‖z j‖ ^ 2 / 2 - κ j ^ 2 ≤
      position2 ν (assemble z h) j + velocity2 ν (assemble z h) j ∧
    position2 ν (assemble z h) j + velocity2 ν (assemble z h) j ≤
      4 * (‖z j‖ ^ 2 + κ j ^ 2) := by
  let f := first (assemble z h j) * first (assemble z h j) +
    second (assemble z h j) * second (assemble z h j)
  have hq (q : Ω j) : ‖z j‖ ^ 2 / 2 - κ j ^ 2 ≤ f q ∧
      f q ≤ 4 * (‖z j‖ ^ 2 + κ j ^ 2) :=
    pair_sq_bounds _ _ (((h j).norm_coe_le_norm q).trans (hh j))
  unfold position2 velocity2
  rw [← map_add,average_apply]
  constructor
  · simpa [f] using integral_mono (integrable_const (‖z j‖ ^ 2 / 2 - κ j ^ 2))
      (integrable_curve (ν j) f) (fun q => (hq q).1)
  simpa [f] using integral_mono (integrable_curve (ν j) f)
    (integrable_const (4 * (‖z j‖ ^ 2 + κ j ^ 2))) (fun q => (hq q).2)

theorem width_moment (z : ι → Pair) (hL : ∀ j, 1 ≤ L j) :
    (∑ j, L j ^ 2 * κ j ^ 2) ≤ initialBudget L κ z :=
  sum_le_sum fun j _ => le_add_of_nonneg_left (mul_nonneg (excess_nonneg hL j) (sq_nonneg _))

theorem packet_initial (z : ι → Pair) (hh : ∀ j, ‖h j‖ ≤ κ j) (hL : ∀ j, 1 ≤ L j) :
    (∑ j, excess L j * (position2 ν (assemble z h) j + velocity2 ν (assemble z h) j)) ≤
    4 * initialBudget L κ z := by
  rw [initialBudget,mul_sum]
  refine sum_le_sum ?_
  intro j _
  refine (mul_le_mul_of_nonneg_left (pair_average ν z hh j).2 (excess_nonneg hL j)).trans ?_
  unfold excess
  linarith only [sq_nonneg (κ j)]

variable {ν} {β H T : ℝ} {p : Curves Ω}

theorem Profile.initial_central (b : Profile ν β H T (excess L) p)
    (he : energy ν β z h ≤ H) (hh : ∀ j, ‖h j‖ ≤ κ j) :
    (∑ j, L j ^ 2 * ‖z j‖ ^ 2) ≤ 2 * H ^ 2 + 2 * initialBudget L κ z := by
  have hE : energy ν β 0 (assemble z h) ≤ H := by simpa using he
  have ht := b.total hE
  rw [strain_zero,kinetic_zero,← sum_add_distrib] at ht
  rw [sq H]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ht zero_le_two) le_rfl)
  rw [initialBudget,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum ?_
  intro j _
  have hh' := (pair_average ν z hh j).1
  have hz := mul_nonneg (b.weight j) (sq_nonneg ‖z j‖)
  have hk := mul_nonneg (b.weight j) (sq_nonneg (κ j))
  unfold position2 velocity2 at hh'
  unfold excess at hz hk ⊢
  linarith only [hh',hz,hk]

theorem Profile.initial_load (b : Profile ν β H T (excess L) p)
    (he : energy ν β z h ≤ H) (hh : ∀ j, ‖h j‖ ≤ κ j) (hL : ∀ j, 1 ≤ L j)
    (hb : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ z)) ≤ 1) :
    boost H T * load ν β (excess L) (assemble z h) ≤ 1 := by
  have hE : energy ν β 0 (assemble z h) ≤ H := by simpa using he
  exact le_trans (mul_le_mul_of_nonneg_left ((b.initial hE).trans
    (mul_le_mul_of_nonneg_left (packet_initial ν z hh hL)
      (b.pos.le.trans (ceiling_ge b.pos.le)))) (by unfold boost; positivity)) hb

theorem Profile.initial_pair (b : Profile ν β H T (excess L) p)
    (he : energy ν β z h ≤ H) (hf : energy ν β y g ≤ H)
    (hh : ∀ j, ‖h j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j) (hL : ∀ j, 1 ≤ L j)
    (hz : initialBudget L κ z ≤ M) (hy : initialBudget L κ y ≤ M) :
    (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ 12 * H ^ 2 + 24 * M := by
  have h1 := b.initial_central he hh
  have h2 := b.initial_central hf hg
  have h3 := (width_moment (κ := κ) z hL).trans hz
  calc
    _ ≤ ∑ j, 3 * (L j ^ 2 * ‖z j‖ ^ 2 + L j ^ 2 * ‖y j‖ ^ 2 +
        4 * (L j ^ 2 * κ j ^ 2)) := by
      refine sum_le_sum ?_
      intro j _
      have hs := mul_le_mul_of_nonneg_left
        (show initialSize z y κ j ^ 2 ≤ 3 * (‖z j‖^2 + ‖y j‖^2 + 4 * κ j^2) by
          unfold initialSize
          nlinarith only [sq_nonneg (‖z j‖ - ‖y j‖),sq_nonneg (‖z j‖ - 2*κ j),
            sq_nonneg (‖y j‖ - 2*κ j)]) (sq_nonneg (L j))
      exact hs.trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum]
      linarith only [h1,h2,h3,hz,hy]

end Kirchhoff.Weights.Cluster
