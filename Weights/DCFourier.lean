module

public import Weights.DCFourierParts
public import Weights.DCAssociated
public import Weights.DCDefs
public import Weights.Statement
public import Kirchhoff.PDE.SpaceIntegral
public import Kirchhoff.PDE.Strip

@[expose] public section

/-!
# Fourier bridges for the two Denjoy–Carleman classes

For the global direction take one common derivative base and use the
associated function at the reciprocal scale. In the other direction
one summable spectral weight dominates all positive integer dilations,
up to an additive constant for each dilation. The same sine expansion
then satisfies the bounds for every positive derivative base.
-/

noncomputable section
namespace Kirchhoff.Weights

open MeasureTheory Real Set Filter SpatialGevrey
open scoped ContDiff

variable {M : ℕ → ℝ} {f g F φ : ℝ → ℝ} {B B' : ℝ}

private theorem dc_reciprocal_squares : Summable (fun n => 1 / freq n ^ 2) := by
  simpa only [freq, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

theorem Roumieu.continuousOn (h : Roumieu M f) : ContinuousOn f (Icc 0 π) := by
  obtain ⟨F, he, hF, _⟩ := h
  exact hF.1.continuous.continuousOn.congr he.symm

theorem DerivBound.mono_base (h : DerivBound M F B) (hM : DCSequence M)
    (hB : 0 < B) (hBB' : B ≤ B') : DerivBound M F B' := by
  obtain ⟨C,hC,hd⟩ := h
  refine ⟨C,hC,fun k x => (hd k x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le hBB' k) hC.le) (hM.pos k).le

/-- Full-order integration by parts and the supremum defining the
associated function. The function on the interval is used in the
conclusion. -/
theorem dc_coeff_decay (hM : DCSequence M) (he : EqOn F f (Icc 0 π))
    (hF : OddSmooth F) (hB : 0 < B) (hD : DerivBound M F B) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, exp (psi M (freq n / B)) * |coeff f n| ≤ A := by
  obtain ⟨C,hC,hd⟩ := hD
  have ha : F =ᵐ[stringMeasure] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact he (Ioo_subset_Icc_self hx)
  have hE : Extension f F := ⟨ha,hF.1,hF.2.2,hF.2.1⟩
  rw [← coeff_ae ha]
  refine ⟨C * √(2/π) * π, by positivity, fun n => ?_⟩
  by_cases hz : coeff F n = 0
  · rw [hz, abs_zero, mul_zero]
    positivity
  have hn := freq_pos n
  have hu := abs_pos.mpr hz
  rw [← le_div_iff₀ hu, ← Real.le_log_iff_exp_le (by positivity)]
  apply psi_le
  intro p
  have hMp := hM.pos p
  have h := dc_coeff_order_bound hF.1 hE.compatible n p (fun x _ => hd p x)
  apply Real.log_le_log (by positivity)
  rw [div_pow]
  field_simp
  linarith only [h]

/-- A fifth power from the associated function pays for the cubic
displacement weight and a summable remainder. -/
theorem dc_roumieu_series (hM : DCSequence M) (he : EqOn F f (Icc 0 π))
    (hF : OddSmooth F) (hB : 0 < B) (hD : DerivBound M F B) :
    Summable (fun n => exp (psi M (freq n / B)) * freq n ^ 3 * coeff f n ^ 2) := by
  obtain ⟨A,hA,ha⟩ := dc_coeff_decay hM he hF hB hD
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (dc_reciprocal_squares.mul_left (A * (A * B^5 * M 5)))
  · have := freq_pos n
    positivity
  have hn := freq_pos n
  have hM5 := hM.pos 5
  have hp := pow_le_exp_psi_mul hM.pos hM.growth (div_pos hn hB) 5
  rw [div_pow, div_le_iff₀ (by positivity)] at hp
  have hb : freq n ^ 5 * |coeff f n| ≤ A * B^5 * M 5 := by
    refine (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans ?_
    calc
      _ = exp (psi M (freq n / B)) * |coeff f n| * B^5 * M 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hB.le _)) hM5.le
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  calc
    _ = (exp (psi M (freq n / B)) * |coeff f n|) * (freq n ^ 5 * |coeff f n|) := by
      rw [← sq_abs (coeff f n)]
      ring
    _ ≤ _ := mul_le_mul (ha n) hb (by positivity) hA.le

/-- The two components can have different initial constants. The
larger derivative base gives one admissible weight for the pair. -/
theorem dc_roumieu_pair (hM : DCSequence M) (h₀ : Roumieu M f) (h₁ : Roumieu M g) :
    ∃ B : ℝ, 0 < B ∧ WeightedEnergy (fun x => psi M (x / B)) 1
      (fun n => freq n * coeff f n) (coeff g) := by
  obtain ⟨F,hf,hF,B,hB,hD⟩ := h₀
  obtain ⟨G,hg,hG,B',hB',hD'⟩ := h₁
  have hp : 0 < max B B' := hB.trans_le (le_max_left _ _)
  have hq := dc_roumieu_series hM hf hF hp (hD.mono_base hM hB (le_max_left _ _))
  have hv := dc_roumieu_series hM hg hG hp (hD'.mono_base hM hB' (le_max_right _ _))
  refine ⟨max B B',hp,Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hq.add hv)⟩
  · have := freq_pos n
    positivity
  have hn : 1 ≤ freq n := by simp [freq]
  have hm : freq n ≤ freq n ^ 3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (freq_pos n).le (one_le_pow₀ hn)
  rw [one_mul, mul_add]
  refine add_le_add (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (exp_pos _).le) (sq_nonneg _)

/-- The same bound controls every coefficient, including the finitely
many below each dilation cutoff. -/
theorem dc_pointwise_of_sum
    (hs : Summable (fun n => exp (2 * φ (freq n)) * freq n ^ 4 * coeff f n ^ 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, exp (φ (freq n)) * freq n ^ 2 * |coeff f n| ≤ A := by
  let S := ∑' n, exp (2 * φ (freq n)) * freq n ^ 4 * coeff f n ^ 2
  refine ⟨√S + 1, by positivity, fun n => ?_⟩
  have h : (exp (φ (freq n)) * freq n ^ 2 * |coeff f n|) ^ 2 ≤ S := by
    refine le_trans (le_of_eq ?_) (hs.le_tsum n (fun _ _ => by positivity))
    rw [mul_pow, mul_pow, sq_abs, sq (exp _), ← exp_add, ← two_mul]
    ring
  exact (le_sqrt_of_sq_le h).trans (le_add_of_nonneg_right zero_le_one)

/-- Use an integer dilation at least the reciprocal of the requested
base. Its additive loss depends on that dilation alone. -/
theorem dc_moment_majorant (hM : DCSequence M)
    (hs : Summable (fun n => exp (2 * φ (freq n)) * freq n ^ 4 * coeff f n ^ 2))
    (hd : ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, ∀ x : ℝ, 1 ≤ x → psi M ((k:ℝ) * x) ≤ φ x + D)
    (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ p n : ℕ,
      freq n ^ p * |coeff f n| ≤ C * B^p * M p * (1 / freq n ^ 2) := by
  obtain ⟨A,hA,ht⟩ := dc_pointwise_of_sum hs
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / B)
  have hk' : 0 < (k:ℝ) := (one_div_pos.mpr hB).trans hk
  have h₁ : 1 ≤ B * (k:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hB).mp hk.le
  obtain ⟨D,hD⟩ := hd k (Nat.cast_pos.mp hk')
  refine ⟨A * exp D, by positivity, fun p n => ?_⟩
  have hn := freq_pos n
  have hm := hM.pos p
  have he := exp_le_exp.mpr (hD (freq n) (by simp [freq]))
  rw [exp_add] at he
  have hp := pow_le_exp_psi_mul hM.pos hM.growth (mul_pos hk' hn) p
  have hpow : freq n ^ p ≤ B^p * (exp (φ (freq n)) * exp D * M p) := by
    calc
      _ ≤ (B * ((k:ℝ) * freq n)) ^ p := by
        refine pow_le_pow_left₀ hn.le ?_ p
        rw [← mul_assoc]
        exact le_mul_of_one_le_left hn.le h₁
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (hp.trans (mul_le_mul_of_nonneg_right he hm.le)) (pow_nonneg hB.le _)
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)) (sq_nonneg _)).trans ?_
  calc
    _ = (exp (φ (freq n)) * freq n ^ 2 * |coeff f n|) * (exp D * B^p * M p) := by ring
    _ ≤ A * (exp D * B^p * M p) := mul_le_mul_of_nonneg_right (ht n) (by positivity)
    _ = _ := by ring

/-- One fixed smooth odd periodic extension satisfies the derivative
bounds for all bases. Only one weighted square sum is used. -/
theorem dc_beurling (hM : DCSequence M) (hf : ContinuousOn f (Icc 0 π))
    (hs : Summable (fun n => exp (2 * φ (freq n)) * freq n ^ 4 * coeff f n ^ 2))
    (hd : ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, ∀ x : ℝ, 1 ≤ x → psi M ((k:ℝ) * x) ≤ φ x + D) :
    Beurling M f := by
  have ha : Moments (coeff f) := by
    obtain ⟨C,_,hb⟩ := dc_moment_majorant hM hs hd zero_lt_one
    intro p
    refine Summable.of_nonneg_of_le (fun n => ?_) (hb p)
      (dc_reciprocal_squares.mul_left _)
    exact mul_nonneg (pow_nonneg (freq_pos n).le _) (abs_nonneg _)
  refine ⟨sineSeries (coeff f), dc_sineSeries_eqOn hf ha,
    ⟨ha.smooth, sine_periodic _, sine_odd _⟩, fun B hB => ?_⟩
  obtain ⟨C,hC,hb⟩ := dc_moment_majorant hM hs hd hB
  have hS : 0 ≤ ∑' n, 1 / freq n ^ 2 := tsum_nonneg fun n => by positivity
  refine ⟨C * (∑' n, 1 / freq n ^ 2) * √(2/π) + 1, by positivity, fun p x => ?_⟩
  have hm := (ha p).tsum_le_tsum (hb p) (dc_reciprocal_squares.mul_left _)
  rw [tsum_mul_left] at hm
  refine (ha.derivatives p x).1.trans ?_
  refine (mul_le_mul_of_nonneg_right hm (sqrt_nonneg _)).trans ?_
  have hp := mul_pos (pow_pos hB p) (hM.pos p)
  linarith only [hp]

/-- Apply the bound to the initial pair of a single physical solution.
The one weight used here needs only the exponents 2 and 4 in the
joint data hypothesis. -/
theorem dc_beurling_pair {u : ℝ → ℝ → ℝ} {T : ℝ} (hM : DCSequence M)
    (hT : 0 < T) (hu : SmoothSolution u T f g)
    (hs : Summable (fun n => exp (2 * φ (freq n)) * freq n ^ (4 : ℝ) *
      (coeff f n ^ 2 + coeff g n ^ 2)))
    (hd : ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, ∀ x : ℝ, 1 ≤ x → psi M ((k:ℝ) * x) ≤ φ x + D) :
    Beurling M f ∧ Beurling M g := by
  have hzero : 0 ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hf : ContinuousOn f (Icc 0 π) :=
    (continuousOn_spaceSlice hu.smooth.continuousOn hzero).congr
      (fun x hx => (hu.initial x hx).1.symm)
  have hg : ContinuousOn g (Icc 0 π) :=
    (continuousOn_spaceSlice hu.continuousOn_velocity hzero).congr
      (fun x hx => (hu.initial x hx).2.symm)
  simp only [Real.rpow_ofNat] at hs
  refine ⟨dc_beurling hM hf ?_ hd,dc_beurling hM hg ?_ hd⟩
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- The positive hypothesis on the actual pair, including the two
Lebesgue-space memberships and the exact velocity weight. -/
theorem dc_initial_energy (hM : DCSequence M) (h₀ : Roumieu M f) (h₁ : Roumieu M g) :
    ∃ B : ℝ, 0 < B ∧ InitialEnergy (fun x => psi M (x / B)) 1 f g := by
  obtain ⟨B,hB,h⟩ := dc_roumieu_pair hM h₀ h₁
  refine ⟨B,hB,Dirichlet.memLp_of_continuousOn h₀.continuousOn,
    Dirichlet.memLp_of_continuousOn h₁.continuousOn,?_⟩
  simpa only [WeightedEnergy, mul_pow] using h

/-- The physical data hypothesis supplies the required exponents
without a change of solution or terminal time. -/
theorem dc_beurling_of_allData {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hM : DCSequence M) (hT : 0 < T) (hu : SmoothSolution u T f g) (hs : AllData φ f g)
    (hd : ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, ∀ x : ℝ, 1 ≤ x → psi M ((k:ℝ) * x) ≤ φ x + D) :
    Beurling M f ∧ Beurling M g :=
  dc_beurling_pair hM hT hu (hs 2 4 (by norm_num) (by norm_num)) hd

end Kirchhoff.Weights
