module

public import Weights.ClusterBox

@[expose] public section

/-!
# Summing the deviations, including the induction in the stage box

The finite set of labels can be any subset of the product of the
generations with a fixed finite set, in particular the two labels
in each generation. The majorant is independent of the finite subset.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Real Finset Filter

variable {ι : Type*} {a R C : ℝ} {ρ W e : ℕ → ℝ} {start N n : ℕ}

def scale (R a : ℝ) (j : ℕ) := R * a^j

theorem scale_ge (hR : 0 ≤ R) (ha : 1 < a) (j : ℕ) : R ≤ scale R a j :=
  le_mul_of_one_le_right hR (one_le_pow₀ ha.le)

theorem scale_pos (hR : 0 < R) (ha : 1 < a) (j : ℕ) : 0 < scale R a j :=
  hR.trans_le (scale_ge hR.le ha j)

/-- Uniform coefficient multiplying the stage weight. -/
def boxFactor (a C : ℝ) (labels : ℕ) (R : ℝ) : ℝ :=
  (labels : ℝ) * (R⁻¹ * (1 - a⁻¹)⁻¹) * (3 * C * a^2)

theorem boxFactor_tendsto (a C : ℝ) (labels : ℕ) :
    Tendsto (boxFactor a C labels) atTop (nhds 0) := by
  have h := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const
    (1 - a⁻¹)⁻¹).const_mul (labels : ℝ)).mul_const (3 * C * a^2)
  unfold boxFactor
  simpa only [zero_mul, mul_zero] using h

theorem sum_varrho_geometric (hR : 0 < R) (ha : 1 < a) (N : ℕ) :
    ∑ i ∈ range N, (scale R a i)⁻¹ ≤ R⁻¹ * (1 - a⁻¹)⁻¹ := by
  have hp : 0 ≤ a⁻¹ := inv_nonneg.mpr (zero_le_one.trans ha.le)
  have hlt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hg := (summable_geometric_of_lt_one hp hlt).sum_le_tsum (range N)
    (fun i _ => pow_nonneg hp i)
  rw [tsum_geometric_of_lt_one hp hlt] at hg
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hR.le))
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp [scale, mul_comm]

theorem sum_varrho_labels [Fintype ι] (hR : 0 < R) (ha : 1 < a) (S : Finset (ℕ × ι)) :
    ∑ j ∈ S, (scale R a j.1)⁻¹ ≤ (Fintype.card ι : ℝ) * (R⁻¹ * (1 - a⁻¹)⁻¹) := by
  classical
  let N := S.sup Prod.fst + 1
  have hsub : S ⊆ range N ×ˢ (univ : Finset ι) := by
    intro j hj
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Prod.fst) hj)),
      mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => inv_nonneg.mpr (scale_pos hR ha j.1).le)).trans ?_
  rw [sum_product]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_varrho_geometric hR ha N) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K K' : Kernel E}

/-- For the old prefix all reference histories are kept. On the added edge
only old labels keep their reference histories. -/
def mass (hK : Regular K) (hK' : Regular K') (S : Finset (ℕ × ι))
    (σ : ℕ × ι → Param) (u : ℕ × ι → ℝ) (z w : ℕ × ι → E) (keep : ℕ × ι → Bool)
    (a R : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ S, u j * ‖deviations hK (σ j) (scale R a j.1) (z j) n -
    if keep j then deviations hK' (σ j) (scale R a j.1) (w j) n else 0‖

variable [Fintype ι] {S : Finset (ℕ × ι)}
  {σ : ℕ × ι → Param} {u : ℕ × ι → ℝ} {z w : ℕ × ι → E} {keep : ℕ × ι → Bool}

/-- Equation hbox, with an explicit uniform factor. The weight on an
individual deviation can be any number between zero and the square
of the corresponding scale. -/
theorem hbox (hc : Budget a C ρ W start N) (hs : n ≤ N)
    (hC : 1 ≤ C) (hR : 14*C ≤ R)
    (he : ∀ i < n, 0 ≤ e i) (heold : ∀ i < n, i < start → e i = 0)
    (hes : cost n e ≤ C) (hK : Regular K) (hK' : Regular K')
    (ha : Controls n K (fun i => C * ρ i)) (ha' : Controls n K' (fun i => C * ρ i))
    (hd : Controls n (K-K') (fun i => C * ρ i * (C * W i + e i)))
    (hu : ∀ j ∈ S, 0 ≤ u j ∧ u j ≤ (scale R a j.1)^2)
    (hσ : ∀ j ∈ S, ‖σ j‖ + 2 ≤ C * scale R a j.1)
    (hkept : ∀ j ∈ S, keep j = true → ‖w j‖ ≤ C ∧ ‖z j - w j‖ ≤ C * W 0)
    (homit : ∀ j ∈ S, keep j = false →
      exp (-((scale R a j.1)^2)/4) ≤ W n ∧ ‖z j‖ ≤ C) :
    mass hK hK' S σ u z w keep a R n ≤
      boxFactor a C (Fintype.card ι) R * W n := by
  let P := 3 * C * a^2 * W n
  have hp : 0 ≤ P := by
    have hw := hc.pos n hs
    have hcn := zero_le_one.trans hC
    unfold P
    positivity
  have hR0 : 0 < R := by linarith
  calc
    _ ≤ ∑ j ∈ S, (scale R a j.1)⁻¹ * P := by
      unfold mass
      apply sum_le_sum
      intro j hj
      have hr := hR.trans (scale_ge hR0.le hc.growth j.1)
      cases h : keep j with
      | false =>
        obtain ⟨hl, hz⟩ := homit j hj h
        simp only [Bool.false_eq_true, ite_false, sub_zero]
        exact hbox_omitted hc hs hC hr (hu j hj) hl hK ha (hσ j hj) hz
      | true =>
        obtain ⟨hw, hz⟩ := hkept j hj h
        simp only [ite_true]
        exact hbox_kept hc hs hC hr (hu j hj) he heold hes hK hK' ha ha' hd (hσ j hj) hw hz
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (sum_varrho_labels hR0 hc.growth S) hp).trans ?_
      exact le_of_eq (by unfold boxFactor P; ring)

/-- The comparison at step i is required only under the unenhanced
mass bound there. Strong induction gives the stronger estimate on
every prefix. -/
theorem hbox_induction {retained : ℕ → ℕ × ι → Bool}
    (hc : Budget a C ρ W start N) (hC : 1 ≤ C) (hR : 14*C ≤ R)
    (hsmall : boxFactor a C (Fintype.card ι) R ≤ 1)
    (he : ∀ i < N, 0 ≤ e i) (heold : ∀ i < N, i < start → e i = 0)
    (hes : cost N e ≤ C) (hK : Regular K) (hK' : Regular K')
    (ha : Controls N K (fun i => C * ρ i)) (ha' : Controls N K' (fun i => C * ρ i))
    (hu : ∀ j ∈ S, 0 ≤ u j ∧ u j ≤ (scale R a j.1)^2)
    (hσ : ∀ j ∈ S, ‖σ j‖ + 2 ≤ C * scale R a j.1)
    (hkept : ∀ i ≤ N, ∀ j ∈ S, retained i j = true →
      ‖w j‖ ≤ C ∧ ‖z j - w j‖ ≤ C * W 0)
    (homit : ∀ i ≤ N, ∀ j ∈ S, retained i j = false →
      exp (-((scale R a j.1)^2)/4) ≤ W i ∧ ‖z j‖ ≤ C)
    (hstep : ∀ i < N, mass hK hK' S σ u z w (retained i) a R i ≤ W i →
      ∀ t ∈ Set.Ico (0:ℝ) 1, ‖(K-K') i t‖ ≤ C * ρ i * (C * W i + e i)) :
    ∀ s ≤ N, mass hK hK' S σ u z w (retained s) a R s ≤
      boxFactor a C (Fintype.card ι) R * W s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsN
    have hes' : cost s e ≤ C := by
      refine le_trans ?_ hes
      exact sum_le_sum_of_subset_of_nonneg (range_mono hsN)
        (fun i hi _ => he i (mem_range.mp hi))
    refine hbox hc hsN hC hR
      (fun i hi => he i (hi.trans_le hsN))
      (fun i hi => heold i (hi.trans_le hsN)) hes' hK hK'
      (fun i hi => ha i (hi.trans_le hsN)) (fun i hi => ha' i (hi.trans_le hsN))
      ?_ hu hσ (hkept s hsN) (homit s hsN)
    intro i hi
    have hiN := hi.trans_le hsN
    exact hstep i hiN ((ih i hi hiN.le).trans (mul_le_of_le_one_left (hc.pos i hiN.le).le hsmall))

end Kirchhoff.Weights.Cluster
