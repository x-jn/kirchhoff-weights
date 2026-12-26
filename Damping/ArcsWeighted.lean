module

public import Damping.ArcsRates
public import Damping.ArcsComparison

@[expose] public section

/-!
# Support-independent bounds for the damped coefficient and loss

The weights W may vanish on the active set. The hypothesis |ρᵢ| ≤ C + Wᵢ
permits arbitrarily large passive frequencies. In an edge of generation j,
one may take Wᵢ to be λₗ² on the passive set. The constants K and C bound
the inverse coercivity and the active frequencies, respectively.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*}

def weighted (I : Finset ι) (β : ℝ) (W : ι → ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, W i * (stiffness I β x t * x i t ^ 2 + v i t ^ 2)

def weightedRate (I : Finset ι) (W ρ d : ι → ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, W i * (flux I ρ x v t * x i t ^ 2 - 4 * d i * v i t ^ 2)

variable {I : Finset ι} {β C K M r T t : ℝ} {W ρ d : ι → ℝ}
  {x v : ι → ℝ → ℝ} {J : Set ℝ}

theorem IsArc.weighted_hasDerivWithinAt (h : IsArc I β ρ d x v J)
    (W : ι → ℝ) (ht : t ∈ J) :
    HasDerivWithinAt (weighted I β W x v) (weightedRate I W ρ d x v t) J t := by
  unfold weighted weightedRate
  refine HasDerivWithinAt.fun_sum
    (A := fun i u => W i * (stiffness I β x u * x i u ^ 2 + v i u ^ 2)) ?_
  intro i hi
  exact (h.pairEnergy_hasDerivWithinAt ht hi).const_mul (W i)

theorem stiffness_ge (I : Finset ι) (β : ℝ) (x : ι → ℝ → ℝ) (t : ℝ) :
    β ≤ stiffness I β x t :=
  le_add_of_nonneg_right (mass_nonneg _ _ _)

theorem weighted_nonneg (hβ : 0 ≤ β) (hW : ∀ i ∈ I, 0 ≤ W i)
    (x v : ι → ℝ → ℝ) (t : ℝ) : 0 ≤ weighted I β W x v t := by
  have hc := hβ.trans (stiffness_ge I β x t)
  exact Finset.sum_nonneg fun i hi =>
    mul_nonneg (hW i hi) (add_nonneg (mul_nonneg hc (sq_nonneg _)) (sq_nonneg _))

theorem mass_le_energy (hK : 1 ≤ K) (hKβ : 1 ≤ K * β)
    (I : Finset ι) (x v : ι → ℝ → ℝ) (t : ℝ) :
    mass I x t + mass I v t ≤ K * energy I β x v t := by
  have h₀ : 0 ≤ K := by linarith
  have hx := mul_le_mul_of_nonneg_right hKβ (mass_nonneg I x t)
  have hv := mul_le_mul_of_nonneg_right hK (mass_nonneg I v t)
  unfold energy potential
  linarith [mul_nonneg h₀ (sq_nonneg (mass I x t))]

theorem pair_le (hK : 1 ≤ K) (hKβ : 1 ≤ K * β) (I : Finset ι)
    (x v : ι → ℝ → ℝ) (t : ℝ) (i : ι) :
    x i t ^ 2 + v i t ^ 2 ≤ K * (stiffness I β x t * x i t ^ 2 + v i t ^ 2) := by
  have h₀ : 0 ≤ K := by linarith
  have hKc := hKβ.trans (mul_le_mul_of_nonneg_left (stiffness_ge I β x t) h₀)
  linarith [mul_le_mul_of_nonneg_right hKc (sq_nonneg (x i t)),
    mul_le_mul_of_nonneg_right hK (sq_nonneg (v i t))]

theorem weighted_mass_le (hK : 1 ≤ K) (hKβ : 1 ≤ K * β)
    (hW : ∀ i ∈ I, 0 ≤ W i) (x v : ι → ℝ → ℝ) (t : ℝ) :
    (∑ i ∈ I, W i * (x i t ^ 2 + v i t ^ 2)) ≤ K * weighted I β W x v t := by
  unfold weighted
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  exact (mul_le_mul_of_nonneg_left (pair_le hK hKβ I x v t i) (hW i hi)).trans_eq
    (by ring)

theorem weighted_mass_shift_le (hK : 1 ≤ K) (hKβ : 1 ≤ K * β)
    (hW : ∀ i ∈ I, 0 ≤ W i) (hC : 0 ≤ C) (hM : energy I β x v t ≤ M) :
    (∑ i ∈ I, (C + W i) * (x i t ^ 2 + v i t ^ 2)) ≤
      K * (C * M + weighted I β W x v t) := by
  have h₀ : 0 ≤ K := by linarith
  simp_rw [add_mul C]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  exact (add_le_add (mul_le_mul_of_nonneg_left ((mass_le_energy hK hKβ I x v t).trans
      (mul_le_mul_of_nonneg_left hM h₀)) hC) (weighted_mass_le hK hKβ hW x v t)).trans_eq
    (by ring)

theorem abs_flux_le (hK : 1 ≤ K) (hKβ : 1 ≤ K * β)
    (hW : ∀ i ∈ I, 0 ≤ W i) (hC : 0 ≤ C) (hM : energy I β x v t ≤ M)
    (hρ : ∀ i ∈ I, |ρ i| ≤ C + W i) :
    |flux I ρ x v t| ≤ K * (C * M + weighted I β W x v t) := by
  unfold flux
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum ?_).trans (weighted_mass_shift_le hK hKβ hW hC hM))
  intro i hi
  calc
    |2 * x i t * (ρ i * v i t)| = |ρ i| * |2 * x i t * v i t| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ (C + W i) * (x i t ^ 2 + v i t ^ 2) := by
      apply mul_le_mul (hρ i hi) _ (abs_nonneg _) (add_nonneg hC (hW i hi))
      exact abs_le.mpr ⟨by linarith [sq_nonneg (x i t + v i t)],
        by linarith [sq_nonneg (x i t - v i t)]⟩

theorem rate_le_of_weighted (hK : 1 ≤ K) (hKβ : 1 ≤ K * β)
    (hW : ∀ i ∈ I, 0 ≤ W i) (hC : 0 ≤ C) (hM : energy I β x v t ≤ M)
    (hr : 0 ≤ r) (hd : ∀ i ∈ I, d i ≤ r * (C + W i)) :
    rate I d v t ≤ 4 * r * K * (C * M + weighted I β W x v t) := by
  unfold rate
  calc
    _ ≤ 4 * (r * ∑ i ∈ I, (C + W i) * (x i t ^ 2 + v i t ^ 2)) := by
      conv_rhs => rw [Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)
      intro i hi
      rw [← mul_assoc]
      exact mul_le_mul (hd i hi) (le_add_of_nonneg_left (sq_nonneg _))
        (sq_nonneg _) (mul_nonneg hr (add_nonneg hC (hW i hi)))
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (weighted_mass_shift_le hK hKβ hW hC hM) hr)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem weightedRate_le (hK : 1 ≤ K) (hKβ : 1 ≤ K * β)
    (hW : ∀ i ∈ I, 0 ≤ W i) (hd : ∀ i ∈ I, 0 ≤ d i)
    (x v : ι → ℝ → ℝ) (ρ : ι → ℝ) (t : ℝ) :
    weightedRate I W ρ d x v t ≤ |flux I ρ x v t| * (K * weighted I β W x v t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (weighted_mass_le hK hKβ hW x v t) (abs_nonneg (flux I ρ x v t)))
  unfold weightedRate
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [mul_left_comm |flux I ρ x v t|]
  refine mul_le_mul_of_nonneg_left ?_ (hW i hi)
  refine (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (hd i hi))
    (sq_nonneg _))).trans ?_
  exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_right (sq_nonneg _))
    (sq_nonneg _) (abs_nonneg _)

theorem weightedRate_le_quadratic (hβ : 0 ≤ β) (hK : 1 ≤ K) (hKβ : 1 ≤ K * β)
    (hW : ∀ i ∈ I, 0 ≤ W i) (hd : ∀ i ∈ I, 0 ≤ d i)
    (hC : 0 ≤ C) (hM₀ : 0 ≤ M) (hM : energy I β x v t ≤ M)
    (hρ : ∀ i ∈ I, |ρ i| ≤ C + W i) :
    weightedRate I W ρ d x v t ≤
      K^2 * (C * M + 1) * (1 + weighted I β W x v t) * weighted I β W x v t := by
  have hw := weighted_nonneg hβ hW x v t
  have hk : 0 ≤ K := by linarith
  have hf := abs_flux_le hK hKβ hW hC hM hρ
  have he : C * M + weighted I β W x v t ≤
      (C * M + 1) * (1 + weighted I β W x v t) := by
    linarith [mul_nonneg (mul_nonneg hC hM₀) hw]
  refine (weightedRate_le hK hKβ hW hd x v ρ t).trans ?_
  exact (mul_le_mul_of_nonneg_right (hf.trans (mul_le_mul_of_nonneg_left he hk))
    (mul_nonneg hk hw)).trans_eq (by ring)

/-- A small passive weighted energy remains small throughout the full
comparison interval, with constants independent of the number of modes. -/
theorem IsArc.weighted_bound (h : IsArc I β ρ d x v (Icc 0 T))
    (hβ : 0 ≤ β) (hK : 1 ≤ K) (hKβ : 1 ≤ K * β)
    (hW : ∀ i ∈ I, 0 ≤ W i) (hd : ∀ i ∈ I, 0 ≤ d i)
    (hC : 0 ≤ C) (hM₀ : 0 ≤ M) (hM : energy I β x v 0 ≤ M)
    (hρ : ∀ i ∈ I, |ρ i| ≤ C + W i)
    (ht : t ∈ Icc 0 T)
    (hsmall : 2 * Real.exp (K^2 * (C * M + 1) * T) * weighted I β W x v 0 ≤ 1) :
    weighted I β W x v t ≤
      2 * Real.exp (K^2 * (C * M + 1) * T) * weighted I β W x v 0 := by
  have h₀ : 0 ∈ Icc (0:ℝ) T := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hm (s) (hs : s ∈ Icc 0 T) :=
    (h.energy_antitoneOn ordConnected_Icc hd h₀ hs hs.1).trans hM
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ K^2 * (C*M+1) by positivity))
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (weighted_nonneg hβ hW x v 0)
  refine le_trans ?_ hh
  apply quadratic_growth_bound (Q := weightedRate I W ρ d x v)
    (fun _ hs => h.weighted_hasDerivWithinAt W hs)
    (fun s _ => weighted_nonneg hβ hW x v s) _ ht (hh.trans hsmall)
  intro s hs
  exact weightedRate_le_quadratic hβ hK hKβ hW hd hC hM₀ (hm s hs) hρ

theorem IsArc.loss_le_of_weighted (h : IsArc I β ρ d x v (Icc 0 T))
    (hβ : 0 ≤ β) (hK : 1 ≤ K) (hKβ : 1 ≤ K * β)
    (hW : ∀ i ∈ I, 0 ≤ W i) (hd : ∀ i ∈ I, 0 ≤ d i)
    (hC : 0 ≤ C) (hM₀ : 0 ≤ M) (hM : energy I β x v 0 ≤ M)
    (hρ : ∀ i ∈ I, |ρ i| ≤ C + W i)
    (hr : 0 ≤ r) (hdr : ∀ i ∈ I, d i ≤ r * (C + W i))
    (ht : t ∈ Icc 0 T)
    (hsmall : 2 * Real.exp (K^2 * (C * M + 1) * T) * weighted I β W x v 0 ≤ 1) :
    0 ≤ loss I d v 0 t ∧ loss I d v 0 t ≤ 4 * r * K * (C * M + 1) * t := by
  have hu := h.mono (Icc_subset_Icc_right ht.2)
  refine ⟨hu.loss_nonneg ht.1 hd, ?_⟩
  rw [mul_comm _ t]
  conv_rhs => lhs; rw [← sub_zero t]
  refine hu.loss_le ht.1 ?_
  intro s hs
  have hs' : s ∈ Icc (0:ℝ) T := Icc_subset_Icc_right ht.2 hs
  have h₀ : 0 ∈ Icc (0:ℝ) T := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hE := (h.energy_antitoneOn ordConnected_Icc hd h₀ hs' hs.1).trans hM
  have hB := (h.weighted_bound hβ hK hKβ hW hd hC hM₀ hM hρ hs' hsmall).trans hsmall
  have hk : 0 ≤ K := by linarith
  exact (rate_le_of_weighted hK hKβ hW hC hE hr hdr).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hB) (by positivity))

end Damping.Arcs
