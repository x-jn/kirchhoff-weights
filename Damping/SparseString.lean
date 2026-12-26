module

public import Damping.SparseWaits
public import Damping.StringDefs

@[expose] public section

/-!
# Recovering the real initial data from scaled central pairs

The labels are placed at distinct positive integers. The complementary
Fourier coefficients, including the constant mode, are set to zero.
-/

open Damping.Waits
open Filter MeasureTheory Set

namespace Damping.Sparse

/-- A bound on a squared Euclidean pair gives separate absolute bounds. -/
theorem components_le {x v M : ℝ} (hM : 0 ≤ M) (hz : x ^ 2 + v ^ 2 ≤ M ^ 2) :
    |x| ≤ M ∧ |v| ≤ M := by
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) hM).mp
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hz
  · apply (sq_le_sq₀ (abs_nonneg _) hM).mp
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hz

/-- The displacement loses one factor of the frequency on passing from
the scaled modal coordinate to the original Fourier coefficient. -/
theorem original_coeff_le {x v β n M : ℝ} (hβ : 0 < β) (hn : 1 ≤ n)
    (hM : 0 ≤ M) (hz : x ^ 2 + v ^ 2 ≤ M ^ 2) :
    |x / (Real.sqrt β * n)| + |v / β| ≤ ((Real.sqrt β)⁻¹ + β⁻¹) * M := by
  obtain ⟨hx,hv⟩ := components_le hM hz
  have hs := Real.sqrt_pos.mpr hβ
  have hd := le_mul_of_one_le_right hs.le hn
  have hd₀ := hs.trans_le hd
  rw [abs_div, abs_div, abs_of_pos hd₀, abs_of_pos hβ, div_eq_inv_mul,
    div_eq_inv_mul, add_mul]
  exact add_le_add (mul_le_mul ((inv_le_inv₀ hd₀ hs).mpr hd) hx (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))


section Embedding

variable {ι : Type*} {ω : ι → ℕ}

/-- Displacement of the scaled solution before undoing the time scaling. -/
noncomputable def displacement (ω : ι → ℕ) (x : ι → ℝ) : ℕ → ℝ :=
  Function.extend ω (fun i => x i / (ω i : ℝ)) 0

/-- Velocity of the scaled solution before undoing the time scaling. -/
noncomputable def velocity (ω : ι → ℕ) (v : ι → ℝ) : ℕ → ℝ :=
  Function.extend ω v 0

theorem coeff_off (x v : ι → ℝ) {n : ℕ} (hn : ¬ ∃ i, ω i = n) :
    displacement ω x n = 0 ∧ velocity ω v n = 0 :=
  ⟨Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn⟩

theorem coeff_zero (hp : ∀ i, 1 ≤ ω i) (x v : ι → ℝ) :
    displacement ω x 0 = 0 ∧ velocity ω v 0 = 0 := by
  apply coeff_off
  rintro ⟨i, hi⟩
  have := hp i
  omega

theorem recover_pair (hω : Function.Injective ω) (hp : ∀ i, 1 ≤ ω i)
    (x v : ι → ℝ) (i : ι) :
    (ω i : ℝ) * displacement ω x (ω i) = x i ∧ velocity ω v (ω i) = v i := by
  have h : (0 : ℝ) < ω i := zero_lt_one.trans_le (by exact_mod_cast hp i)
  rw [displacement, velocity, hω.extend_apply, hω.extend_apply, mul_comm, div_mul_cancel₀ _ h.ne']
  exact ⟨rfl,rfl⟩

/-- Exact transfer of the active energy over a finite set of labels. -/
theorem active_sum (hω : Function.Injective ω) (hp : ∀ i, 1 ≤ ω i)
    (x v : ι → ℝ) (s : Finset ι) :
    (∑ n ∈ s.image ω, (((n : ℝ) * displacement ω x n) ^ 2 + velocity ω v n ^ 2)) =
      ∑ i ∈ s, (x i ^ 2 + v i ^ 2) := by
  rw [Finset.sum_image hω.injOn]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(recover_pair hω hp x v i).1, (recover_pair hω hp x v i).2]

theorem higherTerm_extend (hω : Function.Injective ω) (hp : ∀ i, 1 ≤ ω i)
    (x v : ι → ℝ) (b : ℝ) :
    String.higherTerm b (displacement ω x) (velocity ω v) =
      Function.extend ω (fun i => (ω i : ℝ) ^ (4 * b) * (x i ^ 2 + v i ^ 2)) 0 := by
  funext n
  by_cases h : ∃ i, ω i = n
  · obtain ⟨i, rfl⟩ := h
    rw [String.higherTerm, (recover_pair hω hp x v i).1, (recover_pair hω hp x v i).2,
      hω.extend_apply]
  · obtain ⟨hx, hv⟩ := coeff_off x v h
    rw [String.higherTerm, hx, hv, Function.extend_apply' _ _ _ h]
    simp

/-- The modal high-energy sum is transported as a genuine convergent
series, with no use of a default sum for divergent series. -/
theorem higher_energy (hω : Function.Injective ω) (hp : ∀ i, 1 ≤ ω i)
    (x v : ι → ℝ) (b : ℝ)
    (hs : Summable (fun i => (ω i : ℝ) ^ (4 * b) * (x i ^ 2 + v i ^ 2))) :
    Summable (String.higherTerm b (displacement ω x) (velocity ω v)) ∧
    String.HigherEnergy b (displacement ω x) (velocity ω v) =
      ∑' i, (ω i : ℝ) ^ (4 * b) * (x i ^ 2 + v i ^ 2) := by
  have ht : HasSum (String.higherTerm b (displacement ω x) (velocity ω v))
      (∑' i, (ω i : ℝ) ^ (4 * b) * (x i ^ 2 + v i ^ 2)) := by
    rw [higherTerm_extend hω hp, hasSum_extend_zero hω]
    exact hs.hasSum
  exact ⟨ht.summable, ht.tsum_eq⟩

end Embedding

/-- Actual real Fourier sequences for the unscaled data. Their defining
formula uses a single family of central pairs for all `Θ` and `q`. -/
theorem placed_string_data {D : Type*} (F : D) {ω : ℕ × D → ℕ}
    {x v : ℕ × D → ℝ} {γ φ : ℝ → ℝ} {R a A μ C β : ℝ} {k : ℕ}
    (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ r ≥ 0, 0 ≤ γ r)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ r ≥ 1, 0 ≤ φ r)
    (hfin : IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1))
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C) (hβ : 0 < β)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k - 1))
    (hω : Function.Injective ω) (hp : ∀ i, 1 ≤ ω i)
    (hupper : ∀ i : ℕ × D, (ω i : ℝ) ≤ A * freq R a i.1)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) → x i ^ 2 + v i ^ 2 ≤
      (C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1 - 1))) ^ 2) :
    let u₀ := fun n => displacement ω x n / Real.sqrt β
    let u₁ := fun n => velocity ω v n / β
    u₀ 0 = 0 ∧ u₁ 0 = 0 ∧ String.AllWeights φ u₀ u₁ ∧
      String.SmoothData u₀ ∧ String.SmoothData u₁ := by
  intro u₀ u₁
  have hall : String.AllWeights φ u₀ u₁ := by
    refine summable_of_finite (ω := fun l d => ω (l,d))
      (C := ((Real.sqrt β)⁻¹ + β⁻¹) * C) F hγ hγ0 hφ hφ0 hfin hR ha hA hμ hk hshift
      (fun l d => hupper (l,d)) ?_ ?_
    · intro n _ hn
      have hoff : ¬ ∃ i, ω i = n := by
        rintro ⟨⟨l,d⟩, h⟩
        exact hn ⟨l,d,h.symm⟩
      obtain ⟨hx,hv⟩ := coeff_off x v hoff
      exact ⟨by simp [u₀, hx], by simp [u₁, hv]⟩
    · intro l d hl hne
      have hu : u₀ (ω (l,d)) = x (l,d) / (Real.sqrt β * (ω (l,d) : ℝ)) := by
        unfold u₀ displacement
        rw [hω.extend_apply, div_mul_eq_div_div_swap]
      have hv : u₁ (ω (l,d)) = v (l,d) / β := by
        unfold u₁ velocity
        rw [hω.extend_apply]
      rw [hu, hv, mul_assoc]
      exact original_coeff_le hβ (by exact_mod_cast hp (l,d)) (by positivity)
        (hcoeff (l,d) hl hne)
  obtain ⟨hx,hv⟩ := coeff_zero hp x v
  exact ⟨by simp [u₀, hx], by simp [u₁, hv], hall,
    fun b hb => (smooth_of_data hφ0 hall b hb.le).1,
    fun b hb => (smooth_of_data hφ0 hall b hb.le).2⟩

end Damping.Sparse
