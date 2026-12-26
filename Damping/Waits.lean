module

public import Damping.WaitsShell

@[expose] public section

/-!
# Admissible waiting times for the damped construction

The main declarations are `h3`, `admissible` and `exists_admissible`.
Each series used to express the cost comes with a summability proof.
All frequencies and both weights are real. The generation indices are natural.
-/

noncomputable section
namespace Damping.Waits

open Filter MeasureTheory Set Topology

variable {γ φ : ℝ → ℝ} {θ R a C : ℝ} {k : ℕ}

/-- The summability step is purely discrete. -/
theorem telescoping_bound {f p : ℕ → ℝ} {B : ℝ} (hf : ∀ j, 0 ≤ f j)
    (hp : ∀ j, 0 ≤ p j) (hB : 0 ≤ B)
    (hle : ∀ j, f j ≤ B * (p j - p (j + 1))) :
    Summable f ∧ (∑' j, f j) ≤ B * p 0 := by
  have hsum (n : ℕ) : ∑ j ∈ Finset.range n, f j ≤ B * p 0 := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, B * (p j - p (j + 1)) :=
        Finset.sum_le_sum (fun j _ => hle j)
      _ = B * (p 0 - p n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (hp n)) hB
  have hs := summable_of_sum_range_le hf hsum
  exact ⟨hs, hs.tsum_le_of_sum_range_le hsum⟩

theorem wait_cost_nonneg (hγ0 : ∀ x ≥ 0, 0 ≤ γ x) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (ha : 1 < a) (hC : 1 ≤ C) (hR : 1 ≤ R) (j : ℕ) :
    0 ≤ long γ φ (tail γ φ) R a C k j * ups γ R a C j / freq R a j := by
  have hF := one_le_freq hR ha.le
  have hu : 0 ≤ ups γ R a C j := add_nonneg zero_le_one (hγ0 _
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hC (hF j))))
  have hl : 0 ≤ long γ φ (tail γ φ) R a C k j :=
    add_nonneg (add_nonneg hu (sq_nonneg _)) (phi_nonneg hφ0 (hF (j + k)))
  exact div_nonneg (mul_nonneg hl hu) (zero_le_one.trans (hF j))

/-- H3 with an explicit, uniform bound for every `R ≥ 1`. -/
theorem wait_cost_total (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hfin : IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1))
    (ha : 1 < a) (hC : 1 ≤ C) (hshift : C ≤ a ^ k) (hR : 1 ≤ R) :
    Summable (fun j => long γ φ (tail γ φ) R a C k j * ups γ R a C j / freq R a j) ∧
    (∑' j, long γ φ (tail γ φ) R a C k j * ups γ R a C j / freq R a j) ≤
      shellFactor a k * potential γ φ (freq R a k) := by
  have hi := density_integrable hγ hγ0 hφ hφ0 hfin
  have he := envelope_integrable hfin
  simpa only [zero_add] using telescoping_bound
    (p := fun j => potential γ φ (freq R a (j + k)))
    (wait_cost_nonneg (k := k) hγ0 hφ0 ha hC hR)
    (fun j => potential_nonneg hγ0 hφ0 (one_le_freq hR ha.le (j + k)))
    (shellFactor_pos ha k).le (wait_cost_le hγ hγ0 hφ hφ0 hi he ha hC hshift hR)

/-- H3 needs monotonicity and integrability, but no regular-growth exponent. -/
theorem h3 (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hfin : IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1))
    (ha : 1 < a) (hC : 1 ≤ C) (hshift : C ≤ a ^ k) :
    (∀ R ≥ 1, Summable (fun j => long γ φ (tail γ φ) R a C k j * ups γ R a C j /
      freq R a j)) ∧
    Tendsto (fun R => ∑' j, long γ φ (tail γ φ) R a C k j * ups γ R a C j /
      freq R a j) atTop (𝓝 0) := by
  have hs := fun R (hR : 1 ≤ R) => wait_cost_total hγ hγ0 hφ hφ0 hfin ha hC hshift hR
  refine ⟨fun R hR => (hs R hR).1, ?_⟩
  have hF : Tendsto (fun R => freq R a k) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact le_freq hR ha.le k
  have hp := potential_tendsto_zero (density_integrable hγ hγ0 hφ hφ0 hfin)
    (envelope_integrable hfin)
  have hu := (hp.comp hF).const_mul (shellFactor a k)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact tsum_nonneg (wait_cost_nonneg hγ0 hφ0 ha hC hR)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hs R hR).2

/-- Lemma 3.3 for the explicit sequences. The first conjunction gives
H1, H2 and the offset bound. The second gives H3 including summability.
The pointwise formulation of H2 ranges over the whole closed interval. -/
def Admissible (γ φ : ℝ → ℝ) (a C θ : ℝ) (k : ℕ) : Prop :=
  let U := fun R => ups γ R a C
  let S := fun R => short γ R a C
  let H := fun R => long γ φ (tail γ φ) R a C k
  (∀ᶠ R : ℝ in atTop,
    (∀ j : ℕ, 1 ≤ U R j ∧
      U R j ≤ U R (j + 1) ∧ U R (j + 1) ≤ a * U R j ∧
      S R j ≤ S R (j + 1) ∧ S R (j + 1) ≤ a ^ θ * S R j ∧
      S R j ≤ H R j ∧ H R j ≤ H R (j + 1) ∧
      (∀ x, 0 ≤ x → x ≤ C * freq R a j → 1 + γ x ≤ U R j) ∧
      U R j + Real.log (freq R a j) ^ 2 ≤ S R j) ∧
    (∀ l : ℕ, 1 ≤ l → ∀ n : ℝ, 1 ≤ n → n ≤ C * freq R a l →
      φ n ≤ Real.sqrt (tail γ φ (freq R a l)) * H R (l - 1))) ∧
  (∀ R ≥ 1, Summable (fun j => H R j * U R j / freq R a j)) ∧
  Tendsto (fun R => ∑' j, H R j * U R j / freq R a j) atTop (𝓝 0)

/-- The exact formulas from Lemma 3.3 work for each admissible offset. -/
theorem admissible (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hfin : IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1))
    (ha : 1 < a) (hC : 1 ≤ C) (hk : 1 ≤ k) (hshift : C ≤ a ^ (k - 1))
    (hθ : 0 < θ) (hθ' : θ < 1)
    (hregular : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    Admissible γ φ a C θ k := by
  have hi := density_integrable hγ hγ0 hφ hφ0 hfin
  refine ⟨growth_eventually hγ hγ0 hφ hφ0 (tail_antitone hγ0 hφ0 hi)
    (tail_pos hγ0 hφ0 hi) ha hC hk hshift hθ hθ' hregular, ?_⟩
  exact h3 hγ hγ0 hφ hφ0 hfin ha hC
    (hshift.trans (pow_le_pow_right₀ ha.le (Nat.sub_le k 1)))

/-- No extra positivity hypothesis on the original exponent is needed.
The replacement exponent and the shift are chosen once, before `R`. -/
theorem exists_admissible (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hfin : IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1))
    (ha : 1 < a) (hC : 1 ≤ C) (hθ : θ < 1)
    (hregular : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MonotoneOn (fun x : ℝ => x ^ t / (1 + γ x)) (Ici 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ C ≤ a ^ (k - 1) ∧ Admissible γ φ a C t k := by
  obtain ⟨t, ht, ht', hreg⟩ := positive_exponent hγ0 hθ hregular
  obtain ⟨k, hk, hshift⟩ := exists_shift ha C
  exact ⟨t, ht, ht', hreg, k, hk, hshift,
    admissible hγ hγ0 hφ hφ0 hfin ha hC hk hshift ht ht' hreg⟩

end Damping.Waits
