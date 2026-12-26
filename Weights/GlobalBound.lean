module

public import Weights.GlobalBoundEnergy
public import Weights.GlobalLevels

/-!
# Control of Galerkin solutions for arbitrary divergent monotone weights

The conserved Hamiltonian controls frequencies below the current level.
Above that level the original exponential weight pays the entire growth
of each mode. The constants are chosen before the Galerkin cutoff.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory
namespace Galerkin
variable {φ : ℝ → ℝ} {r : ℝ} {a b : ℕ → ℝ} {N : ℕ}

/-- Contribution of one mode to the weighted energy of the given data. -/
def input (φ : ℝ → ℝ) (r : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (r * φ (freq n)) * freq n * (a n ^ 2 + b n ^ 2)

theorem input_nonneg (n : ℕ) : 0 ≤ input φ r a b n :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (freq_pos _).le)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem input_dom (hnn : ∀ x ∈ Ici (1:ℝ), 0 ≤ φ x) (hr : 0 < r) (n : ℕ) :
    a n ^ 2 + b n ^ 2 ≤ input φ r a b n := by
  have hf : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hr.le (hnn _ hf))) hf)

theorem sum_input_le (hd : WeightedEnergy φ r a b) (N : ℕ) :
    (∑ i : Fin N, input φ r a b i) ≤ ∑' n, input φ r a b n := by
  have h : Summable (input φ r a b) := hd
  rw [Fin.sum_univ_eq_sum_range (input φ r a b)]
  exact h.sum_le_tsum _ (fun n _ => input_nonneg n)

theorem sum_initial_le (hnn : ∀ x ∈ Ici (1:ℝ), 0 ≤ φ x) (hr : 0 < r)
    (hd : WeightedEnergy φ r a b) (N : ℕ) :
    (∑ i : Fin N, (a i ^ 2 + b i ^ 2)) ≤ ∑' n, input φ r a b n :=
  (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => input_dom (a := a) (b := b) hnn hr (i : ℕ)).trans
    (sum_input_le hd N)

/-- Hamiltonian conservation on the actual unforced flow gives a common bound. -/
theorem uniform_energy (P : ℝ) (hP : (∑ i : Fin N, (a i ^ 2 + b i ^ 2)) ≤ P)
    (t : ℝ) : Modal.energy 1 (trunc a b N t) ≤ P + P^2/2 := by
  rw [trunc, Modal.energy_flow]
  simp only [Modal.energy, one_mul]
  rw [Finset.sum_add_distrib] at hP
  have ha : 0 ≤ ∑ i : Fin N, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i : Fin N, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := pow_le_pow_left₀ ha ((le_add_of_nonneg_right hb).trans hP) 2
  linarith only [hs, hP]

theorem initial_e_le (P : ℝ) (hP : (∑ i : Fin N, (a i ^ 2 + b i ^ 2)) ≤ P)
    (i : Fin N) :
    e (trunc a b N 0) i ≤ (1 + P) * (a i ^ 2 + b i ^ 2) := by
  rw [e, trunc, Modal.flow_zero, Modal.coeff]
  rw [Finset.sum_add_distrib] at hP
  have ha : 0 ≤ ∑ i : Fin N, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i : Fin N, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hap := (le_add_of_nonneg_right hb).trans hP
  have hp := ha.trans hap
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right hap (sq_nonneg (a i)),
    mul_nonneg hp (sq_nonneg (b i))]

theorem e_le (P : ℝ) (hP : (∑ i : Fin N, (a i ^ 2 + b i ^ 2)) ≤ P)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    e (trunc a b N t) i ≤ Real.exp (clock a b N t) * ((1 + P) * (a i ^ 2 + b i ^ 2)) :=
  (e_le_exp a b N ht i).trans
    (mul_le_mul_of_nonneg_left (initial_e_le P hP i) (Real.exp_pos _).le)

/-- Pointwise split, with no division by an energy and no inverse weight. -/
theorem split (hmono : MonotoneOn φ (Ici 1)) (hr : 0 < r)
    {P : ℝ} (hp : 0 ≤ P) (hP : (∑ i : Fin N, (a i ^ 2 + b i ^ 2)) ≤ P)
    {t : ℝ} (ht : 0 ≤ t) {A : ℝ} (hA : 1 ≤ A) (hD : clock a b N t ≤ r * φ A)
    (i : Fin N) :
    freq i * e (trunc a b N t) i ≤ A * e (trunc a b N t) i + (1 + P) * input φ r a b i := by
  rcases le_total (freq i) A with h | h
  · exact (mul_le_mul_of_nonneg_right h (e_nonneg _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (input_nonneg _)))
  · have hφ := hmono hA (hA.trans h) h
    have hexp := Real.exp_monotone (hD.trans (mul_le_mul_of_nonneg_left hφ hr.le))
    refine le_add_of_nonneg_of_le
      (mul_nonneg (zero_le_one.trans hA) (e_nonneg _ _)) ?_
    calc
      _ ≤ freq i * (Real.exp (r * φ (freq i)) * ((1 + P) * (a i ^ 2 + b i ^ 2))) :=
        mul_le_mul_of_nonneg_left
          ((e_le P hP ht i).trans (mul_le_mul_of_nonneg_right hexp (by positivity)))
            (freq_pos _).le
      _ = _ := by rw [input]; ring

def cost (P : ℝ) : ℝ := 2 * (P + P^2/2) + (1 + P) * P + 1

/-- The coefficient in the level-crossing estimate is uniform in the number of modes. -/
theorem first_le (hmono : MonotoneOn φ (Ici 1)) (hr : 0 < r)
    {P : ℝ} (hp : 0 ≤ P) (hP : (∑ i : Fin N, (a i ^ 2 + b i ^ 2)) ≤ P)
    (hi : (∑ i : Fin N, input φ r a b i) ≤ P)
    {t : ℝ} (ht : 0 ≤ t) {A : ℝ} (hA : 1 ≤ A) (hD : clock a b N t ≤ r * φ A) :
    first (trunc a b N t) ≤ cost P * A := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => split hmono hr hp hP ht hA hD i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  refine hsum.trans ?_
  have he := (sum_e_le (trunc a b N t)).trans
    (mul_le_mul_of_nonneg_left (uniform_energy P hP t) (by norm_num))
  have ha := zero_le_one.trans hA
  have h1 := mul_le_mul_of_nonneg_left he ha
  have h2 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 + P by positivity)
  have h3 := le_mul_of_one_le_right (show 0 ≤ (1 + P) * P by positivity) hA
  unfold cost
  linarith only [ha, h1, h2, h3]

end Galerkin

open Galerkin

/-- The same finite-time multiplier works for every Galerkin cutoff and
every mode. No strict increase or regularity of the weight is imposed. -/
theorem controlled {φ : ℝ → ℝ} {r : ℝ} {a b : ℕ → ℝ}
    (hnn : ∀ x ∈ Ici (1:ℝ), 0 ≤ φ x) (hmono : MonotoneOn φ (Ici 1))
    (hdiv : ¬ IntegrableOn (fun x => φ x / x^2) (Ici (1:ℝ)))
    (hr : 0 < r) (hd : WeightedEnergy φ r a b) : Controlled a b := by
  intro T hT
  let P := ∑' n, input φ r a b n
  have hp : 0 ≤ P := tsum_nonneg (fun _ => input_nonneg _)
  have hc : 0 < cost P := by unfold cost; positivity
  obtain ⟨L, hL⟩ := globalLevels_bound hnn hmono hdiv hr hc hT
  refine ⟨Real.exp L * (1 + P), by positivity, ?_⟩
  intro N t ht n
  have hP := sum_initial_le hnn hr hd N
  have hbound : clock a b N t ≤ L := by
    refine hL _ (clock_zero a b N) ?_ ((clock_mono a b N).monotoneOn _) ?_ t ht
    · exact (continuous_iff_continuousAt.mpr fun s =>
        (clock_deriv a b N s).continuousAt).continuousOn
    · intro s hs
      exact ⟨_, clock_deriv a b N s, fun _ hA hD =>
        first_le hmono hr hp hP (sum_input_le hd N) hs.1.le hA hD⟩
  by_cases hn : n < N
  · rw [tx, tv, dite_eq_left hn, dite_eq_left hn, mul_assoc]
    apply (pair_le (trunc a b N t) ⟨n, hn⟩).trans
    exact (e_le P hP ht.1 ⟨n, hn⟩).trans
      (mul_le_mul_of_nonneg_right (Real.exp_monotone hbound) (by positivity))
  · rw [tx, tv, dite_eq_right hn, dite_eq_right hn]
    norm_num
    positivity

end Kirchhoff.Weights
