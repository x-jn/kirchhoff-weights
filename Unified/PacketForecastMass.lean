module

public import Weights.ClusterForecast
public import Unified.ForecastDrift

@[expose] public section

/-!
# Drift of the integrated squares of old packets

The post-step square is estimated by a single period from its
source. There is no smallness condition on the post-step state.
All sums use only the finite set of retained labels.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster (Param Band Pair Packets)
open Finset MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {b : Scale σ r} {s t : State σ r} {i : ι} {p : Orbit ι}
    {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε F : ι → ℝ} {A B C δ M L : ℝ}


variable {x y : Packets σ r}

theorem component_nonneg (b : Scale σ r) (f : Pair → ℝ) (x : Packets σ r) :
    0 ≤ component b f x :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem component_le (f : Pair → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖)
    (hx : ∀ i ∈ b.old, ∀ q, ‖x i q‖ ≤ B * ε i ^ 2)
    (he : ∑ i ∈ b.old, ε i ^ 4 ≤ 1) : component b f x ≤ B ^ 2 := by
  calc
    _ ≤ ∑ i ∈ b.old, B ^ 2 * ε i ^ 4 := by
      refine sum_le_sum fun i hi => ?_
      have hh : ∀ q, ‖f (x i q) ^ 2‖ ≤ B ^ 2 * ε i ^ 4 := by
        intro q
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := pow_le_pow_left₀ (abs_nonneg _) ((hf _).trans (hx i hi q)) 2
        rw [sq_abs, mul_pow, ← pow_mul] at h
        exact h
      refine le_trans (le_abs_self _) ?_
      rw [← Real.norm_eq_abs]
      simpa using norm_integral_le_of_norm_le_const
        (μ := b.ν i) (f := fun q => f (x i q)^2) (Filter.Eventually.of_forall hh)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (sq_nonneg _) he

theorem component_change (f : Pair → ℝ) (hc : Continuous f) (hf : ∀ z, |f z| ≤ ‖z‖)
    (hf' : ∀ z w, f z - f w = f (z-w)) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : ∀ i ∈ b.old, ∀ q, ‖x i q‖ ≤ B * ε i ^ 2)
    (hy : ∀ i ∈ b.old, ∀ q, ‖y i q‖ ≤ ε i ^ 2)
    (hΔ : ∀ i ∈ b.old, ∀ q, ‖x i q - y i q‖ ≤ C * F i * ε i ^ 2)
    (he : ∑ i ∈ b.old, F i * ε i ^ 4 ≤ δ) :
    |component b f x - component b f y| ≤ ((B+1)*C) * δ := by
  unfold component
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (show 0 ≤ (B+1)*C by positivity))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have hI (z : Packets σ r) : Integrable (fun q => f (z i q)^2) (b.ν i) :=
    Weights.Cluster.integrable_curve (b.ν i)
      ⟨_,(hc.comp (z i).continuous).pow 2⟩
  rw [← integral_sub (hI x) (hI y),← Real.norm_eq_abs]
  have hh (q) : ‖f (x i q)^2 - f (y i q)^2‖ ≤ (B+1)*C*(F i*ε i^4) := by
    rw [Real.norm_eq_abs,sq_sub_sq, abs_mul, hf']
    have h := (abs_add_le _ _).trans (add_le_add ((hf _).trans (hx i hi q))
      ((hf _).trans (hy i hi q)))
    exact (mul_le_mul h ((hf _).trans (hΔ i hi q)) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  simpa using norm_integral_le_of_norm_le_const
    (μ := b.ν i) (f := fun q => f (x i q)^2 - f (y i q)^2) (Filter.Eventually.of_forall hh)

theorem parameter_step (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h0 : ∀ i ∈ b.old, ∀ q, ‖s.z i q‖ ≤ ε i ^ 2)
    (h1 : ∀ i ∈ b.old, ∀ q, ‖t.z i q‖ ≤ B * ε i ^ 2)
    (hΔ : ∀ i ∈ b.old, ∀ q, ‖t.z i q - s.z i q‖ ≤ C * F i * ε i ^ 2)
    (hs : ∑ i ∈ b.old, ε i ^ 4 ≤ 1)
    (hρ : ∑ i ∈ b.old, F i * ε i ^ 4 ≤ δ)
    (hE : |t.energy-s.energy| ≤ A*δ) :
    ‖view b t - view b s‖ ≤ pace b.β A B C * δ := by
  have hX : |component b Prod.fst t.z| ≤ 1 + B^2 := by
    rw [abs_of_nonneg (component_nonneg ..)]
    exact (component_le _ fst_le h1 hs).trans (le_add_of_nonneg_left zero_le_one)
  have hY : |component b Prod.fst s.z| ≤ 1 + B^2 := by
    rw [abs_of_nonneg (component_nonneg ..)]
    have hh := component_le Prod.fst fst_le (B := 1) (x := s.z) (by simpa using h0) hs
    rw [one_pow] at hh
    exact hh.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hΔX := component_change Prod.fst continuous_fst fst_le (fun _ _ => rfl)
    hB hC h1 h0 hΔ hρ
  have hΔV := component_change Prod.snd continuous_snd snd_le (fun _ _ => rfl)
    hB hC h1 h0 hΔ hρ
  exact (values_change hX hY).trans ((add_le_add (add_le_add hE hΔV)
    (mul_le_mul_of_nonneg_left hΔX (by positivity))).trans_eq (by unfold pace; ring))

end Kirchhoff.Unified.Forecast.Packet
