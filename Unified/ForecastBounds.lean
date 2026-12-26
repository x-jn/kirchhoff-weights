module

public import Unified.ForecastStep
public import Unified.ForecastExit
public import Weights.OldPlane

@[expose] public section

/-!
# All cuts of one auxiliary calculation

The energy and parameter estimates at a possible exit use source
values only. The elliptic comparison then gives the improved cubic
bound in the Euclidean norm at that very node.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Weights.Old Cascade.Directions Finset

theorem norm_le_length (x : ℝ × ℝ) : ‖x‖ ≤ length x := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply, norm_asPair_symm] using
    asPair_bound (asPair.symm x)

variable {ι : Type*} {b : Scale ι} {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε : ι → ℝ} {M r L V η : ℝ} {s : State ι} {q₀ : Parameter} {N A W B : ℕ}

theorem square_bound (h : Data b M r ε) (hs : ∀ i ∈ b.old, length (s.z i) ≤ ε i ^ 3) :
    ∀ i ∈ b.old, ‖s.z i‖ ≤ ε i ^ 2 := by
  intro i hi
  refine (norm_le_length _).trans ((hs i hi).trans ?_)
  rw [pow_succ]
  exact mul_le_of_le_one_right (sq_nonneg _) (h.cutoff i hi)

theorem one_candidate (h : Data b M r ε) (hp : Guide b P K M r L) (hq : Guide b Q K M r L)
    (hL : 0 ≤ L) (hv : L * V ≤ 1)
    (hregion : ∀ x, ‖x - q₀‖ ≤ η → x ∈ K)
    (hinit : ‖view b s - q₀‖ + V ≤ η)
    (hsize : ∀ i ∈ b.old, multiplier M * length (s.z i) ≤ ε i ^ 3)
    (hn : (N:ℝ) * (drift b.β M * r) ≤ V) (n : ℕ) :
    ∀ u ≤ N, (∀ i ∈ b.old, length ((trajectory b P Q s n u).z i) ≤ ε i ^ 3) ∧
      ‖params b P Q s n u - q₀‖ ≤ η ∧ variation (params b P Q s n) u ≤ V := by
  have hd := mul_nonneg (drift_nonneg b.β (zero_le_one.trans h.one)) h.radius
  refine prevent_exit (fun u => ∀ i ∈ b.old, length ((trajectory b P Q s n u).z i) ≤ ε i ^ 3)
    hd hn ?_ ?_ ?_
  · change ‖view b (trajectory b P Q s n 0) - q₀‖ + V ≤ η
    rwa [trajectory_zero]
  · intro u _ hs hu
    exact (next_bounds h hp hq (s := s) (n := n) (u := u)
      (hregion _ hu) (square_bound h hs)).2.2
  · intro u _ hu hu' i hi
    have hx := through_flight (q := params b P Q s n) (f := n) (t := u)
      (z := fun t => (trajectory b P Q s n t).z i)
      h.large hL (h.slow i hi) (h.shear i hi) (h.tilt i hi)
      hp.periods hq.periods (fun t ht => hregion _ (hu t ht))
      ((mul_le_mul_of_nonneg_left hu' hL).trans hv)
      (fun t _ => trajectory_old hi P Q s n t)
    rw [trajectory_zero] at hx
    exact hx.2.trans (hsize i hi)

structure Prediction (b : Scale ι) (P Q : Parameter → Orbit ι)
    (s : State ι) (A W B : ℕ) (q₀ : Parameter) (M r V η : ℝ) (ε : ι → ℝ) : Prop where
  paths : Window A W B q₀ (drift b.β M * r) V η (natural b P s) (params b P Q s)
  pairs : ∀ n ∈ Icc A (A+W), ∀ u ≤ n+1+B, ∀ i ∈ b.old,
    length ((trajectory b P Q s n u).z i) ≤ ε i ^ 3
  cost : ∀ n ∈ Icc A (A+W), ∀ u < n+1+B,
    0 ≤ forecastLoss b P Q s n u ∧ forecastLoss b P Q s n u ≤ lossCap M * r

theorem predictions (h : Data b M r ε) (hp : Guide b P K M r L) (hq : Guide b Q K M r L)
    (hL : 0 ≤ L) (hv : L * V ≤ 1)
    (hregion : ∀ x, ‖x - q₀‖ ≤ η → x ∈ K)
    (hinit : ‖view b s - q₀‖ + V ≤ η)
    (hsize : ∀ i ∈ b.old, multiplier M * length (s.z i) ≤ ε i ^ 3)
    (hn : ((A+W+1+B:ℕ):ℝ) * (drift b.β M * r) ≤ V) :
    Prediction b P Q s A W B q₀ M r V η ε := by
  have hc (n : ℕ) (hn' : n ∈ Icc A (A+W)) (u : ℕ) (hu : u ≤ n+1+B) :=
    one_candidate h hp hq hL hv hregion hinit hsize hn n u
      (by have := (mem_Icc.mp hn').2; omega)
  have hs (n : ℕ) (hn' : n ∈ Icc A (A+W)) (u : ℕ) (hu : u < n+1+B) :=
    next_bounds h hp hq (s := s) (n := n) (u := u)
      (hregion _ (hc n hn' u hu.le).2.1) (square_bound h (hc n hn' u hu.le).1)
  refine ⟨?_, fun n hn' u hu => (hc n hn' u hu).1, fun n hn' u hu =>
    ⟨(hs n hn' u hu).1, (hs n hn' u hu).2.1⟩⟩
  exact window (fun n hn' u hu => (hc n hn' u hu).2.1)
    (fun n hn' u hu => (hs n hn' u hu).2.2)
    (fun n hn' u hu => (hc n hn' u hu).2.2)

end Kirchhoff.Unified.Forecast
