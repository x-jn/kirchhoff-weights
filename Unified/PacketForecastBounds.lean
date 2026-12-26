module

public import Unified.PacketForecastStep
public import Unified.PacketForecastProduct
public import Unified.ForecastBounds

@[expose] public section

/-!
# No first exit on any retained packet

A stopped step already bounds the new parameter. The signed
product is therefore controlled up to and including the candidate
exit node. The conclusion is pointwise on the entire closed ball.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster (Param Band Pair Packets)
open Finset MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {b : Scale σ r} {s t : State σ r} {i : ι} {p : Orbit ι}
    {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε F : ι → ℝ} {A B C δ M L : ℝ}


open Weights.Cluster (dampingRatio)
open Weights.Old (length Controlled)
open Cascade.Products (segment)
open Damping.Arcs (factor factor_nonneg)

variable {q₀ : Parameter} {V η : ℝ} {N W O I n u : ℕ}

theorem drift_lower (β : ℝ) (hm : 1 ≤ M) : M ≤ drift β M := by
  have h0 := zero_le_one.trans hm
  have ha := factor_nonneg h0 M
  have hb := changeCap_nonneg h0
  have hC : 1 ≤ M + factor M M ^ 2 := hm.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hA : M ≤ lossCap M := by
    unfold lossCap
    exact (le_mul_of_one_le_left h0 (by norm_num : (1:ℝ) ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) hC)
  unfold drift pace
  exact hA.trans (le_add_of_nonneg_right (by positivity))

theorem controlled (h : Data b M δ ε F)
    (hp : Guide b P K M δ L) (hq : Guide b Q K M δ L)
    (hL : 0 ≤ L) (hv : L * V ≤ 1) (hV : V ≤ 1)
    (hn : (N:ℝ) * (drift b.β M * δ) ≤ V)
    (hu : u ≤ N) (hmem : ∀ j ≤ u, params b P Q s n j ∈ K)
    (hvar : variation (params b P Q s n) u ≤ V)
    (hi : i ∈ b.old) (q : Band (σ i) (r i)) {v : ℕ} (hvu : v ≤ u) :
    Controlled (price M) (segment (fun j => advance (freq b q.val) (dampingRatio q.val)
      (orbitAt (fun x => (P x).period) (fun x => (Q x).period) (params b P Q s n) n j))
      v (u-v)) := by
  have hd := h.radius
  have hm := zero_le_one.trans h.one
  have hc : (u:ℝ)*(δ*M) ≤ 1 := by
    rw [mul_comm δ]
    exact (mul_le_mul (Nat.cast_le.mpr hu)
      (mul_le_mul_of_nonneg_right (drift_lower b.β h.one) hd) (by positivity)
      (by positivity)).trans (hn.trans hV)
  exact product (k := dampingRatio q.val) h.large hL (h.slow i hi q) (h.shear i hi q)
    (by rw [freq_mul_ratio (h.positive i hi q)]; exact h.oldDrag i hi q) hc
    hp.periods hq.periods hmem ((mul_le_mul_of_nonneg_left hvar hL).trans hv) hvu n

theorem square_bound (h : Data b M δ ε F)
    (hs : ∀ i ∈ b.old, ∀ q, length (s.z i q) ≤ ε i ^ 3) :
    ∀ i ∈ b.old, ∀ q, ‖s.z i q‖ ≤ ε i ^ 2 := by
  intro i hi q
  refine (norm_le_length _).trans ((hs i hi q).trans ?_)
  rw [pow_succ]
  exact mul_le_of_le_one_right (sq_nonneg _) (h.cutoff i hi)

theorem one_candidate (h : Data b M δ ε F)
    (hp : Guide b P K M δ L) (hq : Guide b Q K M δ L)
    (hL : 0 ≤ L) (hv : L * V ≤ 1) (hV : V ≤ 1)
    (hregion : ∀ x, ‖x - q₀‖ ≤ η → x ∈ K)
    (hinit : ‖view b s - q₀‖ + V ≤ η)
    (hsize : ∀ i ∈ b.old, ∀ q, price M * length (s.z i q) ≤ ε i ^ 3)
    (hn : (N:ℝ) * (drift b.β M * δ) ≤ V) (n : ℕ) :
    ∀ u ≤ N, (∀ i ∈ b.old, ∀ q, length ((trajectory b P Q s n u).z i q) ≤ ε i ^ 3) ∧
      ‖params b P Q s n u - q₀‖ ≤ η ∧ variation (params b P Q s n) u ≤ V := by
  have hd := mul_nonneg (drift_nonneg b.β (zero_le_one.trans h.one)) h.radius
  refine prevent_exit
    (fun u => ∀ i ∈ b.old, ∀ q, length ((trajectory b P Q s n u).z i q) ≤ ε i ^ 3)
    hd hn ?_ ?_ ?_
  · change ‖view b (trajectory b P Q s n 0) - q₀‖ + V ≤ η
    rwa [trajectory_zero]
  · intro u _ hs hu
    exact (next_bounds h hp hq (s := s) (n := n) (u := u)
      (hregion _ hu) (square_bound h hs)).2
  · intro u hu hu' hvar i hi q
    have hmem (j) (hj : j ≤ u) := hregion _ (hu' j hj)
    have hx := controlled h hp hq hL hv hV hn hu hmem hvar hi q (Nat.zero_le u)
    rw [Nat.sub_zero] at hx
    let T := fun j => advance (freq b q.val) (dampingRatio q.val)
      (orbitAt (fun x => (P x).period) (fun x => (Q x).period) (params b P Q s n) n j)
    have he := as_segment (T := T) (t := u) (z := fun j => (trajectory b P Q s n j).z i q)
      (fun j hj => trajectory_old hi P Q s n j (h.positive i hi q)
        ((mark_guide hp hq n j).regular _ (hmem j hj.le)))
    rw [trajectory_zero] at he
    rw [he]
    exact (hx.euclideanForward _).trans (hsize i hi q)

end Kirchhoff.Unified.Forecast.Packet
