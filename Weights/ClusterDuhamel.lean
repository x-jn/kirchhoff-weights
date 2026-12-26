module

public import Weights.ClusterBounds
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Frequency and coefficient differences, including the mixed difference

The forcings below come from subtracting the linear equations. In
particular the mixed forcing retains the cluster radius even when the
initial values on the two histories differ.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Finset Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {X Y V W : Trace E} {K L : Kernel E} {a d : ℕ → ℝ}
  {P Q Λ b : ℝ} {ω σ : Param} {z w : E}

/-- Uniform small change of frequency along one coefficient history. -/
theorem Solves.frequency (hx : Solves n K ω z X) (hy : Solves n K σ z Y)
    (hK : Controls n K a) (hω : ‖ω‖ ≤ Λ) (hσ : ‖σ‖ ≤ Λ)
    (hb : ‖ω - σ‖ ≤ b) (hz : ‖z‖ ≤ P) :
    Within n (X - Y) (b * cost n a * P * exp (Λ * cost n a) ^ 2) := by
  let R := P * exp (Λ * cost n a)
  have hY : Within n Y R := hy.bound hK hσ hz
  have hR := (norm_nonneg _).trans hY.2
  have hΛ := (norm_nonneg ω).trans hω
  have hb0 := (norm_nonneg (ω-σ)).trans hb
  let J : Trace E := fun i t => K i t ω (X i t) - K i t σ (Y i t)
  have hj {i : ℕ} (hi : i < n) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
      ‖J i t‖ ≤ Λ * a i * ‖(X - Y) i t‖ + b * a i * R := by
    have hi' := hK i hi t ht
    have heq : J i t = K i t ω ((X - Y) i t) + K i t (ω - σ) (Y i t) := by
      simp only [J, Pi.sub_apply, map_sub, FunLike.coe_sub]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (op_param_bound hω hi' le_rfl)
      (op_param_bound hb hi' (hY.1 i hi t (Ico_subset_Icc_self ht))))
  have h0 : ‖(X - Y) 0 0‖ ≤ 0 := by simp [hx.init, hy.init]
  have ht := linked_gronwall (X' := J) (a := fun i => Λ * a i) (d := fun i => b * a i * R)
    (hx.toLinked.sub hy.toLinked)
    (fun i hi t hit => (hx.ode i hi t hit).sub (hy.ode i hi t hit))
    (fun i hi => mul_nonneg hΛ (hK.nonneg i hi))
    (fun i hi => mul_nonneg (mul_nonneg hb0 (hK.nonneg i hi)) hR)
    h0 (fun _ hi _ hit => hj hi hit)
  refine ht.mono (le_of_eq ?_)
  simp only [cost, ← sum_mul, ← mul_sum, R]
  ring

/-- Dependence on the path, including a change of initial pair. -/
theorem Solves.coefficient (hx : Solves n K σ z X) (hy : Solves n L σ w Y)
    (hK : Controls n K a) (hL : Controls n L a) (hd : Controls n (K - L) d)
    (hσ : ‖σ‖ ≤ Λ) (hw : ‖w‖ ≤ P) (hz : ‖z - w‖ ≤ Q) :
    Within n (X - Y)
      ((Q + Λ * cost n d * (P * exp (Λ * cost n a))) * exp (Λ * cost n a)) := by
  let R := P * exp (Λ * cost n a)
  have hY : Within n Y R := hy.bound hL hσ hw
  have hR := (norm_nonneg _).trans hY.2
  have hΛ := (norm_nonneg σ).trans hσ
  let J : Trace E := fun i t => K i t σ (X i t) - L i t σ (Y i t)
  have hj {i : ℕ} (hi : i < n) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
      ‖J i t‖ ≤ Λ * a i * ‖(X - Y) i t‖ + Λ * d i * R := by
    have heq : J i t = K i t σ ((X - Y) i t) + (K - L) i t σ (Y i t) := by
      simp only [J, Pi.sub_apply, map_sub, FunLike.coe_sub]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (op_param_bound hσ (hK i hi t ht) le_rfl)
      (op_param_bound hσ (hd i hi t ht) (hY.1 i hi t (Ico_subset_Icc_self ht))))
  have h0 : ‖(X - Y) 0 0‖ ≤ Q := by simpa only [Pi.sub_apply, hx.init, hy.init] using hz
  have ht := linked_gronwall (X' := J) (a := fun i => Λ * a i) (d := fun i => Λ * d i * R)
    (hx.toLinked.sub hy.toLinked)
    (fun i hi t hit => (hx.ode i hi t hit).sub (hy.ode i hi t hit))
    (fun i hi => mul_nonneg hΛ (hK.nonneg i hi))
    (fun i hi => mul_nonneg (mul_nonneg hΛ (hd.nonneg i hi)) hR)
    h0 (fun _ hi _ hit => hj hi hit)
  simpa only [cost, ← sum_mul, ← mul_sum, R] using ht

private theorem mixed_rhs {A B : Family E} {x y v u : E} :
    (A ω x - A σ y) - (B ω v - B σ u) =
    A ω ((x - y) - (v - u)) +
      ((A - B) ω (v - u) + A (ω - σ) (y - u) + (A - B) (ω - σ) u) := by
  simp only [Pi.sub_apply, map_sub, FunLike.coe_sub]
  abel

/-- A scalar simplification for the three Duhamel terms. -/
private theorem mixed_exp {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hΛ : 0 ≤ Λ) (hb : 0 ≤ b) :
    (Λ * D * (b * A * P * exp (Λ * A) ^ 2) +
     b * A * ((Q + Λ * D * (P * exp (Λ * A))) * exp (Λ * A)) +
     b * D * (P * exp (Λ * A))) * exp (Λ * A) ≤
      b * (A * Q + P * D) * exp (5 * (Λ * A)) := by
  have ht := mul_nonneg hΛ ha
  have haux : 1 + 2 * (Λ * A) * exp (Λ * A) ≤ exp (3 * (Λ * A)) := by
    rw [show 3 * (Λ * A) = 2 * (Λ * A) + (Λ * A) by ring, exp_add]
    calc
      _ ≤ (2 * (Λ * A) + 1) * exp (Λ * A) := by linarith [one_le_exp ht]
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
  have hthree := Real.one_le_exp (show 0 ≤ 3 * (Λ * A) by positivity)
  calc
    _ = b * (A * Q * 1 + P * D * (1 + 2 * (Λ * A) * exp (Λ * A))) * exp (Λ * A) ^ 2 := by ring
    _ ≤ b * (A * Q * exp (3 * (Λ * A)) + P * D * exp (3 * (Λ * A))) * exp (Λ * A) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hthree (mul_nonneg ha hq))
          (mul_le_mul_of_nonneg_left haux (mul_nonneg hp hd))) hb) (sq_nonneg _)
    _ = _ := by
      rw [show 5 * (Λ * A) = 3 * (Λ * A) + ((Λ * A) + (Λ * A)) by ring,
        exp_add, exp_add (Λ * A)]
      ring

/-- Mixed difference across two frequencies in one cluster and two
coefficient histories. Each of the two initial values is constant across
the cluster. The factor `b` multiplies both errors. -/
theorem Solves.mixed (hx : Solves n K ω z X) (hy : Solves n K σ z Y)
    (hv : Solves n L ω w V) (hu : Solves n L σ w W)
    (hK : Controls n K a) (hL : Controls n L a) (hd : Controls n (K - L) d)
    (hω : ‖ω‖ ≤ Λ) (hσ : ‖σ‖ ≤ Λ) (hb : ‖ω - σ‖ ≤ b)
    (hw : ‖w‖ ≤ P) (hz : ‖z - w‖ ≤ Q) :
    Within n ((X - Y) - (V - W))
      (b * (cost n a * Q + P * cost n d) * exp (5 * (Λ * cost n a))) := by
  let R := P * exp (Λ * cost n a)
  let S := b * cost n a * P * exp (Λ * cost n a) ^ 2
  let T := (Q + Λ * cost n d * R) * exp (Λ * cost n a)
  have hW : Within n W R := hu.bound hL hσ hw
  have hVW : Within n (V - W) S := hv.frequency hu hL hω hσ hb hw
  have hYW : Within n (Y - W) T := hy.coefficient hu hK hL hd hσ hw hz
  have hR := (norm_nonneg _).trans hW.2
  have hS := (norm_nonneg _).trans hVW.2
  have hT := (norm_nonneg _).trans hYW.2
  have hΛ := (norm_nonneg ω).trans hω
  have hb0 := (norm_nonneg (ω-σ)).trans hb
  let J : Trace E := fun i t =>
    (K i t ω (X i t) - K i t σ (Y i t)) -
    (L i t ω (V i t) - L i t σ (W i t))
  let U := (X - Y) - (V - W)
  let f := fun i => Λ * d i * S + b * a i * T + b * d i * R
  have hj {i : ℕ} (hi : i < n) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
      ‖J i t‖ ≤ Λ * a i * ‖U i t‖ + f i := by
    have ht' := Ico_subset_Icc_self ht
    unfold J
    rw [mixed_rhs]
    exact (norm_add_le _ _).trans (add_le_add (op_param_bound hω (hK i hi t ht) le_rfl)
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          (op_param_bound hω (hd i hi t ht) (hVW.1 i hi t ht'))
          (op_param_bound hb (hK i hi t ht) (hYW.1 i hi t ht'))))
        (op_param_bound hb (hd i hi t ht) (hW.1 i hi t ht')))))
  have h0 : ‖U 0 0‖ ≤ 0 := by simp [U, hx.init, hy.init, hv.init, hu.init]
  have hf (i : ℕ) (hi : i < n) : 0 ≤ f i := by
    have ha := hK.nonneg i hi
    have hd' := hd.nonneg i hi
    unfold f
    positivity
  have ht := linked_gronwall (X' := J) (a := fun i => Λ * a i) (d := f)
    ((hx.toLinked.sub hy.toLinked).sub (hv.toLinked.sub hu.toLinked))
    (fun i hi t hit =>
      ((hx.ode i hi t hit).sub (hy.ode i hi t hit)).sub
        ((hv.ode i hi t hit).sub (hu.ode i hi t hit)))
    (fun i hi => mul_nonneg hΛ (hK.nonneg i hi)) hf h0
    (fun _ hi _ hit => hj hi hit)
  refine ht.mono ?_
  simp only [cost, f, sum_add_distrib, ← sum_mul, ← mul_sum, zero_add]
  exact mixed_exp hK.cost_nonneg hd.cost_nonneg ((norm_nonneg _).trans hw)
    ((norm_nonneg _).trans hz) hΛ hb0

end Kirchhoff.Weights.Cluster
