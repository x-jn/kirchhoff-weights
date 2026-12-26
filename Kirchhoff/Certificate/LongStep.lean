module

public import Kirchhoff.Certificate.Majorant

@[expose] public section

/-!
# Euclidean majorants for longer real Taylor steps

Energy bounds the Euclidean norm of the base position by one. Keeping this
norm in every Cauchy product removes a dimension factor, and the linear
weight `k+1` compensates for differentiating a cubic nonlinearity. The
slack between `31/256` and `1/8` then absorbs the linear weight uniformly.
-/

noncomputable section

namespace Kirchhoff.Certificate.LongStep

open Majorant Finset

def H : ℝ := 3/64
def R : ℝ := 31/256

theorem H_eq : H = 3/64 := rfl
theorem H_pos : 0 < H := by norm_num [H]
theorem R_pos : 0 < R := by norm_num [R]

/-- Euclidean length of a coefficient pair. -/
def L (x y : ℝ) : ℝ := Real.sqrt (x^2 + y^2)

theorem L_nonneg (x y : ℝ) : 0 ≤ L x y := Real.sqrt_nonneg _

theorem L_sq (x y : ℝ) : L x y ^ 2 = x^2 + y^2 := Real.sq_sqrt (by positivity)

theorem L_le {x y a : ℝ} (ha : 0 ≤ a) (h : x^2 + y^2 ≤ a^2) : L x y ≤ a :=
  (sq_le_sq₀ (L_nonneg _ _) ha).mp ((L_sq _ _).le.trans h)

theorem L_fst (x y : ℝ) : |x| ≤ L x y := by
  rw [← sq_le_sq₀ (abs_nonneg _) (L_nonneg _ _), sq_abs, L_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem L_snd (x y : ℝ) : |y| ≤ L x y := by
  rw [← sq_le_sq₀ (abs_nonneg _) (L_nonneg _ _), sq_abs, L_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem L_dot (x y u v : ℝ) : |x*u+y*v| ≤ L x y * L u v := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (L_nonneg _ _) (L_nonneg _ _)),
    sq_abs, mul_pow, L_sq, L_sq]
  nlinarith only [sq_nonneg (x*v-y*u)]

theorem L_add (x y u v : ℝ) : L (x+u) (y+v) ≤ L x y + L u v := by
  apply L_le (add_nonneg (L_nonneg _ _) (L_nonneg _ _))
  rw [add_sq (L x y), L_sq, L_sq]
  nlinarith only [(le_abs_self _).trans (L_dot x y u v)]

theorem L_sum (x y : ℕ → ℝ) (n : ℕ) :
    L (∑ i ∈ range n, x i) (∑ i ∈ range n, y i) ≤ ∑ i ∈ range n, L (x i) (y i) := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    simp only [sum_range_succ]
    exact (L_add _ _ _ _).trans (add_le_add ih le_rfl)

theorem L_scale (a x y : ℝ) : L (a*x) (a*y) ≤ |a| * L x y := by
  apply L_le (mul_nonneg (abs_nonneg _) (L_nonneg _ _))
  rw [mul_pow |a|, sq_abs, L_sq, mul_pow, mul_pow, mul_add]

/-- Scalar product of two vector series in degree `k`. -/
theorem dot_bound {x y u v : ℕ → ℝ} (p q : ℕ → ℝ) {k : ℕ}
    (hx : ∀ i ≤ k, L (x i) (y i) ≤ p i * R^i)
    (hu : ∀ i ≤ k, L (u i) (v i) ≤ q i * R^i) :
    |conv x u k + conv y v k| ≤ (∑ i ∈ range (k+1), p i * q (k-i)) * R^k := by
  rw [conv, conv, ← sum_add_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have h := mem_range_succ_iff.mp hi
  calc
    _ ≤ _ := L_dot _ _ _ _
    _ ≤ p i * R^i * (q (k-i) * R^(k-i)) :=
      mul_le_mul (hx i h) (hu _ (Nat.sub_le _ _))
        (L_nonneg _ _) ((L_nonneg _ _).trans (hx i h))
    _ = _ := by rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le h]

/-- Scalar times vector in degree `k`. -/
theorem product_bound {c x y : ℕ → ℝ} (p q : ℕ → ℝ) {k : ℕ}
    (hc : ∀ i ≤ k, |c i| ≤ p i * R^i)
    (hx : ∀ i ≤ k, L (x i) (y i) ≤ q i * R^i) :
    L (conv c x k) (conv c y k) ≤ (∑ i ∈ range (k+1), p i * q (k-i)) * R^k := by
  rw [conv, conv, sum_mul]
  refine (L_sum _ _ _).trans (sum_le_sum ?_)
  intro i hi
  have h := mem_range_succ_iff.mp hi
  calc
    _ ≤ _ := L_scale _ _ _
    _ ≤ p i * R^i * (q (k-i) * R^(k-i)) :=
      mul_le_mul (hc i h) (hx _ (Nat.sub_le _ _))
        (L_nonneg _ _) ((abs_nonneg _).trans (hc i h))
    _ = _ := by rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le h]

/-- A single coefficient limit for all integration degrees through 42. -/
theorem integrand_bound {x y w : ℕ → ℝ} (k : ℕ) (hk : k ≤ 42)
    (hx : ∀ j, |x j| ≤ (1/8)^j) (hy : ∀ j, |y j| ≤ (1/8)^j)
    (hw : ∀ j, |w j| ≤ (1/8)^j) :
    |conv (stiffJet (1/2000) x y) (conv w w) k| ≤ 2^18 * (1/8)^k := by
  have h := Majorant.integral_product (k := k) (fun i _ => hx i)
    (fun i _ => hy i) (fun i _ => hw i)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h₁ : (k:ℝ) ≤ 42 := by exact_mod_cast hk
  have h₂ : tetra k ≤ tetra 42 := by
    unfold tetra
    push_cast
    gcongr
  norm_num [tetra] at h₂ ⊢
  linarith

private def p (i : ℕ) : ℝ := ((i:ℝ)+1) + if i = 0 then 1/2000 else 0

private theorem stiff_bound {x y : ℕ → ℝ} {k : ℕ}
    (hx : ∀ i ≤ k, L (x i) (y i) ≤ R^i) :
    |stiffJet (1/2000) x y k| ≤ p k * R^k := by
  have hβ : |(if k = 0 then 1/2000 else 0 : ℝ)| =
      (if k = 0 then 1/2000 else 0 : ℝ) * R^k := by
    by_cases hk : k = 0
    · subst k
      norm_num
    · simp [hk]
  rw [stiffJet, p, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ hβ.le)
  simpa only [one_mul, mul_one, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] using
    dot_bound (x := x) (y := y) (u := x) (v := y) (k := k)
      (fun _ => 1) (fun _ => 1) (by simpa only [one_mul] using hx)
      (by simpa only [one_mul] using hx)

def dc (γ : ℝ) (x y u v : ℕ → ℝ) (k : ℕ) : ℝ :=
  γ * (conv x u k + conv y v k)

private theorem dc_bound {x y u v : ℕ → ℝ} {γ A : ℝ} {k : ℕ}
    (hγ : |γ| ≤ 2) (hx : ∀ i ≤ k, L (x i) (y i) ≤ R^i)
    (hu : ∀ i ≤ k, L (u i) (v i) ≤ A * ((i:ℝ)+1) * R^i) :
    |dc γ x y u v k| ≤ 2 * A * tri k * R^k := by
  have h := dot_bound (x := x) (y := y) (u := u) (v := v)
    (fun _ => 1) (fun i => A * ((i:ℝ)+1)) (by simpa only [one_mul] using hx) hu
  have flip : ∑ i ∈ range (k+1), (((k-i:ℕ):ℝ)+1) = tri k :=
    (sum_range_reflect (fun i => (i:ℝ)+1) (k+1)).trans (sum_tri k)
  simp only [one_mul, ← mul_sum, flip] at h
  rw [dc, abs_mul]
  exact (mul_le_mul hγ h (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))

private theorem base_product {x y : ℕ → ℝ} {k : ℕ}
    (hx : ∀ i ≤ k, L (x i) (y i) ≤ R^i) :
    L (conv (stiffJet (1/2000) x y) x k) (conv (stiffJet (1/2000) x y) y k) ≤
      (tri k + 1/2000) * R^k := by
  have h := product_bound (c := stiffJet (1/2000) x y) (x := x) (y := y) (k := k)
    p (fun _ => 1) (fun i hi => stiff_bound (fun j hj => hx _ (hj.trans hi)))
    (by simpa only [one_mul] using hx)
  simp only [p, mul_one] at h
  rwa [sum_add_distrib, sum_tri, sum_ite_eq',
    ite_eq_left (mem_range_succ_iff.mpr (Nat.zero_le k))] at h

private theorem weighted_sum (k : ℕ) (A : ℝ) :
    ∑ i ∈ range (k+1), p i * (A * (((k-i:ℕ):ℝ)+1)) =
      A * (tetra k + 1/2000 * ((k:ℝ)+1)) := by
  calc
    _ = A * ∑ i ∈ range (k+1), p i * (((k-i:ℕ):ℝ)+1) := by
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    _ = _ := by
      congr 1
      rw [← sum_tetra]
      simp only [p, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
        ite_eq_left (mem_range_succ_iff.mpr (Nat.zero_le k)), Nat.sub_zero]

private theorem tri_sum (k : ℕ) : ∑ i ∈ range (k+1), tri i = tetra k := by
  induction k with
  | zero => norm_num [tri, tetra]
  | succ k ih =>
    rw [sum_range_succ, ih, tetra, tetra, tri]
    push_cast
    ring

/-- All three differentiated cubic terms obey the tetrahedral count. -/
theorem aux_product {x y u v : ℕ → ℝ} {γ A : ℝ} {k : ℕ}
    (hγ : |γ| ≤ 2) (hx : ∀ i ≤ k, L (x i) (y i) ≤ R^i)
    (hu : ∀ i ≤ k, L (u i) (v i) ≤ A * ((i:ℝ)+1) * R^i) :
    L (conv (stiffJet (1/2000) x y) u k + conv (dc γ x y u v) x k)
      (conv (stiffJet (1/2000) x y) v k + conv (dc γ x y u v) y k) ≤
      A * (3 * tetra k + 1/2000 * ((k:ℝ)+1)) * R^k := by
  have h₁ := product_bound (c := stiffJet (1/2000) x y)
    p (fun i => A*((i:ℝ)+1)) (fun i hi => stiff_bound (fun j hj => hx _ (hj.trans hi))) hu
  have h₂ := product_bound (c := dc γ x y u v) (x := x) (y := y) (k := k)
    (fun i => 2 * A * tri i) (fun _ => 1)
    (fun i hi => dc_bound hγ (fun j hj => hx _ (hj.trans hi))
      (fun j hj => hu _ (hj.trans hi))) (by simpa only [one_mul] using hx)
  rw [weighted_sum] at h₁
  simp only [mul_one, ← mul_sum, tri_sum] at h₂
  exact (L_add _ _ _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

private theorem L_diag (x y : ℝ) :
    L (-(1*1)*x) (-((18/5)*(18/5))*y) ≤ 13 * L x y := by
  apply L_le (mul_nonneg (by norm_num) (L_nonneg _ _))
  rw [mul_pow 13, L_sq]
  nlinarith only [sq_nonneg x, sq_nonneg y]

private def factor (k : ℕ) : ℝ := H^2*13 / (((k:ℝ)+1)*(k+2))

private theorem factor_pos (k : ℕ) : 0 < factor k := by unfold factor H; positivity

private theorem step_bound (x y : ℝ) (k : ℕ) :
    L (H^2 * (-(1*1)*x) / (((k:ℝ)+1)*(k+2)))
      (H^2 * (-((18/5)*(18/5))*y) / (((k:ℝ)+1)*(k+2))) ≤ factor k * L x y := by
  rw [mul_div_right_comm, mul_div_right_comm (H^2) (-((18/5)*(18/5))*y)]
  refine (L_scale _ _ _).trans ?_
  rw [abs_of_pos (by unfold H; positivity : 0 < H^2 / (((k:ℝ)+1)*(k+2)))]
  exact (mul_le_mul_of_nonneg_left (L_diag x y)
    (by unfold H; positivity)).trans (le_of_eq (by unfold factor; ring))

private theorem base_rate (k : ℕ) :
    factor k * (tri k + 1/2000) ≤ R^2 := by
  rw [factor, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  unfold H R tri
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem aux_rate (k : ℕ) :
    factor k * (3 * tetra k + 1/2000 * ((k:ℝ)+1)) ≤ ((k:ℝ)+3) * R^2 := by
  calc
    _ ≤ factor k * (((k:ℝ)+3) * (tri k + 1/2000)) := by
      apply mul_le_mul_of_nonneg_left _ (factor_pos k).le
      unfold tetra tri
      linarith
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (base_rate k) (by positivity)

theorem base_bounds {x y : ℕ → ℝ}
    (h₀ : L (x 0) (y 0) ≤ 1) (h₁ : L (x 1) (y 1) ≤ R)
    (ex : ∀ k, x (k+2) = H^2 * (-(1*1) * conv (stiffJet (1/2000) x y) x k) /
      (((k:ℝ)+1)*(k+2)))
    (ey : ∀ k, y (k+2) = H^2 * (-((18/5)*(18/5)) * conv (stiffJet (1/2000) x y) y k) /
      (((k:ℝ)+1)*(k+2))) :
    ∀ k, L (x k) (y k) ≤ R^k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa only [pow_zero] using h₀
    | 1 => simpa only [pow_one] using h₁
    | k+2 =>
      have hx : ∀ i ≤ k, L (x i) (y i) ≤ R^i := fun i hi => ih i (by omega)
      rw [ex, ey]
      refine (step_bound _ _ k).trans ?_
      calc
        _ ≤ factor k * ((tri k + 1/2000) * R^k) :=
          mul_le_mul_of_nonneg_left (base_product hx) (factor_pos _).le
        _ ≤ R^2 * R^k := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (base_rate _) (pow_nonneg R_pos.le _)
        _ = _ := by rw [pow_add, mul_comm]

theorem aux_bounds {x y u v : ℕ → ℝ} {γ A : ℝ}
    (hγ : |γ| ≤ 2) (hx : ∀ i, L (x i) (y i) ≤ R^i)
    (h₀ : L (u 0) (v 0) ≤ A) (h₁ : L (u 1) (v 1) ≤ A * 2 * R)
    (eu : ∀ k, u (k+2) = H^2 * (-(1*1) *
      (conv (stiffJet (1/2000) x y) u k + conv (dc γ x y u v) x k)) / (((k:ℝ)+1)*(k+2)))
    (ev : ∀ k, v (k+2) = H^2 * (-((18/5)*(18/5)) *
      (conv (stiffJet (1/2000) x y) v k + conv (dc γ x y u v) y k)) / (((k:ℝ)+1)*(k+2))) :
    ∀ k, L (u k) (v k) ≤ A * ((k:ℝ)+1) * R^k := by
  have hA := (L_nonneg _ _).trans h₀
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa using h₀
    | 1 => simpa only [Nat.cast_one, one_add_one_eq_two, pow_one] using h₁
    | k+2 =>
      have hu : ∀ i ≤ k, L (u i) (v i) ≤ A * ((i:ℝ)+1) * R^i := fun i hi => ih i (by omega)
      rw [eu, ev]
      refine (step_bound _ _ k).trans ?_
      calc
        _ ≤ factor k * (A * (3 * tetra k + 1/2000 * ((k:ℝ)+1)) * R^k) :=
          mul_le_mul_of_nonneg_left (aux_product hγ (fun i _ => hx i) hu) (factor_pos _).le
        _ = factor k * (3 * tetra k + 1/2000 * ((k:ℝ)+1)) * (A * R^k) := by ring
        _ ≤ ((k:ℝ)+3) * R^2 * (A * R^k) := mul_le_mul_of_nonneg_right (aux_rate _)
          (mul_nonneg hA (pow_nonneg R_pos.le _))
        _ = _ := by
          rw [pow_add]
          push_cast
          ring

/-- The longer step is covered by three applications of the short
Gronwall estimate without any intermediate rounding. -/
private theorem long_column_bound {x y u v : ℝ → ℝ} {a b M f g γ : ℝ}
    (hstep : |b - a| ≤ H) (hf : f^2 ≤ 13) (hg : g^2 ≤ 13) (hγ : |γ| ≤ 2)
    (hS : ∀ t, x t ^ 2 + y t ^ 2 ≤ 1)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hu' : ∀ t, HasDerivAt (deriv u) (-(f*f) *
      ((x t*x t + y t*y t + 1/2000) * u t + γ * (x t*u t + y t*v t) * x t)) t)
    (hv' : ∀ t, HasDerivAt (deriv v) (-(g*g) *
      ((x t*x t + y t*y t + 1/2000) * v t + γ * (x t*u t + y t*v t) * y t)) t)
    (hu₀ : |u a| ≤ M) (hu₁ : |deriv u a| ≤ M)
    (hv₀ : |v a| ≤ M) (hv₁ : |deriv v a| ≤ M) :
    (|u b| ≤ 27*M ∧ |deriv u b| ≤ 27*M) ∧ (|v b| ≤ 27*M ∧ |deriv v b| ≤ 27*M) := by
  let a₁ := a + (b-a)/3
  let a₂ := a + 2*(b-a)/3
  have hab := abs_le.mp hstep
  unfold H at hab
  have h₁ : |a₁ - a| ≤ 1/64 := by
    unfold a₁
    rw [abs_le]
    constructor <;> linarith only [hab.1, hab.2]
  have h₂ : |a₂ - a₁| ≤ 1/64 := by
    unfold a₁ a₂
    rw [abs_le]
    constructor <;> linarith only [hab.1, hab.2]
  have h₃ : |b - a₂| ≤ 1/64 := by
    unfold a₂
    rw [abs_le]
    constructor <;> linarith only [hab.1, hab.2]
  obtain ⟨⟨u₀, u₁⟩, v₀, v₁⟩ := column_bound h₁ hf hg hγ
    (fun t _ => hS t) hu hv hu' hv' hu₀ hu₁ hv₀ hv₁
  obtain ⟨⟨u₂, u₃⟩, v₂, v₃⟩ := column_bound h₂ hf hg hγ
    (fun t _ => hS t) hu hv hu' hv' u₀ u₁ v₀ v₁
  rw [show 27*M = 3*(3*(3*M)) by ring]
  exact column_bound h₃ hf hg hγ (fun t _ => hS t) hu hv hu' hv' u₂ u₃ v₂ v₃

private theorem component_bound {u v M : ℝ} (hu : |u| ≤ 27*M) (hv : |v| ≤ 27*M) :
    L u v ≤ 54*M := by
  have hb := (abs_nonneg _).trans hu
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hv' := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hu' hv'
  apply L_le (by linarith)
  nlinarith only [hu', hv', sq_nonneg M]

private theorem start_bound {b M : ℝ} {u v : ℝ → ℝ}
    (hu : |deriv u b| ≤ 27*M) (hv : |deriv v b| ≤ 27*M) :
    L (jet H b u 1) (jet H b v 1) ≤ 54*M * 2 * R := by
  have hM := (abs_nonneg _).trans hu
  rw [jet_one, jet_one]
  refine (L_scale _ _ _).trans ?_
  rw [abs_of_pos H_pos]
  refine (mul_le_mul_of_nonneg_left (component_bound hu hv) H_pos.le).trans ?_
  unfold H R
  linarith only [hM]

/-- The spare factor `(32/31)^k` absorbs the linear variation weight. -/
theorem weight_loss (k : ℕ) : ((k:ℝ)+1) * R^k ≤ 32 * (1/8)^k := by
  have hp := pow_nonneg R_pos.le k
  calc
    _ ≤ (32 * (1 + (k:ℝ) * (1/31))) * R^k :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp
    _ ≤ (32 * (1 + 1/31)^k) * R^k := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by norm_num) k) (by norm_num)) hp
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num [R]

private theorem aux_conclusion {u v : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ k, L (u k) (v k) ≤ 54*M * ((k:ℝ)+1) * R^k) :
    (∀ k, |u k| ≤ 2048*M*(1/8)^k) ∧ (∀ k, |v k| ≤ 2048*M*(1/8)^k) := by
  have h' (k : ℕ) : L (u k) (v k) ≤ 2048*M*(1/8)^k := by
    refine (h k).trans ?_
    rw [mul_assoc (54*M)]
    refine (mul_le_mul_of_nonneg_left (weight_loss k) (by positivity : 0 ≤ 54*M)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity)
  exact ⟨fun k => (L_fst _ _).trans (h' k), fun k => (L_snd _ _).trans (h' k)⟩

section Derivatives

open scoped ContDiff

private theorem base_pair_jets {x y : ℝ → ℝ} (b : ℝ)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx' : ∀ t, HasDerivAt (deriv x)
      (-(1*1) * ((x t*x t + y t*y t + 1/2000) * x t)) t)
    (hy' : ∀ t, HasDerivAt (deriv y)
      (-((18/5)*(18/5)) * ((x t*x t + y t*y t + 1/2000) * y t)) t)
    (hE : ∀ t, (deriv x t)^2 + (deriv y t/(18/5))^2 +
      (1/2000) * (x t^2 + y t^2) + (x t^2 + y t^2)^2 / 2 = 1001/2000) :
    ∀ k, L (jet H b x k) (jet H b y k) ≤ R^k := by
  have hS := (energy_bounds (hE b)).1
  refine base_bounds ?_ ?_ (jet_base_step _ _ _ _ hx hy hx hx')
    (jet_base_step _ _ _ _ hx hy hy hy')
  · rw [jet_zero, jet_zero]
    exact L_le (by norm_num) (by simpa only [one_pow] using hS)
  · have hS₀ : 0 ≤ x b ^ 2 + y b ^ 2 := by positivity
    have hV : (deriv x b)^2 + (deriv y b/(18/5))^2 ≤ 1001/2000 := by
      linarith only [hE b, hS₀, sq_nonneg (x b^2+y b^2)]
    rw [jet_one, jet_one]
    apply L_le R_pos.le
    unfold H R
    nlinarith only [hV, sq_nonneg (deriv x b)]

theorem base_jets {x y : ℝ → ℝ} (b : ℝ)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx' : ∀ t, HasDerivAt (deriv x)
      (-(1*1) * ((x t*x t + y t*y t + 1/2000) * x t)) t)
    (hy' : ∀ t, HasDerivAt (deriv y)
      (-((18/5)*(18/5)) * ((x t*x t + y t*y t + 1/2000) * y t)) t)
    (hE : ∀ t, (deriv x t)^2 + (deriv y t/(18/5))^2 +
      (1/2000) * (x t^2 + y t^2) + (x t^2 + y t^2)^2 / 2 = 1001/2000) :
    (∀ k, |jet H b x k| ≤ (1/8)^k) ∧ (∀ k, |jet H b y k| ≤ (1/8)^k) := by
  have hp (k : ℕ) : L (jet H b x k) (jet H b y k) ≤ (1/8)^k :=
    (base_pair_jets b hx hy hx' hy' hE k).trans
      (pow_le_pow_left₀ R_pos.le (by norm_num [R]) k)
  exact ⟨fun k => (L_fst _ _).trans (hp k), fun k => (L_snd _ _).trans (hp k)⟩

theorem variation_jets {x y u v : ℝ → ℝ} {a b M : ℝ}
    (hstep : |b-a| ≤ H)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx' : ∀ t, HasDerivAt (deriv x)
      (-(1*1) * ((x t*x t + y t*y t + 1/2000) * x t)) t)
    (hy' : ∀ t, HasDerivAt (deriv y)
      (-((18/5)*(18/5)) * ((x t*x t + y t*y t + 1/2000) * y t)) t)
    (hE : ∀ t, (deriv x t)^2 + (deriv y t/(18/5))^2 +
      (1/2000) * (x t^2 + y t^2) + (x t^2 + y t^2)^2 / 2 = 1001/2000)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu' : ∀ t, HasDerivAt (deriv u) (-(1*1) *
      ((x t*x t + y t*y t + 1/2000) * u t + 2 * (x t*u t + y t*v t) * x t)) t)
    (hv' : ∀ t, HasDerivAt (deriv v) (-((18/5)*(18/5)) *
      ((x t*x t + y t*y t + 1/2000) * v t + 2 * (x t*u t + y t*v t) * y t)) t)
    (hu₀ : |u a| ≤ M) (hu₁ : |deriv u a| ≤ M)
    (hv₀ : |v a| ≤ M) (hv₁ : |deriv v a| ≤ M) :
    (∀ k, |jet (H) b u k| ≤ 2048*M*(1/8)^k) ∧ (∀ k, |jet (H) b v k| ≤ 2048*M*(1/8)^k) := by
  obtain ⟨⟨hu₀', hu₁'⟩, hv₀', hv₁'⟩ :=
    long_column_bound (x := x) (y := y) (f := 1) (g := 18/5) (γ := 2)
      hstep (by norm_num) (by norm_num) (by norm_num)
      (fun t => (energy_bounds (hE t)).1)
      (hu.differentiable (by simp)) (hv.differentiable (by simp))
      hu' hv' hu₀ hu₁ hv₀ hv₁
  apply aux_conclusion ((abs_nonneg _).trans hu₀)
  refine aux_bounds (γ := 2) (by norm_num) (base_pair_jets b hx hy hx' hy' hE)
    ?_ (start_bound hu₁' hv₁') ?_ ?_
  · simpa only [jet_zero] using component_bound hu₀' hv₀'
  · exact jet_variation_step H b (1/2000) 1 hx hy hu hv hx hu hu'
  · exact jet_variation_step H b (1/2000) (18/5) hx hy hu hv hy hv hv'

theorem passive_jets {x y u v : ℝ → ℝ} {a b M : ℝ}
    (hstep : |b-a| ≤ H)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx' : ∀ t, HasDerivAt (deriv x)
      (-(1*1) * ((x t*x t + y t*y t + 1/2000) * x t)) t)
    (hy' : ∀ t, HasDerivAt (deriv y)
      (-((18/5)*(18/5)) * ((x t*x t + y t*y t + 1/2000) * y t)) t)
    (hE : ∀ t, (deriv x t)^2 + (deriv y t/(18/5))^2 +
      (1/2000) * (x t^2 + y t^2) + (x t^2 + y t^2)^2 / 2 = 1001/2000)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu' : ∀ t, HasDerivAt (deriv u) (-(1*1) *
      ((x t*x t + y t*y t + 1/2000) * u t)) t)
    (hv' : ∀ t, HasDerivAt (deriv v) (-((18/5)*(18/5)) *
      ((x t*x t + y t*y t + 1/2000) * v t)) t)
    (hu₀ : |u a| ≤ M) (hu₁ : |deriv u a| ≤ M)
    (hv₀ : |v a| ≤ M) (hv₁ : |deriv v a| ≤ M) :
    (∀ k, |jet (H) b u k| ≤ 2048*M*(1/8)^k) ∧ (∀ k, |jet (H) b v k| ≤ 2048*M*(1/8)^k) := by
  obtain ⟨⟨hu₀', hu₁'⟩, hv₀', hv₁'⟩ :=
    long_column_bound (x := x) (y := y) (f := 1) (g := 18/5) (γ := 0)
      hstep (by norm_num) (by norm_num) (by norm_num)
      (fun t => (energy_bounds (hE t)).1)
      (hu.differentiable (by simp)) (hv.differentiable (by simp))
      (by simpa only [zero_mul, add_zero] using hu')
      (by simpa only [zero_mul, add_zero] using hv') hu₀ hu₁ hv₀ hv₁
  apply aux_conclusion ((abs_nonneg _).trans hu₀)
  refine aux_bounds (γ := 0) (by norm_num) (base_pair_jets b hx hy hx' hy' hE)
    ?_ (start_bound hu₁' hv₁') ?_ ?_
  · simpa only [jet_zero] using component_bound hu₀' hv₀'
  · simpa only [conv, dc, zero_mul, sum_const_zero, add_zero] using
      jet_base_step H b (1/2000) 1 hx hy hu hu'
  · simpa only [conv, dc, zero_mul, sum_const_zero, add_zero] using
      jet_base_step H b (1/2000) (18/5) hx hy hv hv'

end Derivatives

end Kirchhoff.Certificate.LongStep
