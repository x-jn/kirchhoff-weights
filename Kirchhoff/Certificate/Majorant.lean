module

public import Kirchhoff.Certificate.Jets
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Real majorants for the certified short steps

All derivatives use the fixed positive reference length `1/64` even when
the step is shorter, negative, or zero.  The variable `M` bounds the four
components of an auxiliary column at the start of the current step.
-/

noncomputable section

namespace Kirchhoff.Certificate.Majorant

open Set

section ContinuousBounds

/-- The two-mode energy level gives the needed pointwise bounds.  Here the
physical derivatives of the two positions are `p` and `(18/5) * v`. -/
theorem energy_bounds {x y p v : ℝ}
    (hE : p ^ 2 + v ^ 2 + (1/2000) * (x ^ 2 + y ^ 2) +
      (x ^ 2 + y ^ 2) ^ 2 / 2 = 1001 / 2000) :
    x ^ 2 + y ^ 2 ≤ 1 ∧ |p| ≤ 1 ∧ |(18/5) * v| ≤ 4 := by
  have hS : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hS' : x ^ 2 + y ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg p, sq_nonneg v, sq_nonneg (x ^ 2 + y ^ 2 - 1)]
  have hv : |v| ≤ 1 := by
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg p, sq_nonneg (x ^ 2 + y ^ 2),
        sq_nonneg (v - 1), sq_nonneg (v + 1)]
  refine ⟨hS', ?_, ?_⟩
  · rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg v, sq_nonneg (x ^ 2 + y ^ 2),
        sq_nonneg (p - 1), sq_nonneg (p + 1)]
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 18/5)]
    linarith

theorem position_bounds {x y : ℝ} (hS : x ^ 2 + y ^ 2 ≤ 1) :
    |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x| + |y| ≤ 3/2 := by
  have hxy : |x| ^ 2 + |y| ^ 2 ≤ 1 := by simpa only [sq_abs] using hS
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (|x| - 1), sq_nonneg |y|]
  · nlinarith [sq_nonneg (|y| - 1), sq_nonneg |x|]
  · nlinarith [sq_nonneg (|x| - |y|), sq_nonneg (|x| + |y| - 3/2)]

/-- The row estimate covers both a variation (`γ = 2`) and a passive
column (`γ = 0`).  The component `w` is one of `x,y`, and `z` one of `u,v`. -/
theorem row_bound {x y u v w z h γ A : ℝ}
    (hS : x ^ 2 + y ^ 2 ≤ 1) (hw : |w| ≤ 1) (hh : h ^ 2 ≤ 13) (hγ : |γ| ≤ 2)
    (hu : |u| ≤ A) (hv : |v| ≤ A) (hz : |z| ≤ A) :
    |-(h*h) * ((x*x + y*y + 1/2000) * z + γ * (x*u + y*v) * w)| ≤ 53 * A := by
  have hA := (abs_nonneg u).trans hu
  have hc : |x*x + y*y + 1/2000| ≤ 2001/2000 := by
    rw [abs_of_nonneg (by nlinarith [sq_nonneg x, sq_nonneg y] :
      0 ≤ x*x + y*y + 1/2000)]
    nlinarith
  have hd : |x*u + y*v| ≤ (3/2) * A := by
    calc
      _ ≤ |x*u| + |y*v| := abs_add_le _ _
      _ ≤ |x| * A + |y| * A := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
      _ ≤ (3/2) * A := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (position_bounds hS).2.2 hA
  have hb : |γ * (x*u + y*v) * w| ≤ 2 * (3/2*A) * 1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hγ hd (abs_nonneg _) (by norm_num)) hw
      (abs_nonneg _) (by positivity)
  have ha : |(x*x + y*y + 1/2000) * z| ≤ 2001/2000 * A := by
    rw [abs_mul]
    exact mul_le_mul hc hz (abs_nonneg _) (by norm_num)
  rw [abs_mul, abs_neg, ← sq, abs_of_nonneg (sq_nonneg h)]
  calc
    _ ≤ 13 * (2001/2000 * A + 2 * (3/2*A) * 1) :=
      mul_le_mul hh ((abs_add_le _ _).trans (add_le_add ha hb))
        (abs_nonneg _) (by norm_num)
    _ ≤ _ := by linarith

/-- A single Gronwall argument for both orientations.  On the affine
parametrisation by `[0,1]` the differential inequality has constant ≤ 1. -/
theorem auxiliary_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → E} {a b M : ℝ} (hstep : |b - a| ≤ 1/64) (hM : ‖F a‖ ≤ M)
    (hderiv : ∀ s ∈ uIcc a b, HasDerivAt F (F' s) s)
    (hrow : ∀ s ∈ uIcc a b, ‖F' s‖ ≤ 53 * ‖F s‖) :
    ‖F b‖ ≤ 3 * M := by
  let φ (s : ℝ) := a + (b-a) * s
  have hmem : ∀ s ∈ Set.Icc (0:ℝ) 1, φ s ∈ uIcc a b := by
    intro s hs
    rw [mem_uIcc]
    unfold φ
    rcases le_total a b with hab | hba
    · left
      constructor <;> nlinarith [hs.1, hs.2]
    · right
      constructor <;> nlinarith [hs.1, hs.2]
  have hd : ∀ s ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt (F ∘ φ) ((b-a) • F' (φ s)) s := by
    intro s hs
    have hφ : HasDerivAt φ (b-a) s := by
      simpa only [φ, mul_one] using
        (((hasDerivAt_id' s).const_mul (b-a)).const_add a)
    exact (hderiv _ (hmem s hs)).scomp s hφ
  have hnorm : ∀ s ∈ Set.Ico (0:ℝ) 1,
      ‖(b-a) • F' (φ s)‖ ≤ 1 * ‖(F ∘ φ) s‖ + 0 := by
    intro s hs
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hstep (hrow _ (hmem s ⟨hs.1, hs.2.le⟩)) (norm_nonneg _)
      (by norm_num)).trans (by
        simp only [Function.comp_apply]
        linarith [norm_nonneg (F (φ s))])
  have hh : ‖(F ∘ φ) 0‖ ≤ M := by simpa [φ] using hM
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    hh hnorm 1 (right_mem_Icc.mpr (by norm_num))
  simp only [gronwallBound_ε0, sub_zero, Function.comp_apply, φ, mul_one] at h
  have h₁ : a + (b - a) = b := by ring
  rw [h₁] at h
  exact h.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le ((norm_nonneg _).trans hM))

/-- Both physical derivatives and positions are controlled simultaneously
with the product maximum norm.  In the passive case one may take `γ = 0`. -/
theorem column_bound {x y u v : ℝ → ℝ} {a b M f g γ : ℝ}
    (hstep : |b - a| ≤ 1/64) (hf : f^2 ≤ 13) (hg : g^2 ≤ 13) (hγ : |γ| ≤ 2)
    (hS : ∀ t ∈ uIcc a b, x t ^ 2 + y t ^ 2 ≤ 1)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hu' : ∀ t, HasDerivAt (deriv u) (-(f*f) *
      ((x t*x t + y t*y t + 1/2000) * u t + γ * (x t*u t + y t*v t) * x t)) t)
    (hv' : ∀ t, HasDerivAt (deriv v) (-(g*g) *
      ((x t*x t + y t*y t + 1/2000) * v t + γ * (x t*u t + y t*v t) * y t)) t)
    (hu₀ : |u a| ≤ M) (hu₁ : |deriv u a| ≤ M)
    (hv₀ : |v a| ≤ M) (hv₁ : |deriv v a| ≤ M) :
    (|u b| ≤ 3*M ∧ |deriv u b| ≤ 3*M) ∧ (|v b| ≤ 3*M ∧ |deriv v b| ≤ 3*M) := by
  let F (t : ℝ) := ((u t, deriv u t), (v t, deriv v t))
  let F' (t : ℝ) := ((deriv u t, -(f*f) *
      ((x t*x t + y t*y t + 1/2000) * u t + γ * (x t*u t + y t*v t) * x t)),
    (deriv v t, -(g*g) *
      ((x t*x t + y t*y t + 1/2000) * v t + γ * (x t*u t + y t*v t) * y t)))
  have hn (t B : ℝ) : ‖F t‖ ≤ B ↔
      (|u t| ≤ B ∧ |deriv u t| ≤ B) ∧ (|v t| ≤ B ∧ |deriv v t| ≤ B) := by
    simp only [F, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  rw [← hn]
  refine auxiliary_bound (F' := F') hstep ((hn a M).mpr ⟨⟨hu₀, hu₁⟩, hv₀, hv₁⟩) ?_ ?_
  · intro t _
    exact ((hu t).hasDerivAt.prodMk (hu' t)).prodMk ((hv t).hasDerivAt.prodMk (hv' t))
  · intro t ht
    have H := hS t ht
    obtain ⟨⟨hu₀', hu₁'⟩, hv₀', hv₁'⟩ := (hn t ‖F t‖).mp le_rfl
    have h53 : ‖F t‖ ≤ 53 * ‖F t‖ := by linarith [norm_nonneg (F t)]
    simp only [F', Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨⟨hu₁'.trans h53, row_bound H (position_bounds H).1 hf hγ hu₀' hv₀' hu₀'⟩,
      hv₁'.trans h53, row_bound H (position_bounds H).2.1 hg hγ hu₀' hv₀' hv₀'⟩

end ContinuousBounds

section Products

open Finset

/-- Numbers of ordered decompositions of `k` into three and four
nonnegative summands, in a form that simplifies against the ODE denominators. -/
def tri (k : ℕ) : ℝ := ((k:ℝ)+1) * (k+2) / 2

def tetra (k : ℕ) : ℝ := ((k:ℝ)+1) * (k+2) * (k+3) / 6

theorem sum_tri (k : ℕ) :
    ∑ i ∈ range (k+1), ((i:ℝ)+1) = tri k := by
  induction k with
  | zero => norm_num [tri]
  | succ k ih =>
    rw [sum_range_succ, ih, tri, tri, Nat.cast_succ]
    ring

theorem sum_tetra (k : ℕ) :
    ∑ i ∈ range (k+1), ((i:ℝ)+1) * (((k-i:ℕ):ℝ)+1) = tetra k := by
  induction k with
  | zero => norm_num [tetra]
  | succ k ih =>
    rw [sum_range_succ]
    have h : ∑ i ∈ range (k+1), ((i:ℝ)+1) * (((k+1-i:ℕ):ℝ)+1) =
        tetra k + tri k := by
      rw [← ih, ← sum_tri, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [Nat.succ_sub (mem_range_succ_iff.mp hi), Nat.cast_succ]
      ring
    rw [h, Nat.sub_self, Nat.cast_zero, Nat.cast_succ, tetra, tetra, tri,
      Nat.cast_succ]
    ring

/-- Transfer scalar majorants through the Cauchy product, keeping the
exact powers of `1/8`. Only orders up to `k` are needed. -/
theorem product_bound {x y : ℕ → ℝ} (p q : ℕ → ℝ) {k : ℕ}
    (hx : ∀ i ≤ k, |x i| ≤ p i * (1/8)^i)
    (hy : ∀ i ≤ k, |y i| ≤ q i * (1/8)^i) :
    |conv x y k| ≤ (∑ i ∈ range (k+1), p i * q (k-i)) * (1/8)^k := by
  rw [conv, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hi' := mem_range_succ_iff.mp hi
  rw [abs_mul]
  calc
    _ ≤ p i * (1/8)^i * (q (k-i) * (1/8)^(k-i)) :=
      mul_le_mul (hx i hi') (hy _ (Nat.sub_le _ _))
        (abs_nonneg _) ((abs_nonneg _).trans (hx i hi'))
    _ = _ := by
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hi']

theorem bilinear_bound {x y : ℕ → ℝ} {A : ℝ} {k : ℕ}
    (hx : ∀ i ≤ k, |x i| ≤ (1/8)^i)
    (hy : ∀ i ≤ k, |y i| ≤ A * (1/8)^i) :
    |conv x y k| ≤ ((k:ℝ)+1) * A * (1/8)^k := by
  simpa only [one_mul, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
    product_bound (x := x) (fun _ => 1) (fun _ => A) (by simpa only [one_mul]) hy

theorem square_bound {x : ℕ → ℝ} {k : ℕ} (hx : ∀ i ≤ k, |x i| ≤ (1/8)^i) :
    |conv x x k| ≤ ((k:ℝ)+1) * (1/8)^k := by
  simpa only [mul_one] using
    bilinear_bound (y := x) (A := 1) hx (by simpa only [one_mul])

theorem stiffness_bound {x y : ℕ → ℝ} {k : ℕ}
    (hx : ∀ i ≤ k, |x i| ≤ (1/8)^i) (hy : ∀ i ≤ k, |y i| ≤ (1/8)^i) :
    |stiffJet (1/2000) x y k| ≤
      (2*((k:ℝ)+1) + if k = 0 then 1/2000 else 0) * (1/8)^k := by
  have hβ : |(if k = 0 then 1/2000 else 0 : ℝ)| =
      (if k = 0 then 1/2000 else 0 : ℝ) * (1/8)^k := by
    by_cases hk : k = 0
    · subst k
      norm_num
    · simp [hk]
  rw [stiffJet, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ hβ.le)
  apply (abs_add_le _ _).trans
  rw [mul_assoc, two_mul]
  exact add_le_add (square_bound hx) (square_bound hy)

theorem variation_bound {x y u v : ℕ → ℝ} {A : ℝ} {k : ℕ}
    (hx : ∀ i ≤ k, |x i| ≤ (1/8)^i) (hy : ∀ i ≤ k, |y i| ≤ (1/8)^i)
    (hu : ∀ i ≤ k, |u i| ≤ A * (1/8)^i) (hv : ∀ i ≤ k, |v i| ≤ A * (1/8)^i) :
    |varJet x y u v k| ≤ 4*A*((k:ℝ)+1)*(1/8)^k := by
  rw [varJet, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := (abs_add_le _ _).trans
    (add_le_add (bilinear_bound hx hu) (bilinear_bound hy hv))
  linarith

theorem stiffness_product {x y z : ℕ → ℝ} {A : ℝ} {k : ℕ}
    (hx : ∀ i ≤ k, |x i| ≤ (1/8)^i) (hy : ∀ i ≤ k, |y i| ≤ (1/8)^i)
    (hz : ∀ i ≤ k, |z i| ≤ A * (1/8)^i) :
    |conv (stiffJet (1/2000) x y) z k| ≤
      (1/2000 + 2 * tri k) * A * (1/8)^k := by
  have h := product_bound (x := stiffJet (1/2000) x y)
    (fun i => 2*((i:ℝ)+1) + if i = 0 then 1/2000 else 0) (fun _ => A)
    (fun i hi => stiffness_bound (fun j hj => hx _ (hj.trans hi))
      (fun j hj => hy _ (hj.trans hi))) hz
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_tri, sum_ite_eq', ite_eq_left
    (mem_range_succ_iff.mpr (Nat.zero_le k)), add_comm (2 * tri k)] at h
  exact h

theorem variation_product {x y u v w z : ℕ → ℝ} {A : ℝ} {k : ℕ}
    (hx : ∀ i ≤ k, |x i| ≤ (1/8)^i) (hy : ∀ i ≤ k, |y i| ≤ (1/8)^i)
    (hu : ∀ i ≤ k, |u i| ≤ A * (1/8)^i) (hv : ∀ i ≤ k, |v i| ≤ A * (1/8)^i)
    (hw : ∀ i ≤ k, |w i| ≤ (1/8)^i) (hz : ∀ i ≤ k, |z i| ≤ A * (1/8)^i) :
    |conv (stiffJet (1/2000) x y) z k + conv (varJet x y u v) w k| ≤
      (1/2000 + 6 * tri k) * A * (1/8)^k := by
  have h := product_bound (x := varJet x y u v) (y := w)
    (fun i => 4*A*((i:ℝ)+1)) (fun _ => 1)
    (fun i hi => variation_bound (fun j hj => hx _ (hj.trans hi))
      (fun j hj => hy _ (hj.trans hi)) (fun j hj => hu _ (hj.trans hi))
      (fun j hj => hv _ (hj.trans hi))) (by simpa only [one_mul] using hw)
  simp only [mul_one, ← mul_sum, sum_tri] at h
  refine (abs_add_le _ _).trans ((add_le_add (stiffness_product hx hy hz) h).trans ?_)
  exact le_of_eq (by ring)

/-- The degree-`k` bound for the integrand retains both the quadratic
term from the constant stiffness and the two quartic terms. -/
theorem integral_product {x y w : ℕ → ℝ} {k : ℕ}
    (hx : ∀ i ≤ k, |x i| ≤ (1/8)^i) (hy : ∀ i ≤ k, |y i| ≤ (1/8)^i)
    (hw : ∀ i ≤ k, |w i| ≤ (1/8)^i) :
    |conv (stiffJet (1/2000) x y) (conv w w) k| ≤
      (1/2000 * ((k:ℝ)+1) + 2 * tetra k) * (1/8)^k := by
  have h := product_bound (x := stiffJet (1/2000) x y) (y := conv w w)
    (k := k) (fun i => 2*((i:ℝ)+1) + if i = 0 then 1/2000 else 0) (fun i => (i:ℝ)+1)
    (fun i hi => stiffness_bound (fun j hj => hx _ (hj.trans hi))
      (fun j hj => hy _ (hj.trans hi))) (fun i hi => square_bound (fun j hj => hw _ (hj.trans hi)))
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    ite_eq_left (mem_range_succ_iff.mpr (Nat.zero_le k)), Nat.sub_zero] at h
  rw [show (∑ i ∈ range (k+1), 2*((i:ℝ)+1) * (((k-i:ℕ):ℝ)+1)) = 2 * tetra k by
    rw [← sum_tetra, mul_sum]
    exact sum_congr rfl (fun i _ => mul_assoc _ _ _)] at h
  rwa [← add_mul, add_comm (2 * tetra k)] at h

theorem integrand_bound {x y w : ℕ → ℝ}
    (hx : ∀ k, |x k| ≤ (1/8)^k) (hy : ∀ k, |y k| ≤ (1/8)^k)
    (hw : ∀ k, |w k| ≤ (1/8)^k) :
    |conv (stiffJet (1/2000) x y) (conv w w) 42| ≤ 2^18 * (1/8)^42 := by
  have h := integral_product (k := 42) (fun i _ => hx i) (fun i _ => hy i) (fun i _ => hw i)
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [tetra]) (by positivity))

/-- The second-order denominator dominates even six cubic terms. -/
theorem rate_lt (k : ℕ) {m : ℝ} (hm : m ≤ 6) :
    (4 * (1/64))^2 / (((k:ℝ)+1)*(k+2)) * (1/2000 + m * tri k) < (1/8)^2 := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have h₁ : m * tri k ≤ 6 * tri k :=
    mul_le_mul_of_nonneg_right hm (by unfold tri; positivity)
  unfold tri at *
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem advance_bound {m h A B : ℝ} {k : ℕ} (hA : 0 ≤ A) (hm : m ≤ 6)
    (hh : h^2 ≤ 16) (hB : |B| ≤ (1/2000 + m * tri k) * A * (1/8)^k) :
    |(1/64)^2 * (-(h*h)*B) / (((k:ℝ)+1)*(k+2))| ≤ A * (1/8)^(k+2) := by
  rw [abs_div, abs_of_pos (by positivity : 0 < ((k:ℝ)+1)*(k+2)),
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < (1/64)^2),
    abs_mul, abs_neg, ← sq, abs_of_nonneg (sq_nonneg h)]
  calc
    _ ≤ (1/64)^2 * (16 * ((1/2000 + m * tri k) * A * (1/8)^k)) /
        (((k:ℝ)+1)*(k+2)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hh hB (abs_nonneg _) (by norm_num)) (by norm_num)) (by positivity)
    _ = (4 * (1/64))^2 / (((k:ℝ)+1)*(k+2)) * (1/2000 + m * tri k) *
        (A * (1/8)^k) := by ring
    _ ≤ (1/8)^2 * (A * (1/8)^k) :=
      mul_le_mul_of_nonneg_right (rate_lt k hm).le (by positivity)
    _ = _ := by rw [pow_add]; ring

end Products

section Recurrences

/-- Strong induction shared by the three kinds of column.  The two
components are treated together, so the variation can use both histories. -/
private theorem pair_induction {u v : ℕ → ℝ} {A : ℝ}
    (hu₀ : |u 0| ≤ A) (hu₁ : |u 1| ≤ A * (1/8))
    (hv₀ : |v 0| ≤ A) (hv₁ : |v 1| ≤ A * (1/8))
    (step : ∀ k : ℕ, (∀ i ≤ k, |u i| ≤ A * (1/8)^i) →
      (∀ i ≤ k, |v i| ≤ A * (1/8)^i) →
      |u (k+2)| ≤ A * (1/8)^(k+2) ∧ |v (k+2)| ≤ A * (1/8)^(k+2)) :
    (∀ k, |u k| ≤ A * (1/8)^k) ∧ (∀ k, |v k| ≤ A * (1/8)^k) := by
  have h : ∀ k, |u k| ≤ A * (1/8)^k ∧ |v k| ≤ A * (1/8)^k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simpa only [pow_zero, mul_one] using And.intro hu₀ hv₀
      | 1 => simpa only [pow_one] using And.intro hu₁ hv₁
      | k+2 =>
        exact step k (fun i hi => (ih i (by omega)).1) (fun i hi => (ih i (by omega)).2)
  exact ⟨fun k => (h k).1, fun k => (h k).2⟩

theorem base_bounds {x y : ℕ → ℝ} {f g : ℝ}
    (hf : f^2 ≤ 16) (hg : g^2 ≤ 16)
    (hx₀ : |x 0| ≤ 1) (hx₁ : |x 1| ≤ 1/8) (hy₀ : |y 0| ≤ 1) (hy₁ : |y 1| ≤ 1/8)
    (ex : ∀ k, x (k+2) = (1/64)^2 * (-(f*f) * conv (stiffJet (1/2000) x y) x k) /
      (((k:ℝ)+1)*(k+2)))
    (ey : ∀ k, y (k+2) = (1/64)^2 * (-(g*g) * conv (stiffJet (1/2000) x y) y k) /
      (((k:ℝ)+1)*(k+2))) :
    (∀ k, |x k| ≤ (1/8)^k) ∧ (∀ k, |y k| ≤ (1/8)^k) := by
  have h := pair_induction hx₀ (by simpa only [one_mul] using hx₁)
    hy₀ (by simpa only [one_mul] using hy₁)
  simp only [one_mul] at h
  apply h
  intro k hx hy
  rw [ex k, ey k]
  have hs {z : ℕ → ℝ} (hz : ∀ i ≤ k, |z i| ≤ (1/8)^i) :=
    stiffness_product (A := 1) (z := z) hx hy (by simpa only [one_mul] using hz)
  constructor
  · simpa only [one_mul] using advance_bound zero_le_one (by norm_num) hf (hs hx)
  · simpa only [one_mul] using advance_bound zero_le_one (by norm_num) hg (hs hy)

theorem variation_bounds {x y u v : ℕ → ℝ} {f g A : ℝ}
    (hf : f^2 ≤ 16) (hg : g^2 ≤ 16)
    (hx : ∀ k, |x k| ≤ (1/8)^k) (hy : ∀ k, |y k| ≤ (1/8)^k)
    (hu₀ : |u 0| ≤ A) (hu₁ : |u 1| ≤ A * (1/8))
    (hv₀ : |v 0| ≤ A) (hv₁ : |v 1| ≤ A * (1/8))
    (eu : ∀ k, u (k+2) = (1/64)^2 * (-(f*f) *
      (conv (stiffJet (1/2000) x y) u k + conv (varJet x y u v) x k)) / (((k:ℝ)+1)*(k+2)))
    (ev : ∀ k, v (k+2) = (1/64)^2 * (-(g*g) *
      (conv (stiffJet (1/2000) x y) v k + conv (varJet x y u v) y k)) / (((k:ℝ)+1)*(k+2))) :
    (∀ k, |u k| ≤ A * (1/8)^k) ∧ (∀ k, |v k| ≤ A * (1/8)^k) := by
  have hA := (abs_nonneg _).trans hu₀
  apply pair_induction hu₀ hu₁ hv₀ hv₁
  intro k hu hv
  have hx' : ∀ i ≤ k, |x i| ≤ (1/8)^i := fun i _ => hx i
  have hy' : ∀ i ≤ k, |y i| ≤ (1/8)^i := fun i _ => hy i
  rw [eu k, ev k]
  constructor
  · exact advance_bound hA le_rfl hf (variation_product hx' hy' hu hv hx' hu)
  · exact advance_bound hA le_rfl hg (variation_product hx' hy' hu hv hy' hv)

theorem passive_bounds {x y u v : ℕ → ℝ} {f g A : ℝ}
    (hf : f^2 ≤ 16) (hg : g^2 ≤ 16)
    (hx : ∀ k, |x k| ≤ (1/8)^k) (hy : ∀ k, |y k| ≤ (1/8)^k)
    (hu₀ : |u 0| ≤ A) (hu₁ : |u 1| ≤ A * (1/8))
    (hv₀ : |v 0| ≤ A) (hv₁ : |v 1| ≤ A * (1/8))
    (eu : ∀ k, u (k+2) = (1/64)^2 * (-(f*f) *
      conv (stiffJet (1/2000) x y) u k) / (((k:ℝ)+1)*(k+2)))
    (ev : ∀ k, v (k+2) = (1/64)^2 * (-(g*g) *
      conv (stiffJet (1/2000) x y) v k) / (((k:ℝ)+1)*(k+2))) :
    (∀ k, |u k| ≤ A * (1/8)^k) ∧ (∀ k, |v k| ≤ A * (1/8)^k) := by
  have hA := (abs_nonneg _).trans hu₀
  apply pair_induction hu₀ hu₁ hv₀ hv₁
  intro k hu hv
  have hx' : ∀ i ≤ k, |x i| ≤ (1/8)^i := fun i _ => hx i
  have hy' : ∀ i ≤ k, |y i| ≤ (1/8)^i := fun i _ => hy i
  rw [eu k, ev k]
  constructor
  · exact advance_bound hA (by norm_num) hf (stiffness_product hx' hy' hu)
  · exact advance_bound hA (by norm_num) hg (stiffness_product hx' hy' hv)

end Recurrences

section Derivatives

open scoped ContDiff

private theorem first_jet {z : ℝ → ℝ} {b A : ℝ} (hz : |deriv z b| ≤ A) :
    |jet (1/64) b z 1| ≤ A * (1/8) := by
  rw [jet_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/64)]
  linarith [abs_nonneg (deriv z b)]

/-- Componentwise geometric majorants at any real time for the energy
level used in the certificate. -/
theorem base_jets {x y : ℝ → ℝ} (b : ℝ)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx' : ∀ t, HasDerivAt (deriv x)
      (-(1*1) * ((x t*x t + y t*y t + 1/2000) * x t)) t)
    (hy' : ∀ t, HasDerivAt (deriv y)
      (-((18/5)*(18/5)) * ((x t*x t + y t*y t + 1/2000) * y t)) t)
    (hE : ∀ t, (deriv x t)^2 + (deriv y t/(18/5))^2 +
      (1/2000) * (x t^2 + y t^2) + (x t^2 + y t^2)^2 / 2 = 1001/2000) :
    (∀ k, |jet (1/64) b x k| ≤ (1/8)^k) ∧ (∀ k, |jet (1/64) b y k| ≤ (1/8)^k) := by
  obtain ⟨hs, hp, hv⟩ := energy_bounds (hE b)
  obtain ⟨hX, hY, _⟩ := position_bounds hs
  have hdy : |deriv y b| ≤ 4 := by
    rw [show 18/5 * (deriv y b/(18/5)) = deriv y b by ring] at hv
    exact hv
  refine base_bounds (f := 1) (g := 18/5) (by norm_num) (by norm_num)
    (by simpa only [jet_zero] using hX) ?_ (by simpa only [jet_zero] using hY) ?_
    (jet_base_step _ _ _ _ hx hy hx hx') (jet_base_step _ _ _ _ hx hy hy hy')
  · simpa only [one_mul] using first_jet hp
  · rw [jet_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/64)]
    linarith

theorem variation_jets {x y u v : ℝ → ℝ} {a b M : ℝ}
    (hstep : |b-a| ≤ 1/64)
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
    (∀ k, |jet (1/64) b u k| ≤ 3*M*(1/8)^k) ∧ (∀ k, |jet (1/64) b v k| ≤ 3*M*(1/8)^k) := by
  obtain ⟨hX, hY⟩ := base_jets b hx hy hx' hy' hE
  obtain ⟨⟨hu₀', hu₁'⟩, hv₀', hv₁'⟩ :=
    column_bound (x := x) (y := y) (f := 1) (g := 18/5) (γ := 2)
      hstep (by norm_num) (by norm_num) (by norm_num)
      (fun t _ => (energy_bounds (hE t)).1)
      (hu.differentiable (by simp)) (hv.differentiable (by simp))
      hu' hv' hu₀ hu₁ hv₀ hv₁
  exact variation_bounds (f := 1) (g := 18/5) (by norm_num) (by norm_num) hX hY
    (by simpa only [jet_zero] using hu₀') (first_jet hu₁')
    (by simpa only [jet_zero] using hv₀') (first_jet hv₁')
    (jet_variation_step _ _ _ _ hx hy hu hv hx hu hu')
    (jet_variation_step _ _ _ _ hx hy hu hv hy hv hv')

theorem passive_jets {x y u v : ℝ → ℝ} {a b M : ℝ}
    (hstep : |b-a| ≤ 1/64)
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
    (∀ k, |jet (1/64) b u k| ≤ 3*M*(1/8)^k) ∧ (∀ k, |jet (1/64) b v k| ≤ 3*M*(1/8)^k) := by
  obtain ⟨hX, hY⟩ := base_jets b hx hy hx' hy' hE
  obtain ⟨⟨hu₀', hu₁'⟩, hv₀', hv₁'⟩ :=
    column_bound (x := x) (y := y) (f := 1) (g := 18/5) (γ := 0)
      hstep (by norm_num) (by norm_num) (by norm_num)
      (fun t _ => (energy_bounds (hE t)).1)
      (hu.differentiable (by simp)) (hv.differentiable (by simp))
      (by simpa only [zero_mul, add_zero] using hu')
      (by simpa only [zero_mul, add_zero] using hv') hu₀ hu₁ hv₀ hv₁
  exact passive_bounds (f := 1) (g := 18/5) (by norm_num) (by norm_num) hX hY
    (by simpa only [jet_zero] using hu₀') (first_jet hu₁')
    (by simpa only [jet_zero] using hv₀') (first_jet hv₁')
    (jet_base_step _ _ _ _ hx hy hu hu')
    (jet_base_step _ _ _ _ hx hy hv hv')

end Derivatives

end Kirchhoff.Certificate.Majorant
