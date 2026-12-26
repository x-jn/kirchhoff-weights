module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Kirchhoff.Slow.Increments
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# From elementary returns to slow blocks

A slow step is one complete word. The number of steps in a stay is the floor of
its duration divided by the detuning parameter. For stability with respect to the
fast data we count the individual hits instead, leaving the fast input in the
product space fixed throughout the block.
-/

noncomputable section

namespace Kirchhoff.Slow.Discretize

open Finset Set Filter

section Scalar

/-- Floor rounding costs less than a single word. -/
theorem rounding {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    (⌊t / ε⌋₊ : ℝ) * ε ≤ t ∧ t - (⌊t / ε⌋₊ : ℝ) * ε < ε := by
  refine ⟨(le_div_iff₀ he).mp (Nat.floor_le (div_nonneg ht he.le)), ?_⟩
  have h := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one (t / ε))
  linarith

/-- Any prefix of the rounded stay still satisfies the duration bound. -/
theorem prefix_time {n N : ℕ} {ε t : ℝ} (he : 0 ≤ ε)
    (hN : N * ε ≤ t) (hn : n ≤ N) : n * ε ≤ t := by
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) he).trans hN

/-- A finite or half-infinite run has at most two geometric tails on each
subinterval. A missing switch contributes zero. -/
theorem stay_sum {N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 1)
    {δ : ℕ → ℝ} (hd : ∀ i < N, δ i ≤ γ ^ i + γ ^ (N - 1 - i)) :
    ∑ i ∈ range N, δ i ≤ 2 / (1 - γ) := by
  have hs : ∑ i ∈ range N, γ ^ i ≤ 1 / (1 - γ) := by
    rw [le_div_iff₀ (sub_pos.mpr hγ'), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hγ _)
  calc
    _ ≤ ∑ i ∈ range N, (γ ^ i + γ ^ (N - 1 - i)) :=
      sum_le_sum (fun i hi => hd i (mem_range.mp hi))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_range_reflect (fun i => γ ^ i)]
      simpa only [← add_div, one_add_one_eq_two] using add_le_add hs hs

/-- The distance to the nearest switch may use offsets on both sides. -/
theorem stay_decay {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    {N i l r : ℕ} (hl : i ≤ l) (hr : N - 1 - i ≤ r) :
    γ ^ min l r ≤ γ ^ i + γ ^ (N - 1 - i) := by
  rcases le_total l r with h | h
  · rw [min_eq_left h]
    exact (pow_le_pow_of_le_one hγ hγ' hl).trans (le_add_of_nonneg_right (pow_nonneg hγ _))
  · rw [min_eq_right h]
    exact (pow_le_pow_of_le_one hγ hγ' hr).trans (le_add_of_nonneg_left (pow_nonneg hγ _))

/-- The accumulated local consistency error over a whole stay or a prefix.
The right side does not depend on the word count. -/
theorem stay_budget {N : ℕ} {γ C ε t : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hC : 0 ≤ C) (he : 0 ≤ ε) (ht : N * ε ≤ t)
    {δ : ℕ → ℝ} (hd : ∀ i < N, δ i ≤ γ ^ i + γ ^ (N - 1 - i)) :
    ∑ i ∈ range N, C * (ε ^ 2 + ε * δ i) ≤ C * (t + 2 / (1 - γ)) * ε := by
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  calc
    _ = C * ((N * ε + ∑ i ∈ range N, δ i) * ε) := by ring
    _ ≤ C * ((t + 2 / (1 - γ)) * ε) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add ht (stay_sum hγ hγ' hd)) he) hC
    _ = _ := by ring

/-- Elementary growth estimate, uniform up to any prescribed slow duration. -/
theorem power_bound {N : ℕ} {L ε t : ℝ} (hL : 0 ≤ L) (he : 0 ≤ ε)
    (ht : N * ε ≤ t) : (1 + L * ε) ^ N ≤ Real.exp (L * t) := by
  calc
    _ ≤ Real.exp (L * ε) ^ N := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using Real.add_one_le_exp (L * ε)) _
    _ = Real.exp (L * (N * ε)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hL)

/-- Discrete Gronwall for nonnegative, nonuniform local forcing. -/
theorem gronwall {N : ℕ} {L ε t : ℝ} {u e : ℕ → ℝ} (hL : 0 ≤ L) (he : 0 ≤ ε)
    (ht : N * ε ≤ t) (hu : 0 ≤ u 0) (hf : ∀ i < N, 0 ≤ e i)
    (step : ∀ i < N, u (i + 1) ≤ (1 + L * ε) * u i + e i) :
    u N ≤ Real.exp (L * t) * (u 0 + ∑ i ∈ range N, e i) := by
  have aux : ∀ n ≤ N, u n ≤ (1 + L * ε) ^ n * (u 0 + ∑ i ∈ range n, e i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      calc
        _ ≤ (1 + L * ε) * u n + e n := step n hn
        _ ≤ (1 + L * ε) * ((1 + L * ε) ^ n * (u 0 + ∑ i ∈ range n, e i)) +
            (1 + L * ε) ^ (n + 1) * e n :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) (by positivity))
            (le_mul_of_one_le_left (hf n hn) (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
        _ = _ := by rw [sum_range_succ, pow_succ]; ring
  exact (aux N le_rfl).trans <| mul_le_mul_of_nonneg_right (power_bound hL he ht)
    (add_nonneg hu (sum_nonneg fun i hi => hf i (mem_range.mp hi)))

end Scalar


section Differentials

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The constants control the first derivative and its variation in operator norm. -/
structure Bounds (f : X → Y) (D H : ℝ) : Prop where
  diff : Differentiable ℝ f
  first : ∀ x, ‖fderiv ℝ f x‖ ≤ D
  variation : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ H * ‖x - y‖

variable {f : X → Y} {D H : ℝ}

theorem Bounds.lip (h : Bounds f D H) (x y : X) : ‖f x - f y‖ ≤ D * ‖x - y‖ :=
  (convex_univ : Convex ℝ (Set.univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => h.diff p) (fun p _ => h.first p) (mem_univ y) (mem_univ x)

/-- C² regularity and a Hessian bound give the required control on the derivative. -/
theorem bounds_of_C2 (hd : ContDiff ℝ 2 f) (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H) : Bounds f D H := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hd.fderiv_right (by norm_num)
  refine ⟨hd.differentiable (by norm_num), hD, ?_⟩
  intro x y
  exact (convex_univ : Convex ℝ (Set.univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => h.differentiable one_ne_zero p) (fun p _ => hH p) (mem_univ y) (mem_univ x)

theorem Bounds.second (h : Bounds f D H) (hH : 0 ≤ H) (x : X) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H :=
  norm_fderiv_le_of_lip' ℝ hH (Eventually.of_forall fun y => h.variation y x)

theorem comp_diff (A B : Y →L[ℝ] Z) (U V : X →L[ℝ] Y) :
    ‖A.comp U - B.comp V‖ ≤ ‖A‖ * ‖U - V‖ + ‖A - B‖ * ‖V‖ := by
  calc
    _ ≤ ‖A.comp U - A.comp V‖ + ‖A.comp V - B.comp V‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
      exact add_le_add (A.opNorm_comp_le _) (ContinuousLinearMap.opNorm_comp_le _ V)

theorem Bounds.comp {g : Y → Z} {D' H' : ℝ}
    (hg : Bounds g D' H') (hf : Bounds f D H) (hH' : 0 ≤ H') :
    Bounds (g ∘ f) (D' * D) (D' * H + H' * D ^ 2) := by
  have hD := (norm_nonneg _).trans (hf.first 0)
  have hD' := (norm_nonneg _).trans (hg.first 0)
  refine ⟨hg.diff.comp hf.diff, ?_, ?_⟩
  · intro x
    rw [fderiv_comp x (hg.diff _) (hf.diff x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hg.first _) (hf.first _) (norm_nonneg _) hD')
  · intro x y
    rw [fderiv_comp x (hg.diff _) (hf.diff x), fderiv_comp y (hg.diff _) (hf.diff y)]
    apply (comp_diff _ _ _ _).trans
    calc
      _ ≤ D' * (H * ‖x-y‖) + H' * (D * ‖x-y‖) * D := by
        refine add_le_add (mul_le_mul (hg.first _) (hf.variation x y) (norm_nonneg _) hD') ?_
        exact mul_le_mul ((hg.variation _ _).trans
          (mul_le_mul_of_nonneg_left (hf.lip x y) hH')) (hf.first y) (norm_nonneg _)
          (by positivity)
      _ = _ := by ring

theorem Bounds.weaken (hf : Bounds f D H) {D' H' : ℝ} (hd : D ≤ D') (hh : H ≤ H') :
    Bounds f D' H' :=
  ⟨hf.diff, fun x => (hf.first x).trans hd, fun x y =>
    (hf.variation x y).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))⟩

theorem linear_bounds (A : X →L[ℝ] Y) (h : ∀ x : X, ‖A x‖ ≤ ‖x‖) :
    Bounds A 1 0 := by
  refine ⟨A.differentiable, ?_, ?_⟩
  · intro x
    rw [A.fderiv]
    exact A.opNorm_le_bound zero_le_one (fun y => by simpa only [one_mul] using h y)
  · intro x y
    simp [A.fderiv]

end Differentials


section Products

variable {E : Type*}

/-- A finite ordered product, with the zeroth step acting first. -/
def iterate (F : ℕ → E → E) : ℕ → E → E
  | 0 => id
  | n + 1 => F n ∘ iterate F n

@[simp] theorem iterate_zero (F : ℕ → E → E) : iterate F 0 = id := rfl

theorem iterate_succ (F : ℕ → E → E) (n : ℕ) :
    iterate F (n+1) = F n ∘ iterate F n := rfl

theorem iterate_add (F : ℕ → E → E) (m n : ℕ) :
    iterate F (m + n) = iterate (fun i => F (m + i)) n ∘ iterate F m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, iterate_succ, ih, iterate_succ]; rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : ℕ → E → E} {N : ℕ} {D H L ε t : ℝ}

theorem iterate_diff (hd : ∀ i < N, Differentiable ℝ (F i)) :
    Differentiable ℝ (iterate F N) := by
  induction N with
  | zero => exact differentiable_id
  | succ n ih =>
    exact (hd n (by omega)).comp (ih (fun i hi => hd i (by omega)))

theorem iterate_C2 (hd : ∀ i < N, ContDiff ℝ 2 (F i)) :
    ContDiff ℝ 2 (iterate F N) := by
  induction N with
  | zero => exact contDiff_id
  | succ n ih =>
    exact (hd n (by omega)).comp (ih (fun i hi => hd i (by omega)))

/-- Finite product rule estimate. The exponent 2 appears because a second
variation has two first variations as inputs. -/
theorem iterate_bounds (hD : 1 ≤ D) (hH : 0 ≤ H)
    (hb : ∀ i < N, Bounds (F i) D H) :
    Bounds (iterate F N) (D ^ N) (N * H * (D ^ N) ^ 2) := by
  induction N with
  | zero =>
    simp only [iterate_zero, pow_zero, Nat.cast_zero, zero_mul]
    exact linear_bounds (ContinuousLinearMap.id ℝ E) (fun _ => le_rfl)
  | succ n ih =>
    have h₀ : 0 ≤ D := zero_le_one.trans hD
    have h := (hb n (by omega)).comp (ih (fun i hi => hb i (by omega))) hH
    rw [iterate_succ, Nat.cast_succ, pow_succ']
    refine h.weaken le_rfl ?_
    calc
      _ = n * H * (D ^ n) ^ 2 * D + H * (D ^ n) ^ 2 := by ring
      _ ≤ n * H * (D ^ n) ^ 2 * D ^ 2 + H * (D ^ n) ^ 2 * D ^ 2 := by
        refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD))
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring

/-- Uniform derivative bounds, independent of the length of a discretization.
The duration may be measured in elementary hits or in complete words. -/
theorem uniform_bounds (hL : 0 ≤ L) (hH : 0 ≤ H) (he : 0 ≤ ε) (ht : N * ε ≤ t)
    (hb : ∀ i < N, Bounds (F i) (1 + L * ε) (H * ε)) :
    Bounds (iterate F N) (Real.exp (L * t)) (t * H * Real.exp (L * t) ^ 2) := by
  have hT : 0 ≤ t := (by positivity : (0 : ℝ) ≤ N * ε).trans ht
  have h := power_bound hL he ht
  apply (iterate_bounds (le_add_of_nonneg_right (by positivity)) (by positivity) hb).weaken h
  rw [show N * (H * ε) = (N * ε) * H by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right ht hH)
    (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)

end Products


section Slow

variable {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step with no a priori autonomy assumption. -/
def euler (ε : ℝ) (V : E → E) (x : E) : E := x + ε • V x

theorem euler_fderiv {V : E → E} (h : Differentiable ℝ V) (ε : ℝ) (x : E) :
    fderiv ℝ (euler ε V) x = ContinuousLinearMap.id ℝ E + ε • fderiv ℝ V x :=
  ((hasFDerivAt_id x).add ((h x).hasFDerivAt.const_smul ε)).fderiv

theorem euler_bounds {V : E → E} {D H ε : ℝ} (h : Bounds V D H) (he : 0 ≤ ε) :
    Bounds (euler ε V) (1 + D * ε) (H * ε) := by
  refine ⟨differentiable_id.add (h.diff.const_smul ε), ?_, ?_⟩
  · intro x
    rw [euler_fderiv h.diff]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he, mul_comm D]
    exact add_le_add ContinuousLinearMap.norm_id_le (mul_le_mul_of_nonneg_left (h.first x) he)
  · intro x y
    rw [euler_fderiv h.diff, euler_fderiv h.diff, add_sub_add_left_eq_sub, ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg he]
    exact (mul_le_mul_of_nonneg_left (h.variation x y) he).trans_eq (by ring)

theorem inr_bounds : Bounds (ContinuousLinearMap.inr ℝ Z E) 1 0 :=
  linear_bounds _ (fun x => by simp [Prod.norm_def])

theorem snd_bounds : Bounds (ContinuousLinearMap.snd ℝ Z E) 1 0 :=
  linear_bounds _ (fun x => by rw [Prod.norm_def]; exact le_max_right ‖x.1‖ ‖x.2‖)

/-- Carry the full fast input along unchanged, even as the number of hits grows. -/
def lift (ε : ℝ) (B : Z × E → E) : Z × E → Z × E :=
  euler ε ((ContinuousLinearMap.inr ℝ Z E) ∘ B)

theorem lift_apply (ε : ℝ) (B : Z × E → E) (p : Z × E) :
    lift ε B p = (p.1, p.2 + ε • B p) := by
  rcases p with ⟨z,u⟩
  simp [lift, euler, Prod.mk_add_mk, Prod.smul_mk]

theorem lift_bounds {B : Z × E → E} {D H ε : ℝ} (h : Bounds B D H) (he : 0 ≤ ε) :
    Bounds (lift ε B) (1 + D * ε) (H * ε) := by
  apply euler_bounds _ he
  simpa using (inr_bounds (Z := Z)).comp h le_rfl

/-- The slow state after any chosen prefix of a block. The input `p.1` can be
the entire bounded fast sequence, or the finite product of its relevant entries. -/
def slow (ε : ℝ) (B : ℕ → Z × E → E) (N : ℕ) : Z × E → E :=
  (ContinuousLinearMap.snd ℝ Z E) ∘ iterate (fun i => lift ε (B i)) N

@[simp] theorem slow_zero (ε : ℝ) (B : ℕ → Z × E → E) (p : Z × E) :
    slow ε B 0 p = p.2 := rfl

theorem keeps_fast (ε : ℝ) (B : ℕ → Z × E → E) (n : ℕ) (p : Z × E) :
    (iterate (fun i => lift ε (B i)) n p).1 = p.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, Function.comp_apply, lift_apply, ih]

theorem slow_succ (ε : ℝ) (B : ℕ → Z × E → E) (n : ℕ) (p : Z × E) :
    slow ε B (n + 1) p = slow ε B n p + ε • B n (p.1, slow ε B n p) := by
  simp only [slow, iterate_succ, Function.comp_apply, lift_apply]
  rw [← keeps_fast ε B n p]
  rfl

theorem slow_C2 {B : ℕ → Z × E → E} {N : ℕ} (ε : ℝ)
    (hd : ∀ i < N, ContDiff ℝ 2 (B i)) : ContDiff ℝ 2 (slow ε B N) := by
  apply (ContinuousLinearMap.snd ℝ Z E).contDiff.comp
  refine iterate_C2 (fun i hi => ?_)
  exact contDiff_id.add (((ContinuousLinearMap.inr ℝ Z E).contDiff.comp
    (hd i hi)).const_smul ε)

variable {B : ℕ → Z × E → E} {N : ℕ} {L H ε t : ℝ}

/-- Bounds for the endpoint map, also valid at all intermediate hits.
The norm in the fast data is the norm on `Z` throughout the proof. -/
theorem slow_bounds (hL : 0 ≤ L) (hH : 0 ≤ H) (he : 0 ≤ ε) (ht : N * ε ≤ t)
    (hb : ∀ i < N, Bounds (B i) L H) :
    Bounds (slow ε B N) (Real.exp (L * t)) (t * H * Real.exp (L * t) ^ 2) := by
  have h := uniform_bounds hL hH he ht (fun i hi => lift_bounds (hb i hi) he)
  simpa [slow] using snd_bounds.comp h le_rfl

theorem slow_stability (hL : 0 ≤ L) (hH : 0 ≤ H) (he : 0 ≤ ε) (ht : N * ε ≤ t)
    (hb : ∀ i < N, Bounds (B i) L H) {n : ℕ} (hn : n ≤ N) (z w : Z) (u v : E) :
    ‖slow ε B n (z,u) - slow ε B n (w,v)‖ ≤ Real.exp (L*t) * (‖z-w‖ + ‖u-v‖) := by
  have h := slow_bounds hL hH he (prefix_time he ht hn) (fun i hi => hb i (hi.trans_le hn))
  apply (h.lip (z,u) (w,v)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end Slow


section Matching

variable {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {Ψ : Z × E → E} {D H C M ε : ℝ} {p u v : E} {z w : Z} {A : E →L[ℝ] E}

theorem slice_deriv (h : Differentiable ℝ Ψ) (z : Z) (x : E) :
    HasFDerivAt (fun y => Ψ (z,y)) ((fderiv ℝ Ψ (z,x)).comp (ContinuousLinearMap.inr ℝ Z E)) x := by
  have a : HasFDerivAt (fun y => (z,y)) (ContinuousLinearMap.inr ℝ Z E) x :=
    (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  exact (h (z,x)).hasFDerivAt.comp x a

/-- One comparison at the central point suffices. Variation of the fast input
and the within-block drift are controlled by the joint derivative bound. -/
theorem slice_error (h : Bounds Ψ D H) (hH : 0 ≤ H)
    (hc : ‖fderiv ℝ (fun x => Ψ (0,x)) p - A‖ ≤ C * ε)
    (hw : ‖w‖ ≤ M * ε) (hu : ‖u-p‖ ≤ M * ε) :
    ‖fderiv ℝ (fun x => Ψ (w,x)) u - A‖ ≤ (C + H * M) * ε := by
  have hh : ‖(w,u) - ((0 : Z),p)‖ ≤ M * ε := by
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero] using max_le hw hu
  apply (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (fun x => Ψ (0,x)) p) _).trans
  have h₁ : ‖ContinuousLinearMap.inr ℝ Z E‖ ≤ 1 :=
    (ContinuousLinearMap.inr ℝ Z E).opNorm_le_bound zero_le_one (by
      intro a
      simp [Prod.norm_def])
  rw [(slice_deriv h.diff w u).fderiv, (slice_deriv h.diff 0 p).fderiv,
    ← ContinuousLinearMap.sub_comp]
  rw [(slice_deriv h.diff 0 p).fderiv] at hc
  have h₂ := (h.variation (w,u) (0,p)).trans (mul_le_mul_of_nonneg_left hh hH)
  calc
    _ ≤ H * (M * ε) * 1 + C * ε := add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h₂ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₂))) hc
    _ = _ := by ring


/-- The fast-to-slow term has order one. Only the residual slow-to-slow
derivative gains the small parameter. -/
theorem block_difference (h : Bounds Ψ D H) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hc : ‖fderiv ℝ (fun x => Ψ (0,x)) p - A‖ ≤ C * ε)
    (hw : ‖w‖ ≤ M * ε ^ 2)
    (hu : ‖u-p‖ ≤ M * ε) (hv : ‖v-p‖ ≤ M * ε) :
    ‖Ψ (z,u) - Ψ (w,v) - A (u-v)‖ ≤ D * ‖z-w‖ + (C + H * M) * ε * ‖u-v‖ := by
  have hw' : ‖w‖ ≤ M * ε := hw.trans (mul_le_mul_of_nonneg_left
    (by nlinarith : ε ^ 2 ≤ ε) hM)
  have h₁ : ‖Ψ (z,u) - Ψ (w,u)‖ ≤ D * ‖z-w‖ := by
    simpa [Prod.norm_def] using h.lip (z,u) (w,u)
  have h₂ : ‖Ψ (w,u) - Ψ (w,v) - A (u-v)‖ ≤ (C + H * M) * ε * ‖u-v‖ := by
    refine (convex_closedBall p (M * ε)).norm_image_sub_le_of_norm_fderiv_le'
      (f := fun x => Ψ (w,x)) (fun x _ => (slice_deriv h.diff w x).differentiableAt)
      (fun x hx => slice_error h hH hc hw' ?_) ?_ ?_
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using hu
  rw [show Ψ (z,u) - Ψ (w,v) - A (u-v) =
    (Ψ (z,u) - Ψ (w,u)) + (Ψ (w,u) - Ψ (w,v) - A (u-v)) by abel]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem matching_lip (h : Bounds Ψ D H) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hc : ‖fderiv ℝ (fun x => Ψ (0,x)) p - A‖ ≤ C * ε)
    (hw : ‖w‖ ≤ M * ε ^ 2)
    (hu : ‖u-p‖ ≤ M * ε) (hv : ‖v-p‖ ≤ M * ε) :
    ‖Ψ (z,u) - Ψ (w,v) - A (u-v)‖ ≤
      max D (C + H * M) * (‖z-w‖ + ε * ‖u-v‖) := by
  apply (block_difference h hH hM he he' hc hw hu hv).trans
  rw [mul_add, mul_assoc (C + H * M)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Matching


section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transport one direction along with the value, using the actual differential. -/
def tangent (f : E → E) (p : E × E) : E × E :=
  (f p.1, fderiv ℝ f p.1 p.2)

@[simp] theorem tangent_id (p : E × E) : tangent id p = p := by
  simp [tangent, fderiv_id]

variable {f g : E → E} {x v : E} {M D H R : ℝ}

theorem tangent_comp (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : E × E) :
    tangent (g ∘ f) p = tangent g (tangent f p) := by
  rw [tangent, fderiv_comp _ (hg _) (hf _)]
  rfl

theorem tangent_euler (hf : Differentiable ℝ f) (ε : ℝ) (p : E × E) :
    tangent (euler ε f) p = euler ε (tangent f) p := by
  rw [tangent, euler_fderiv hf]
  rfl

theorem tangent_error (hv : ‖f x - g x‖ ≤ M)
    (hd : ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ M)
    (hR : 1 ≤ R) (hs : ‖v‖ ≤ R) :
    ‖tangent f (x,v) - tangent g (x,v)‖ ≤ M * R := by
  have hp := (norm_nonneg _).trans hv
  rw [norm_prod_le_iff]
  exact ⟨hv.trans (le_mul_of_one_le_right hp hR), (ContinuousLinearMap.le_opNorm
    (fderiv ℝ f x - fderiv ℝ g x) v).trans (mul_le_mul hd hs (norm_nonneg _) hp)⟩

theorem error_of_tangent (h : ∀ v : E, ‖v‖ ≤ 1 →
    ‖tangent f (x,v) - tangent g (x,v)‖ ≤ M) :
    ‖f x - g x‖ ≤ M ∧ ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ M := by
  have h₀ : ‖f x - g x‖ ≤ M := (norm_prod_le_iff.mp (h 0 (by simp))).1
  refine ⟨h₀, ContinuousLinearMap.opNorm_le_of_unit_norm ((norm_nonneg _).trans h₀) ?_⟩
  intro v hv
  exact (norm_prod_le_iff.mp (h v hv.le)).2

/-- It is enough to control the tangent component of the second input.
In the stability argument this is always the limiting trajectory. -/
theorem Bounds.tangent_lip (h : Bounds f D H) (hH : 0 ≤ H)
    (p q : E × E) (hq : ‖q.2‖ ≤ R) :
    ‖tangent f p - tangent f q‖ ≤ (D + H * R) * ‖p-q‖ := by
  have hD := (norm_nonneg _).trans (h.first 0)
  have hR := (norm_nonneg _).trans hq
  have h₁ : ‖p.1-q.1‖ ≤ ‖p-q‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖p.2-q.2‖ ≤ ‖p-q‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [norm_prod_le_iff]
  constructor
  · exact (h.lip p.1 q.1).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
      h₁ (norm_nonneg _) (by positivity))
  change ‖fderiv ℝ f p.1 p.2 - fderiv ℝ f q.1 q.2‖ ≤ _
  calc
    _ ≤ ‖fderiv ℝ f p.1 p.2 - fderiv ℝ f p.1 q.2‖ +
        ‖fderiv ℝ f p.1 q.2 - fderiv ℝ f q.1 q.2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D * ‖p-q‖ + H * ‖p-q‖ * R := by
      rw [← map_sub]
      refine add_le_add (((fderiv ℝ f p.1).le_opNorm _).trans
        (mul_le_mul (h.first _) h₂ (norm_nonneg _) hD)) ?_
      exact ((fderiv ℝ f p.1 - fderiv ℝ f q.1).le_opNorm q.2).trans
        (mul_le_mul ((h.variation _ _).trans (mul_le_mul_of_nonneg_left h₁ hH))
          hq (norm_nonneg _) (by positivity))
    _ = _ := by ring

end Tangent


section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T M S L : ℝ} {r : ℝ → E} {V : E → E}

/-- Uniform speed gives the cost of rounding the duration of a stay. -/
theorem curve_displacement (hd : ∀ t ∈ Icc 0 T, HasDerivAt r (V (r t)) t)
    (hs : ∀ t ∈ Icc 0 T, ‖V (r t)‖ ≤ S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖r b - r a‖ ≤ S * (b-a) := by
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hs
    (show a ∈ Icc 0 T from ⟨ha, hab.trans hb⟩) (show b ∈ Icc 0 T from ⟨ha.trans hab, hb⟩)
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h

/-- Euler's local truncation bound from two applications of the mean value
inequality, also used for the differential of the exact flow. -/
theorem curve_euler (hd : ∀ t ∈ Icc 0 T, HasDerivAt r (V (r t)) t)
    (hs : ∀ t ∈ Icc 0 T, ‖V (r t)‖ ≤ S)
    (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hl : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, ‖V (r a) - V (r b)‖ ≤ L * ‖r a - r b‖)
    {a ε : ℝ} (ha : 0 ≤ a) (he : 0 ≤ ε) (hb : a + ε ≤ T) :
    ‖euler ε V (r a) - r (a+ε)‖ ≤ L * S * ε ^ 2 := by
  have haa : a ≤ a + ε := le_add_of_nonneg_right he
  have haT : a ∈ Icc 0 T := ⟨ha, haa.trans hb⟩
  let w := fun t : ℝ => r t - (t-a) • V (r a)
  have dw : ∀ t ∈ Icc a (a+ε), HasDerivWithinAt w (V (r t) - V (r a)) (Icc a (a+ε)) t := by
    intro t ht
    have h₁ : HasDerivAt (fun s => (s-a) • V (r a)) (V (r a)) t := by
      simpa using ((hasDerivAt_id t).sub_const a).smul_const (V (r a))
    exact ((hd t ⟨ha.trans ht.1, ht.2.trans hb⟩).sub h₁).hasDerivWithinAt
  have hw : ∀ t ∈ Icc a (a+ε), ‖V (r t) - V (r a)‖ ≤ L * (S * ε) := by
    intro t ht
    have h₁ := curve_displacement hd hs ha ht.1 (ht.2.trans hb)
    have h₂ : t - a ≤ ε := by linarith [ht.2]
    exact (hl t ⟨ha.trans ht.1, ht.2.trans hb⟩ a haT).trans
      (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ hS)) hL)
  have h := (convex_Icc a (a+ε)).norm_image_sub_le_of_norm_hasDerivWithin_le dw hw
    (left_mem_Icc.mpr haa) (right_mem_Icc.mpr haa)
  simp only [w, add_sub_cancel_left, sub_self, zero_smul, sub_zero, Real.norm_of_nonneg he] at h
  rw [norm_sub_rev, euler, ← sub_sub, sub_right_comm]
  exact h.trans_eq (by ring)


/-- A unit variation of the limiting flow stays uniformly bounded on a fixed
slow interval. -/
theorem tangent_growth (hV : Bounds V M M) (hM : 0 ≤ M)
    {p : ℝ → E × E} (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (tangent V (p t)) t)
    (h0 : ‖(p 0).2‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖(p s).2‖ ≤ Real.exp (M*T) := by
  have h (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun a => (p a).2) (fderiv ℝ V (p t).1 (p t).2) t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hp t ht)
  have bound := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun a => (p a).2) (f' := fun a => fderiv ℝ V (p a).1 (p a).2) (K := M) (ε := 0)
    (fun a ha => (h a ha).continuousAt.continuousWithinAt)
    (fun a ha => (h a (Ico_subset_Icc_self ha)).hasDerivWithinAt) h0
    (fun a _ => by
      rw [add_zero]
      exact (fderiv ℝ V (p a).1).le_of_opNorm_le (hV.first _) _) s hs
  rw [gronwallBound_ε0, one_mul, sub_zero] at bound
  exact bound.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hM))


theorem tangent_speed (hV : Bounds V M M) (hM : 0 ≤ M)
    {p : ℝ → E × E} (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (tangent V (p t)) t)
    (h0 : ‖(p 0).2‖ ≤ 1)
    (hv : ∀ t ∈ Icc 0 T, ‖V (p t).1‖ ≤ M) (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖tangent V (p s)‖ ≤ M * Real.exp (M*T) := by
  have ht := hs.1.trans hs.2
  rw [norm_prod_le_iff]
  refine ⟨(hv _ hs).trans (le_mul_of_one_le_right hM (Real.one_le_exp (by positivity))), ?_⟩
  exact ((fderiv ℝ V (p s).1).le_opNorm _).trans
    (mul_le_mul (hV.first _) (tangent_growth hV hM hp h0 hs) (norm_nonneg _) hM)

end Curves


section Words

open Increments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ε δ M T : ℝ} {m : ℕ} {B : ℕ → E → E}

/-- Differential Lipschitz constant per complete word, divided by `ε`. -/
def wordVariation (M : ℝ) := 90 * M * Real.exp (M * 90) ^ 2

/-- Lipschitz increase of one word on values and variations. -/
def wordGrowth (M T : ℝ) := 180 * M + wordVariation M * Real.exp (M * T)

/-- Combined Taylor and locality error multiplier for one word. -/
def wordCost (M T : ℝ) :=
  cost M * Real.exp (M*T) + (M + M * Real.exp (M*T)) * (M * Real.exp (M*T))

theorem wordCost_nonneg (hM : 0 ≤ M) (T : ℝ) : 0 ≤ wordCost M T := by
  have := cost_nonneg hM
  unfold wordCost
  positivity

theorem wordGrowth_nonneg (hM : 0 ≤ M) (T : ℝ) : 0 ≤ wordGrowth M T := by
  unfold wordGrowth wordVariation
  positivity

theorem word_eq_iterate (ε : ℝ) (B : ℕ → E → E) (m : ℕ) :
    word ε B m = iterate (fun j => euler ε (B j)) m := by
  induction m with
  | zero => rfl
  | succ n ih => ext x; rw [word_succ, ih, iterate_succ]; rfl

/-- One word may contain ninety elementary hits. Its first derivative is
still `I + O(ε)` and the Lipschitz constant of that derivative is `O(ε)`. -/
theorem word_bounds (hb : ArcBounds B m M) (hm : m ≤ 90)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hM : 0 ≤ M) (hs : 180 * ε * M ≤ 1) :
    Bounds (word ε B m) (1 + 180 * M * ε) (wordVariation M * ε) := by
  have hmr : (m : ℝ) ≤ 90 := by exact_mod_cast hm
  refine ⟨hb.differentiable ε le_rfl, ?_, ?_⟩
  · intro x
    have hd := (hb.first_variation he hM hs hm le_rfl x).1
    apply (norm_le_norm_sub_add _ (ContinuousLinearMap.id ℝ E)).trans
    apply (add_le_add hd ContinuousLinearMap.norm_id_le).trans
    linarith [mul_le_mul_of_nonneg_right hmr (mul_nonneg he hM)]
  · intro x y
    have hsteps : ∀ j < m, Bounds (euler ε (B j)) (1 + M * ε) (M * ε) := by
      intro j hj
      exact euler_bounds ⟨hb.diff j hj, hb.deriv j hj, hb.deriv_lip j hj⟩ he
    have h := iterate_bounds (F := fun j => euler ε (B j))
      (le_add_of_nonneg_right (by positivity)) (by positivity) hsteps
    have hd : (1 + M * ε) ^ m ≤ Real.exp (M * 90) :=
      power_bound hM he ((mul_le_of_le_one_right (by positivity) he').trans hmr)
    rw [word_eq_iterate]
    apply (h.variation x y).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ 90 * (M * ε) * Real.exp (M*90) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hmr (by positivity))
          (pow_le_pow_left₀ (by positivity) hd 2) (by positivity) (by positivity)
      _ = _ := by unfold wordVariation; ring

/-- Frozen sums are required only at the exact slow input of this word.
In particular the auxiliary cutoff away from the orbit can be arbitrary. -/
structure FrozenAt (ε δ M : ℝ) (B : ℕ → E → E) (m : ℕ) (V : E → E) (x : E) : Prop where
  value : ‖(∑ j ∈ range m, B j x) - V x‖ ≤ M * (ε + δ)
  deriv : ‖(∑ j ∈ range m, fderiv ℝ (B j) x) - fderiv ℝ V x‖ ≤ M * (ε + δ)



/-- At a word boundary, transport of the value and of one tangent vector
has the same error budget. The exponential factor comes from the variation
of the limiting trajectory measured from the start of the stay. -/
theorem word_consistency {V : E → E} {p : ℝ → E × E}
    (hb : ArcBounds B m M) (hm : m ≤ 90) (hδ : 0 ≤ δ)
    (he : 0 ≤ ε) (hM : 0 ≤ M) (hs : 180 * ε * M ≤ 1)
    (hV : Bounds V M M)
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (tangent V (p t)) t) (h0 : ‖(p 0).2‖ ≤ 1)
    (hv : ∀ t ∈ Icc 0 T, ‖V (p t).1‖ ≤ M)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a + ε ≤ T)
    (hf : FrozenAt ε δ M B m V (p a).1) :
    ‖tangent (word ε B m) (p a) - p (a+ε)‖ ≤ wordCost M T * (ε ^ 2 + ε * δ) := by
  have haT : a ∈ Icc 0 T := ⟨ha, (le_add_of_nonneg_right he).trans ha'⟩
  have ht : 0 ≤ T := ha.trans haT.2
  have hR := Real.one_le_exp (mul_nonneg hM ht)
  have hv₀ := tangent_growth hV hM hp h0 haT
  have hwr := word_error hb he hδ hM hs hm hf.value hf.deriv
  have hd : ‖fderiv ℝ (word ε B m) (p a).1 - fderiv ℝ (euler ε V) (p a).1‖ ≤
      cost M * (ε ^ 2 + ε * δ) := by
    rw [euler_fderiv hV.diff]
    exact hwr.2
  have hw : ‖tangent (word ε B m) (p a) - tangent (euler ε V) (p a)‖ ≤
      cost M * (ε ^ 2 + ε * δ) * Real.exp (M*T) :=
    tangent_error hwr.1 hd hR hv₀
  rw [tangent_euler hV.diff] at hw
  have hflow := curve_euler hp (tangent_speed hV hM hp h0 hv)
    (show 0 ≤ M + M * Real.exp (M*T) by positivity) (by positivity)
    (fun a _ b hb' => hV.tangent_lip hM (p a) (p b) (tangent_growth hV hM hp h0 hb')) ha he ha'
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hw hflow).trans ?_)
  unfold wordCost
  linarith [show 0 ≤ (M + M * Real.exp (M*T)) * (M * Real.exp (M*T)) * (ε * δ) by positivity]

/-- Propagate an existing error through the same nonautonomous word. -/
theorem word_stability (hb : ArcBounds B m M) (hm : m ≤ 90)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hM : 0 ≤ M) (hs : 180 * ε * M ≤ 1)
    (x y : E × E) (hy : ‖y.2‖ ≤ Real.exp (M*T)) :
    ‖tangent (word ε B m) x - tangent (word ε B m) y‖ ≤
      (1 + wordGrowth M T * ε) * ‖x-y‖ := by
  have h := word_bounds hb hm he he' hM hs
  apply (h.tangent_lip (by unfold wordVariation; positivity) x y hy).trans_eq
  unfold wordGrowth
  ring

end Words


section Stays

open Increments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ε γ M T : ℝ} {m N : ℕ} {B : ℕ → ℕ → E → E} {δ : ℕ → ℝ}
  {V : E → E}

/-- Ordered product of whole words along one stay. -/
def run (ε : ℝ) (B : ℕ → ℕ → E → E) (m n : ℕ) : E → E :=
  iterate (fun i => word ε (B i) m) n

/-- Uniform error multiplier before rounding the final time. -/
def meshCost (M T γ : ℝ) :=
  Real.exp (wordGrowth M T * T) * (wordCost M T * (T + 2 / (1 - γ)))

/-- Uniform error multiplier for the duration prescribed in slow time. -/
def stayCost (M T γ : ℝ) := meshCost M T γ + M * Real.exp (M*T)

theorem stayCost_nonneg (hM : 0 ≤ M) (ht : 0 ≤ T) (hg : γ < 1) :
    0 ≤ stayCost M T γ := by
  have := wordCost_nonneg hM T
  have := sub_pos.mpr hg
  unfold stayCost meshCost
  positivity

/-- Control at every word boundary up to the end of a stay. Here `δ` is
allowed to depend on both the stay and the detuning. -/
theorem mesh_error {p : ℝ → E × E}
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hM : 0 ≤ M) (hs : 180 * ε * M ≤ 1)
    (ht : N * ε ≤ T) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hm : m ≤ 90)
    (hd : ∀ i < N, 0 ≤ δ i ∧ δ i ≤ γ ^ i + γ ^ (N - 1 - i))
    (hb : ∀ i < N, ArcBounds (B i) m M)
    (hV : Bounds V M M)
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (tangent V (p t)) t) (h0 : ‖(p 0).2‖ ≤ 1)
    (hv : ∀ t ∈ Icc 0 T, ‖V (p t).1‖ ≤ M)
    (hf : ∀ i < N, FrozenAt ε (δ i) M (B i) m V (p (i * ε)).1) :
    ‖tangent (run ε B m N) (p 0) - p (N * ε)‖ ≤ meshCost M T γ * ε := by
  let u (i : ℕ) := ‖tangent (run ε B m i) (p 0) - p (i * ε)‖
  let e (i : ℕ) := wordCost M T * (ε ^ 2 + ε * δ i)
  have epos (i : ℕ) (hi : i < N) : 0 ≤ e i := by
    exact mul_nonneg (wordCost_nonneg hM T) (add_nonneg (sq_nonneg _) (mul_nonneg he (hd i hi).1))
  have hz : u 0 = 0 := by simp [u, run]
  have step (i : ℕ) (hi : i < N) :
      u (i+1) ≤ (1 + wordGrowth M T * ε) * u i + e i := by
    have ha : 0 ≤ (i : ℝ) * ε := by positivity
    have ha' : (i : ℝ) * ε + ε ≤ T := by
      simpa [add_mul] using prefix_time he ht (show i + 1 ≤ N from hi)
    have hdi : Differentiable ℝ (run ε B m i) :=
      iterate_diff (F := fun j => word ε (B j) m)
        (fun j hj => (hb j (hj.trans hi)).differentiable ε le_rfl)
    have hv₀ := tangent_growth hV hM hp h0
      (show (i : ℝ) * ε ∈ Icc 0 T from ⟨ha, prefix_time he ht hi.le⟩)
    have h₁ := word_stability (hb i hi) hm he he' hM hs (tangent (run ε B m i) (p 0))
      (p (i * ε)) hv₀
    have h₂ := word_consistency (hb i hi) hm (hd i hi).1 he hM hs hV hp h0 hv ha ha' (hf i hi)
    have hrun : run ε B m (i + 1) = word ε (B i) m ∘ run ε B m i := rfl
    unfold u
    rw [hrun, tangent_comp hdi ((hb i hi).differentiable ε le_rfl), Nat.cast_succ,
      add_mul, one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  have h := gronwall (wordGrowth_nonneg hM T) he ht hz.ge epos step
  rw [hz, zero_add] at h
  apply h.trans
  have hbgt := stay_budget hγ hγ' (wordCost_nonneg hM T) he ht (fun i hi => (hd i hi).2)
  exact (mul_le_mul_of_nonneg_left hbgt (Real.exp_pos _).le).trans_eq (by unfold meshCost; ring)


/-- For one stay, floor rounding and every word-boundary error are combined
in a single constant, independent of ε, of the itinerary and of the fast code.
The last three assumptions express the ODE, its first variation and a
bound on the field *only along the reference orbit*. -/
theorem stay_c1 {φ : ℝ → E → E} {x : E}
    (he : 0 < ε) (he' : ε ≤ 1) (hM : 0 ≤ M) (hs : 180 * ε * M ≤ 1)
    (ht : 0 ≤ T) (hN : N = ⌊T / ε⌋₊)
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (hm : m ≤ 90)
    (hd : ∀ i < N, 0 ≤ δ i ∧ δ i ≤ γ ^ i + γ ^ (N - 1 - i))
    (hb : ∀ i < N, ArcBounds (B i) m M)
    (hf : ∀ i < N, FrozenAt ε (δ i) M (B i) m V (φ (i * ε) x))
    (hV : Bounds V M M) (hφ : φ 0 = id)
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => φ s x) (V (φ t x)) t)
    (hvar : ∀ v : E, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => fderiv ℝ (φ s) x v)
      (fderiv ℝ V (φ t x) (fderiv ℝ (φ t) x v)) t)
    (hv : ∀ t ∈ Icc 0 T, ‖V (φ t x)‖ ≤ M) :
    ‖run ε B m N x - φ T x‖ ≤ stayCost M T γ * ε ∧
      ‖fderiv ℝ (run ε B m N) x - fderiv ℝ (φ T) x‖ ≤ stayCost M T γ * ε := by
  obtain ⟨h₁,h₂⟩ : N * ε ≤ T ∧ T - N * ε < ε := hN.symm ▸ rounding ht he
  apply error_of_tangent
  intro v hvs
  let p (t : ℝ) := tangent (φ t) (x,v)
  have hz : p 0 = (x,v) := by simp [p, hφ]
  have hp' : ∀ t ∈ Icc 0 T, HasDerivAt p (tangent V (p t)) t :=
    fun t ht' => (hp t ht').prodMk (hvar v t ht')
  have hvs' : ‖(p 0).2‖ ≤ 1 := by rw [hz]; exact hvs
  have hmesh := mesh_error he.le he' hM hs h₁ hγ hγ' hm hd hb hV hp' hvs' hv hf
  rw [hz] at hmesh
  have htime := curve_displacement hp' (tangent_speed hV hM hp' hvs' hv)
    (by positivity) h₁ le_rfl
  rw [norm_sub_rev] at htime
  have htime' := htime.trans (mul_le_mul_of_nonneg_left h₂.le (by positivity))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hmesh htime').trans_eq (by unfold stayCost; ring))

end Stays


section Concatenation

variable {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Advance through a block from an arbitrary offset, with zero fast input. -/
def slice (ε : ℝ) (B : ℕ → Z × E → E) (a n : ℕ) : E → E :=
  iterate (fun j => euler ε (fun x => B (a+j) (0,x))) n

def chunk (B : ℕ → Z × E → E) (a m i j : ℕ) (x : E) : E :=
  B (a + (i*m + j)) (0,x)

theorem slice_origin (ε : ℝ) (B : ℕ → Z × E → E) (n : ℕ) :
    slice ε B 0 n = fun x => slow ε B n (0,x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [slow_succ]
    unfold slice at ih ⊢
    rw [iterate_succ, ih, Function.comp_apply, Nat.zero_add]
    rfl


omit [NormedSpace ℝ Z] in
theorem slice_split (ε : ℝ) (B : ℕ → Z × E → E) (a b c : ℕ) :
    slice ε B a (b+c) = slice ε B (a+b) c ∘ slice ε B a b := by
  unfold slice
  rw [iterate_add]
  simp only [Nat.add_assoc]

omit [NormedSpace ℝ Z] in
theorem slice_run (ε : ℝ) (B : ℕ → Z × E → E) (a m n : ℕ) :
    slice ε B a (n*m) = run ε (chunk B a m) m n := by
  induction n with
  | zero => simp [slice, run]
  | succ n ih =>
    rw [Nat.succ_mul, slice_split, ih]
    unfold run
    rw [iterate_succ, word_eq_iterate]
    simp only [slice, Nat.add_assoc]
    rfl

/-- Value and derivative estimates used when feeding the output of one stay
to the next. `f` is the discretization, `φ` the prescribed exact map. -/
structure Approx (f φ : E → E) (x : E) (ε C : ℝ) : Prop where
  bounds : Bounds f C C
  reference : Differentiable ℝ φ
  value : ‖f x - φ x‖ ≤ C * ε
  deriv : ‖fderiv ℝ f x - fderiv ℝ φ x‖ ≤ C * ε

theorem approx_id (x : E) {ε : ℝ} (he : 0 ≤ ε) : Approx id id x ε 1 := by
  refine ⟨(linear_bounds (ContinuousLinearMap.id ℝ E) (fun _ => le_rfl)).weaken
    le_rfl zero_le_one, differentiable_id, ?_, ?_⟩ <;> simp [he]

/-- Uniform constant for two consecutive portions. -/
def joinCost (A B : ℝ) := B * A + B * A ^ 2 + 2 * B * A + B + 2 * A * B * (A + 1)


/-- At the next exact point, use the C¹ estimate there, then control the
change in input by the derivative Lipschitz bound of the discrete map. -/
theorem Approx.comp {f g φ ψ : E → E} {x : E} {ε A B : ℝ}
    (hf : Approx f φ x ε A) (hg : Approx g ψ (φ x) ε B)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Approx (g ∘ f) (ψ ∘ φ) x ε (joinCost A B) := by
  have hA := (norm_nonneg _).trans (hf.bounds.first 0)
  have hB := (norm_nonneg _).trans (hg.bounds.first 0)
  have hb : B * A + B * A ^ 2 ≤ joinCost A B := by
    unfold joinCost
    linarith [show 0 ≤ 2 * B * A + B + 2 * A * B * (A + 1) by positivity]
  have h₁ : ‖fderiv ℝ φ x‖ ≤ 2 * A := by
    have h := norm_le_norm_sub_add (fderiv ℝ φ x) (fderiv ℝ f x)
    rw [norm_sub_rev] at h
    linarith [hf.deriv, hf.bounds.first x, mul_le_of_le_one_right hA he']
  have h₂ : ‖fderiv ℝ g (f x) - fderiv ℝ ψ (φ x)‖ ≤ B * (A * ε) + B * ε := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add ((hg.bounds.variation _ _).trans
        (mul_le_mul_of_nonneg_left hf.value hB)) hg.deriv)
  refine ⟨(hg.bounds.comp hf.bounds hB).weaken
    ((le_add_of_nonneg_right (by positivity)).trans hb) hb,
    hg.reference.comp hf.reference, ?_, ?_⟩
  · calc
      _ ≤ B * (A * ε) + B * ε := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add ((hg.bounds.lip (f x) (φ x)).trans
          (mul_le_mul_of_nonneg_left hf.value hB)) hg.value)
      _ = (B*A+B)*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        unfold joinCost
        linarith [show 0 ≤ B * A ^ 2 + 2 * B * A + 2 * A * B * (A + 1) by positivity]) he
  · rw [fderiv_comp x (hg.bounds.diff _) (hf.bounds.diff _),
      fderiv_comp x (hg.reference _) (hf.reference _)]
    apply (comp_diff _ _ _ _).trans
    calc
      _ ≤ B * (A * ε) + (B * (A * ε) + B * ε) * (2 * A) :=
        add_le_add (mul_le_mul (hg.bounds.first _) hf.deriv (norm_nonneg _) hB)
          (mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity))
      _ = (B*A + 2*A*B*(A+1))*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        unfold joinCost
        linarith [show 0 ≤ B * A ^ 2 + 2 * B * A + B by positivity]) he

end Concatenation

end Kirchhoff.Slow.Discretize
