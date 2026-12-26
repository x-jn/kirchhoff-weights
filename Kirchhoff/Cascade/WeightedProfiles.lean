module

public import Kirchhoff.Cascade.UniformInverse
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exponentially weighted variational profiles

The central flight joins the two cut nodes 0 and 1. On switches the
external slot has the additional weight exp (−α d), where d is the
number of returns to the nearer cut. Throughout a generation the common
scalar factor δ cancels from the conjugated recurrence.

In a common eigenbasis at each end, a derivative approaching the marked
return exponentially gives a regular weighted profile. The change of
weights is exactly exp (−α) on the initial half and exp α on the final
half. Both are within the marked spectral gap.
-/

noncomputable section

namespace Kirchhoff.Cascade.UniformInverse

open Filter Set
open scoped Topology

section Conjugation

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Moving frame, mapping the adapted coordinates to physical coordinates. -/
def conjugate (A : ℤ → V →L[ℝ] V) (E : ℤ → W ≃L[ℝ] V) (i : ℤ) : W →L[ℝ] W :=
  (E (i+1)).symm.toContinuousLinearMap.comp
    ((A i).comp (E i).toContinuousLinearMap)

@[simp] theorem conjugate_apply (A : ℤ → V →L[ℝ] V) (E : ℤ → W ≃L[ℝ] V)
    (i : ℤ) (x : W) :
    conjugate A E i x = (E (i+1)).symm (A i (E i x)) := rfl

/-- Residuals are divided by the weight at the receiving node. -/
theorem scaled_residual (A : ℤ → V →L[ℝ] V) (E : ℤ → W ≃L[ℝ] V)
    {δ : ℝ} (hd : 0 < δ) (i : ℤ) (x y : W) :
    δ⁻¹ • (E (i+1)).symm (δ • E (i+1) y - A i (δ • E i x)) =
      y - conjugate A E i x := by
  simp only [map_sub, map_smul, ContinuousLinearEquiv.symm_apply_apply, conjugate_apply,
    smul_sub, inv_smul_smul₀ hd.ne']

/-- No inverse-frame bound on the whole line is needed to pull back the
trivial-kernel test. Only the forward frames must be uniformly bounded. -/
theorem TrivialKernel.conjugate {A : ℤ → V →L[ℝ] V} (hA : TrivialKernel A)
    (E : ℤ → W ≃L[ℝ] V)
    (hb : ∃ C : ℝ, ∀ i x, ‖E i x‖ ≤ C * ‖x‖) :
    TrivialKernel (conjugate A E) := by
  obtain ⟨C,hC⟩ := hb
  rintro x ⟨M,hM⟩ hx i
  have h := hA (fun j => E j (x j))
    ⟨|C| * M, fun j => (hC j _).trans
      (mul_le_mul (le_abs_self _) (hM j) (norm_nonneg _) (abs_nonneg _))⟩
    (fun j => by rw [hx, conjugate_apply, ContinuousLinearEquiv.apply_symm_apply]) i
  exact (E i).injective (by rw [map_zero]; exact h)


/-- Tangent vectors bounded in negative or positive time, respectively. -/
def Past (A : ℤ → V →L[ℝ] V) (v : V) : Prop :=
  ∃ x : ℤ → V, ∃ M : ℝ, x 0 = v ∧ (∀ i ≤ 0, ‖x i‖ ≤ M) ∧
    ∀ i < 0, x (i+1) = A i (x i)

def Future (A : ℤ → V →L[ℝ] V) (v : V) : Prop :=
  ∃ x : ℤ → V, ∃ M : ℝ, x 0 = v ∧ (∀ i ≥ 0, ‖x i‖ ≤ M) ∧
    ∀ i ≥ 0, x (i+1) = A i (x i)

/-- The transversality test at one cut works in both section dimensions. -/
theorem trivial_iff_cut {A : ℤ → V →L[ℝ] V} (hi : ∀ i, Function.Injective (A i)) :
    TrivialKernel A ↔ ∀ v, Past A v → Future A v → v = 0 := by
  constructor
  · rintro h v ⟨x,M,hx,hx',hx''⟩ ⟨y,N,hy,hy',hy''⟩
    let z (i : ℤ) := if i < 0 then x i else y i
    have neg (i : ℤ) (h : i ≤ 0) : z i = x i := by
      rcases h.eq_or_lt with he|hl
      · simp [z, he, hx, hy]
      · simp [z, hl]
    have pos (i : ℤ) (h : 0 ≤ i) : z i = y i := ite_eq_right h.not_gt
    have hz : ∀ i, ‖z i‖ ≤ max M N := by
      intro i
      rcases le_total i 0 with hneg|hpos
      · rw [neg i hneg]
        exact (hx' i hneg).trans (le_max_left _ _)
      · rw [pos i hpos]
        exact (hy' i hpos).trans (le_max_right _ _)
    have heq : ∀ i, z (i+1) = A i (z i) := by
      intro i
      rcases lt_or_ge i 0 with hneg|hpos
      · rw [neg i hneg.le, neg (i+1) (by omega), hx'' i hneg]
      · rw [pos i hpos, pos (i+1) (by omega), hy'' i hpos]
    rw [← hx, ← neg 0 le_rfl]
    exact h z ⟨_,hz⟩ heq 0
  · rintro h x ⟨M,hM⟩ hx i
    have h₀ := h (x 0) ⟨x,M,rfl,fun i _ => hM i,fun i _ => hx i⟩
      ⟨x,M,rfl,fun i _ => hM i,fun i _ => hx i⟩
    induction i using Int.inductionOn' (b := 0) with
    | zero => exact h₀
    | succ i _ ih => rw [hx i, ih, map_zero]
    | pred i _ ih =>
      apply hi (i-1)
      rw [← hx, sub_add_cancel, ih, map_zero]

end Conjugation

namespace Profile

/-- Distance to the cut on the relevant half-stay. -/
def distance (i : ℤ) : ℝ := if i ≤ 0 then -(i:ℝ) else (i:ℝ) - 1

theorem distance_nonneg (i : ℤ) : 0 ≤ distance i := by
  unfold distance
  split
  · exact neg_nonneg.mpr (by exact_mod_cast ‹i ≤ 0›)
  · exact sub_nonneg.mpr (by exact_mod_cast (show (1:ℤ) ≤ i by omega))

theorem distance_left : Tendsto distance atBot atTop := by
  have h : Tendsto (fun i : ℤ => (i:ℝ)) atBot atBot :=
    tendsto_intCast_atBot_iff.2 tendsto_id
  apply (tendsto_neg_atBot_atTop.comp h).congr'
  filter_upwards [eventually_le_atBot (0:ℤ)] with i hi
  simp [distance, hi]

theorem distance_right : Tendsto distance atTop atTop := by
  have h : Tendsto (fun i : ℤ => (i:ℝ)) atTop atTop := tendsto_intCast_atTop_atTop
  apply (tendsto_atTop_add_const_right _ (-1 : ℝ) h).congr'
  filter_upwards [eventually_gt_atTop (0:ℤ)] with i hi
  simp [distance, hi.not_ge, sub_eq_add_neg]


theorem distance_left_step (i : ℤ) (hi : i < 0) :
    distance (i+1) = distance i - 1 := by
  simp only [distance, ite_eq_left hi.le, ite_eq_left (show i+1 ≤ 0 by omega), Int.cast_add, Int.cast_one]
  ring

theorem distance_right_step (i : ℤ) (hi : 0 < i) :
    distance (i+1) = distance i + 1 := by
  simp only [distance, ite_eq_right hi.not_ge, ite_eq_right (show ¬i+1 ≤ 0 by omega),
    Int.cast_add, Int.cast_one]
  ring

variable {J : Type*} [Fintype J]

/-- Internal slots have exponent zero. -/
def exponent (α : ℝ) (ext : J → Bool) (j : J) : ℝ := if ext j then α else 0

omit [Fintype J] in
theorem exponent_range {α : ℝ} (ha : 0 ≤ α) (ext : J → Bool) (j : J) :
    0 ≤ exponent α ext j ∧ exponent α ext j ≤ α := by
  unfold exponent
  split <;> exact ⟨by linarith, by linarith⟩

def weight (α : ℝ) (ext : J → Bool) (i : ℤ) (j : J) : ℝ :=
  Real.exp (-(exponent α ext j) * distance i)

omit [Fintype J] in
theorem weight_pos (α : ℝ) (ext : J → Bool) (i : ℤ) (j : J) :
    0 < weight α ext i j := Real.exp_pos _

omit [Fintype J] in
theorem weight_le {α : ℝ} (ha : 0 ≤ α) (ext : J → Bool) (i : ℤ) (j : J) :
    weight α ext i j ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (exponent_range ha ext j).1) (distance_nonneg i))

omit [Fintype J] in
theorem inv_weight_le {α : ℝ} (ha : 0 ≤ α) (ext : J → Bool) (i : ℤ) (j : J) :
    (weight α ext i j)⁻¹ ≤ Real.exp (α * distance i) := by
  rw [weight, ← Real.exp_neg, neg_mul, neg_neg, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (exponent_range ha ext j).2 (distance_nonneg i)


/-- The frame maps the unit ball to the weighted box at that node. -/
def scale (α : ℝ) (ext : J → Bool) (i : ℤ) : Space J ≃L[ℝ] Space J :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z j => weight α ext i j • z j
    invFun := fun z j => (weight α ext i j)⁻¹ • z j
    map_add' := fun x y => by funext j; exact smul_add _ _ _
    map_smul' := fun a x => by funext j; exact smul_comm (weight α ext i j) a (x j)
    left_inv := fun x => by
      funext j
      exact inv_smul_smul₀ (weight_pos α ext i j).ne' _
    right_inv := fun x => by
      funext j
      exact smul_inv_smul₀ (weight_pos α ext i j).ne' _ }

@[simp] theorem scale_apply (α : ℝ) (ext : J → Bool) (i : ℤ) (x : Space J) (j : J) :
    scale α ext i x j = weight α ext i j • x j := rfl

@[simp] theorem inverse_apply (α : ℝ) (ext : J → Bool) (i : ℤ) (x : Space J) (j : J) :
    (scale α ext i).symm x j = (weight α ext i j)⁻¹ • x j := rfl

theorem scale_bound {α : ℝ} (ha : 0 ≤ α) (ext : J → Bool) (i : ℤ) (x : Space J) :
    ‖scale α ext i x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  rw [scale_apply, norm_smul, Real.norm_of_nonneg (weight_pos _ _ _ _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le ha ext i j)).trans
    (norm_le_pi_norm _ _)

theorem inverse_bound {α : ℝ} (ha : 0 ≤ α) (ext : J → Bool) (i : ℤ) (x : Space J) :
    ‖(scale α ext i).symm x‖ ≤ Real.exp (α * distance i) * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).2
  intro j
  rw [inverse_apply, norm_smul, norm_inv, Real.norm_of_nonneg (weight_pos _ _ _ _).le]
  exact mul_le_mul (inv_weight_le ha ext i j) (norm_le_pi_norm _ _)
    (norm_nonneg _) (Real.exp_pos _).le

/-- Both scalar inequalities on each pair, with exactly the denominators
used at the receiving node. -/
theorem scaled_box {δ : ℝ} (hδ : 0 < δ) (α : ℝ) (ext : J → Bool) (i : ℤ)
    (x : Space J) {R : ℝ} (hR : 0 ≤ R) :
    ‖δ⁻¹ • (scale α ext i).symm x‖ ≤ R ↔
      ∀ j, ‖x j‖ ≤ (δ * weight α ext i j) * R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  apply forall_congr'
  intro j
  have hp := weight_pos α ext i j
  rw [Pi.smul_apply, inverse_apply, norm_smul, norm_smul, norm_inv, norm_inv,
    Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hδ,
    inv_mul_le_iff₀ hp, ← mul_assoc, mul_comm (weight α ext i j) δ]


/-- The two eigenvalues need not be positive. -/
def diagonal (u s : J → ℝ) : Operator J :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z j => (u j * (z j).1, s j * (z j).2)
    map_add' := by
      intro z z'
      funext j
      simp [mul_add, Prod.mk_add_mk]
    map_smul' := by
      intro a z
      funext j
      simp [mul_left_comm, Prod.smul_mk] }

@[simp] theorem diagonal_apply (u s : J → ℝ) (z : Space J) (j : J) :
    diagonal u s z j = (u j * (z j).1, s j * (z j).2) := rfl

/-- In one step the signed change of distance is −1, 0, or 1. -/
def factor (α : ℝ) (ext : J → Bool) (b : ℝ) (j : J) : ℝ :=
  Real.exp (exponent α ext j * b)

omit [Fintype J] in
theorem weight_ratio (α : ℝ) (ext : J → Bool) {i : ℤ} {b : ℝ}
    (hi : distance (i+1) = distance i + b) (j : J) :
    (weight α ext (i+1) j)⁻¹ * weight α ext i j = factor α ext b j := by
  rw [weight, weight, ← Real.exp_neg, ← Real.exp_add, factor, hi]
  congr 1
  ring

theorem conjugate_diagonal (α : ℝ) (ext : J → Bool) (u s : J → ℝ) {i : ℤ}
    {b : ℝ} (hi : distance (i+1) = distance i + b) :
    conjugate (fun _ => diagonal u s) (scale α ext) i =
      diagonal (factor α ext b * u) (factor α ext b * s) := by
  apply ContinuousLinearMap.ext
  intro z
  funext j
  simp only [conjugate_apply, inverse_apply, diagonal_apply, scale_apply,
    Pi.mul_apply, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← weight_ratio α ext hi j]
  congr 1 <;> ring

/-- A strict hyperbolic margin in every block of the common period map. -/
def Gap (μ : ℝ) (u s : J → ℝ) : Prop :=
  ∀ j, Real.exp μ ≤ |u j| ∧ |s j| ≤ Real.exp (-μ)


omit [Fintype J] in
theorem factor_range {α : ℝ} (ha : 0 ≤ α) (ext : J → Bool) {b : ℝ}
    (hb : |b| ≤ 1) (j : J) :
    Real.exp (-α) ≤ factor α ext b j ∧ factor α ext b j ≤ Real.exp α := by
  obtain ⟨he,he'⟩ := exponent_range ha ext j
  have hh : |exponent α ext j * b| ≤ α := by
    rw [abs_mul, abs_of_nonneg he]
    exact (mul_le_of_le_one_right he hb).trans he'
  simpa only [factor, Real.exp_le_exp] using abs_le.mp hh

omit [Fintype J] in
theorem Gap.scaled {α μ : ℝ} {u s : J → ℝ} (h : Gap μ u s)
    (ha : 0 ≤ α) (ext : J → Bool) {b : ℝ} (hb : |b| ≤ 1) :
    Gap (μ-α) (factor α ext b * u) (factor α ext b * s) := by
  intro j
  obtain ⟨h₁,h₂⟩ := factor_range ha ext hb j
  have hpos : 0 ≤ factor α ext b j := (Real.exp_pos _).le.trans h₁
  simp only [Pi.mul_apply, abs_mul, abs_of_nonneg hpos]
  constructor
  · calc
      _ = Real.exp (-α) * Real.exp μ := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul h₁ (h j).1 (Real.exp_pos _).le hpos
  · calc
      _ ≤ Real.exp α * Real.exp (-μ) :=
        mul_le_mul h₂ (h j).2 (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem Gap.splits {μ : ℝ} {u s : J → ℝ} (h : Gap μ u s)
    (hμ : 0 < μ) : Splits (diagonal u s) := by
  refine ⟨Real.exp (-μ), (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ), ?_⟩
  intro z j
  rw [diagonal_apply]
  simp only [abs_mul]
  refine ⟨mul_le_mul_of_nonneg_right (h j).2 (abs_nonneg _), ?_⟩
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (abs_nonneg _)
  calc
    (1:ℝ) = Real.exp (-μ) * Real.exp μ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h j).1 (Real.exp_pos _).le

/-- Conjugation costs at most one inverse external weight, at the receiving
node. No dimension enters this bound. -/
theorem conjugation_bound {α : ℝ} (ha : 0 ≤ α) (ext : J → Bool)
    (i : ℤ) (A D : ℤ → Operator J) :
    ‖conjugate A (scale α ext) i - conjugate D (scale α ext) i‖ ≤
      Real.exp (α * distance (i+1)) * ‖A i - D i‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  intro z
  have heq :
      (conjugate A (scale α ext) i - conjugate D (scale α ext) i) z =
      (scale α ext (i+1)).symm ((A i - D i) (scale α ext i z)) := by
    exact (map_sub (scale α ext (i+1)).symm (A i (scale α ext i z))
      (D i (scale α ext i z))).symm
  rw [heq, mul_assoc]
  exact (inverse_bound ha ext (i+1) _).trans
    (mul_le_mul_of_nonneg_left (((A i - D i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (scale_bound ha ext i z) (norm_nonneg _))) (Real.exp_pos _).le)

/-- The exponential loss in the external row leaves positive decay rate
μ − α. The two diagonal block factors differ on the two half-stays. -/
theorem weighted_error {α μ C : ℝ} (ha : 0 ≤ α) (ext : J → Bool)
    {A : ℤ → Operator J} {u s : J → ℝ} {i : ℤ} {b : ℝ}
    (hi : distance (i+1) = distance i + b) (hb : |b| ≤ 1)
    (he : ‖A i - diagonal u s‖ ≤ C * Real.exp (-μ * distance i)) :
    ‖conjugate A (scale α ext) i - diagonal (factor α ext b * u) (factor α ext b * s)‖ ≤
      C * Real.exp α * Real.exp (-(μ - α) * distance i) := by
  rw [← conjugate_diagonal α ext u s hi]
  refine (conjugation_bound ha ext i A (fun _ => diagonal u s)).trans ?_
  have hd : distance (i+1) ≤ distance i + 1 :=
    hi.le.trans (add_le_add le_rfl (abs_le.mp hb).2)
  calc
    _ ≤ Real.exp (α * (distance i + 1)) * (C * Real.exp (-μ * distance i)) :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd ha)) he
        (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      ring


/-- Exponential convergence to a diagonal marked derivative, in the
stable and unstable bases fixed at the common mark. -/
def Tail (A : ℤ → Operator J) (l : Filter ℤ) (μ : ℝ) : Prop :=
  ∃ (u s : J → ℝ) (C : ℝ), Gap μ u s ∧
    ∀ᶠ i in l, ‖A i - diagonal u s‖ ≤ C * Real.exp (-μ * distance i)

theorem Tail.weighted {α μ : ℝ} (ha : 0 ≤ α) (hμ : α < μ) (ext : J → Bool)
    {A : ℤ → Operator J} {l : Filter ℤ} {b : ℝ} (hb : |b| ≤ 1)
    (ht : Tail A l μ) (hd : Tendsto distance l atTop)
    (hstep : ∀ᶠ i in l, distance (i+1) = distance i + b) :
    ∃ D, Tendsto (conjugate A (scale α ext)) l (𝓝 D) ∧ Splits D := by
  obtain ⟨u,s,C,hgap,hA⟩ := ht
  refine ⟨_, ?_, (hgap.scaled ha ext hb).splits (sub_pos.mpr hμ)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun i => C * Real.exp α * Real.exp (-(μ-α) * distance i))
      l (𝓝 0) := by
    have h₀ : Tendsto (fun i => Real.exp (-(μ-α) * distance i)) l (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hd.const_mul_atTop_of_neg
        (neg_neg_of_pos (sub_pos.mpr hμ)))
    simpa using h₀.const_mul (C * Real.exp α)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hstep, hA] with i hi he
  exact weighted_error ha ext hi hb he

theorem regular {α μ : ℝ} (ha : 0 ≤ α) (hμ : α < μ) (ext : J → Bool)
    {A : ℤ → Operator J} (hk : TrivialKernel A)
    (hl : Tail A atBot μ) (hr : Tail A atTop μ) :
    Regular (conjugate A (scale α ext)) := by
  refine ⟨hk.conjugate _ ⟨1, fun i x => by simpa using scale_bound ha ext i x⟩,
    Tail.weighted ha hμ ext (b := -1) (by norm_num) hl distance_left ?_,
    Tail.weighted ha hμ ext (b := 1) (by norm_num) hr distance_right ?_⟩
  · filter_upwards [eventually_lt_atBot (0:ℤ)] with i hi
    simpa only [sub_eq_add_neg] using distance_left_step i hi
  · exact (eventually_gt_atTop (0:ℤ)).mono distance_right_step


section Return

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exponential approach of a section point to the mark gives the same
rate for the derivative of a twice continuously differentiable return. -/
theorem derivative_decay {A : ℤ → V →L[ℝ] V} {F : V → V}
    {z : ℤ → V} {p : V} {μ C : ℝ} {l : Filter ℤ}
    (hμ : 0 < μ) (hd : Tendsto distance l atTop)
    (hf : ContDiffAt ℝ 2 F p)
    (he : ∀ᶠ i in l, ‖z i - p‖ ≤ C * Real.exp (-μ * distance i))
    (ha : ∀ᶠ i in l, A i = fderiv ℝ F (z i)) :
    ∃ M : ℝ, ∀ᶠ i in l, ‖A i - fderiv ℝ F p‖ ≤ M * Real.exp (-μ * distance i) := by
  have hz : Tendsto z l (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hx : Tendsto (fun i => Real.exp (-μ * distance i)) l (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hd.const_mul_atTop_of_neg (neg_neg_of_pos hμ))
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) he
      (by simpa using hx.const_mul C)
  have hF : ContDiffAt ℝ 1 (fderiv ℝ F) p :=
    hf.fderiv_right (by norm_num)
  obtain ⟨c,hc⟩ := hF.differentiableAt_one.isBigO_sub.bound
  refine ⟨|c| * C, ?_⟩
  filter_upwards [he,ha,hz.eventually hc] with i hi hAi hc'
  rw [hAi, mul_assoc]
  exact hc'.trans (mul_le_mul (le_abs_self c) hi (norm_nonneg _) (abs_nonneg c))


/-- Passing to constant eigenframes near a mark changes only the
multiplicative constant of the derivative estimate. -/
theorem tail_of_frame {A : ℤ → V →L[ℝ] V} {E : ℤ → Space J ≃L[ℝ] V}
    {L : Space J ≃L[ℝ] V} {D : V →L[ℝ] V} {μ : ℝ} {l : Filter ℤ}
    {u s : J → ℝ} (hg : Gap μ u s)
    (hD : ∀ x, D (L x) = L (diagonal u s x))
    (hf : ∀ᶠ i in l, E i = L ∧ E (i+1) = L)
    (he : ∃ M : ℝ, ∀ᶠ i in l, ‖A i - D‖ ≤ M * Real.exp (-μ * distance i)) :
    Tail (conjugate A E) l μ := by
  obtain ⟨M,hM⟩ := he
  let a := ‖L.symm.toContinuousLinearMap‖
  let b := ‖L.toContinuousLinearMap‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨u,s,a*M*b,hg,?_⟩
  filter_upwards [hf,hM] with i hi hm
  have hnonneg := (norm_nonneg _).trans hm
  have h₀ : 0 ≤ a*M*b * Real.exp (-μ * distance i) := by
    rw [show a*M*b * Real.exp (-μ * distance i) =
        a * (M * Real.exp (-μ * distance i)) * b by ring]
    exact mul_nonneg (mul_nonneg ha hnonneg) hb
  apply ContinuousLinearMap.opNorm_le_bound _ h₀
  intro x
  have heq : (conjugate A E i - diagonal u s) x = L.symm ((A i - D) (L x)) := by
    change (E (i+1)).symm (A i (E i x)) - diagonal u s x =
      L.symm (A i (L x) - D (L x))
    rw [hi.1, hi.2, map_sub, hD, ContinuousLinearEquiv.symm_apply_apply]
  rw [heq]
  calc
    _ ≤ a * ‖(A i - D) (L x)‖ := L.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ a * (‖A i - D‖ * ‖L x‖) :=
      mul_le_mul_of_nonneg_left ((A i - D).le_opNorm _) ha
    _ ≤ a * ((M * Real.exp (-μ * distance i)) * (b * ‖x‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hm (L.toContinuousLinearMap.le_opNorm x) (norm_nonneg _) hnonneg) ha
    _ = _ := by ring


/-- Only the central flight crosses from one eigenbasis to the other. -/
def frames (L R : Space J ≃L[ℝ] V) (i : ℤ) : Space J ≃L[ℝ] V :=
  if i ≤ 0 then L else R

def weightedFrame (α : ℝ) (ext : J → Bool) (L R : Space J ≃L[ℝ] V) (i : ℤ) :
    Space J ≃L[ℝ] V :=
  (scale α ext i).trans (frames L R i)

theorem combined (α : ℝ) (ext : J → Bool) (L R : Space J ≃L[ℝ] V)
    (A : ℤ → V →L[ℝ] V) :
    conjugate A (weightedFrame α ext L R) =
      conjugate (conjugate A (frames L R)) (scale α ext) := by
  funext i
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem frames_bounded (L R : Space J ≃L[ℝ] V) :
    ∃ C : ℝ, ∀ i x, ‖frames L R i x‖ ≤ C * ‖x‖ := by
  refine ⟨max ‖L.toContinuousLinearMap‖ ‖R.toContinuousLinearMap‖, ?_⟩
  intro i x
  unfold frames
  split
  · exact (L.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (R.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Data at one marked periodic motion. The full-flight map is the same
on each return sufficiently far out on its half-line. The estimate is
on the orbit points themselves, before deriving any weighted estimate. -/
def AtMark (A : ℤ → V →L[ℝ] V) (E : Space J ≃L[ℝ] V)
    (l : Filter ℤ) (μ : ℝ) : Prop :=
  ∃ (F : V → V) (p : V) (z : ℤ → V) (C : ℝ) (u s : J → ℝ),
    F p = p ∧ ContDiffAt ℝ 2 F p ∧ Gap μ u s ∧
    (∀ x, fderiv ℝ F p (E x) = E (diagonal u s x)) ∧
    (∀ᶠ i in l, ‖z i - p‖ ≤ C * Real.exp (-μ * distance i)) ∧
    (∀ᶠ i in l, A i = fderiv ℝ F (z i))

theorem AtMark.tail {A : ℤ → V →L[ℝ] V} {E : Space J ≃L[ℝ] V}
    {l : Filter ℤ} {μ : ℝ} (h : AtMark A E l μ) (hμ : 0 < μ)
    (hd : Tendsto distance l atTop) {G : ℤ → Space J ≃L[ℝ] V}
    (hg : ∀ᶠ i in l, G i = E ∧ G (i+1) = E) : Tail (conjugate A G) l μ := by
  obtain ⟨_,_,_,_,_,_,_,hf,hgap,hD,he,ha⟩ := h
  exact tail_of_frame hgap hD hg (derivative_decay hμ hd hf he ha)

/-- Regularity of the conjugated recurrence follows from transverse
bounded traces and the two marked periodic return estimates. -/
theorem of_connection {A : ℤ → V →L[ℝ] V} {L R : Space J ≃L[ℝ] V}
    {α μ : ℝ} (ha : 0 ≤ α) (hμ : α < μ) (ext : J → Bool)
    (hi : ∀ i, Function.Injective (A i))
    (ht : ∀ v, Past A v → Future A v → v = 0)
    (hl : AtMark A L atBot μ) (hr : AtMark A R atTop μ) :
    Regular (conjugate A (weightedFrame α ext L R)) := by
  rw [combined]
  have hpos := ha.trans_lt hμ
  refine regular ha hμ ext (((trivial_iff_cut hi).2 ht).conjugate _ (frames_bounded L R))
    (hl.tail hpos distance_left ?_) (hr.tail hpos distance_right ?_)
  · filter_upwards [eventually_lt_atBot (0:ℤ)] with i h
    simp [frames,h.le, show i+1 ≤ 0 by omega]
  · filter_upwards [eventually_gt_atTop (0:ℤ)] with i h
    simp [frames,h.not_ge, show ¬i+1 ≤ 0 by omega]

end Return


/-- A finite list of physical profiles gives a uniform solution operator
for the scaled perturbations on every truncation. The constant is chosen
before the edge set, waits, projection data and trial space. -/
theorem matching {K : Type*} [Finite K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {V : K → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, NormedSpace ℝ (V k)]
    {A : ∀ k, ℤ → V k →L[ℝ] V k}
    {L R : ∀ k, Space (S k) ≃L[ℝ] V k}
    {α μ B : ℝ} (ha : 0 ≤ α) (hμ : α < μ) (hB : 0 ≤ B)
    (ext : ∀ k, S k → Bool)
    (hi : ∀ k i, Function.Injective (A k i))
    (ht : ∀ k v, Past (A k) v → Future (A k) v → v = 0)
    (hl : ∀ k, AtMark (A k) (L k) atBot μ)
    (hr : ∀ k, AtMark (A k) (R k) atTop μ) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type*) [Fintype E] (m : Layout K E), m.Long n →
      ∀ (W : Type*) [TopologicalSpace W] (P : W → m.Ends S →L[ℝ] m.Ends S)
        (y : W → m.States S), (∀ t, ‖P t‖ ≤ B) → Continuous P → Continuous y →
      ∃ x : W → m.States S, Continuous x ∧
        ∀ t, m.matrix S (fun k => conjugate (A k)
            (weightedFrame α (ext k) (L k) (R k))) (P t) (x t) = y t ∧
          ‖x t‖ ≤ C * ‖y t‖ ∧
          ∀ z, m.matrix S (fun k => conjugate (A k)
            (weightedFrame α (ext k) (L k) (R k))) (P t) z = y t → z = x t :=
  uniform_solve (fun k =>
    of_connection ha hμ (ext k) (hi k) (ht k) (hl k) (hr k)) hB

end Profile

end Kirchhoff.Cascade.UniformInverse
