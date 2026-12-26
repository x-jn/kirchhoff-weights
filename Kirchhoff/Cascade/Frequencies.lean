module

public import Kirchhoff.Cascade.Bands
public import Kirchhoff.PDE.Series
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer frequencies and zero extension of a sparse cascade

The bounds on the ideal family and its separation concern all labels.
The choice of scale therefore works for every truncation at once. The
comparison constants for the scaled frequencies only use the two original
bounds on the ideal frequencies.
-/

noncomputable section

namespace Kirchhoff.Cascade.Frequencies

open Function Set Filter Real

/-- Sine frequency obtained by rounding the dilated ideal frequency. -/
def ω (R : ℕ) (Ω : Label → ℝ) (i : Label) : ℕ :=
  (round ((R : ℝ) * Ω i)).toNat

/-- Zero-based index for the sine series. -/
def index (R : ℕ) (Ω : Label → ℝ) (i : Label) : ℕ := ω R Ω i - 1

/-- Frequency in the time variable of generation `j`. -/
def ρ (R : ℕ) (Ω : Label → ℝ) (a : ℝ) (j : ℕ) (i : Label) : ℝ :=
  (ω R Ω i : ℝ) / (R * a ^ j)

variable {Ω : Label → ℝ} {R J : ℕ} {a L U η κ : ℝ}

/-- A single admissible scale for all labels, prior to any truncation. -/
structure Admissible (R : ℕ) (Ω : Label → ℝ) : Prop where
  pos : 0 < R
  lower : ∀ i, 1 ≤ (R : ℝ) * Ω i
  separated : ∀ i j, i ≠ j → 1 < |(R : ℝ) * Ω i - (R : ℝ) * Ω j|

theorem admissible_of_relative (ha : 1 ≤ a) (hL : 0 < L) (hη : 0 < η)
    (hΩ : ∀ i : Label, L * a ^ i.1 ≤ Ω i)
    (hsep : ∀ i j : Label, i ≠ j → η * max (Ω i) (Ω j) ≤ |Ω i - Ω j|)
    (hR : 0 < R) (hl : 1 ≤ (R : ℝ) * L) (hs : 1 < (R : ℝ) * (η * L)) :
    Admissible R Ω := by
  have hmin (i : Label) : L ≤ Ω i :=
    (le_mul_of_one_le_right hL.le (one_le_pow₀ ha)).trans (hΩ i)
  have hR' : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  refine ⟨hR, fun i => hl.trans (mul_le_mul_of_nonneg_left (hmin i) hR'), ?_⟩
  intro i j hij
  rw [← mul_sub, abs_mul, abs_of_nonneg hR']
  exact hs.trans_le (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ((hmin i).trans (le_max_left _ _)) hη.le).trans
      (hsep i j hij)) hR')

/-- Fix the factors first. Every sufficiently large `J` then works with any
integer scale in the required range, simultaneously in all generations. -/
theorem eventually_admissible (ha : 1 ≤ a) (hL : 0 < L) (hη : 0 < η) (hκ : 0 < κ)
    (hΩ : ∀ i : Label, L * a ^ i.1 ≤ Ω i)
    (hsep : ∀ i j : Label, i ≠ j → η * max (Ω i) (Ω j) ≤ |Ω i - Ω j|) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, exp (4 * κ * J) ≤ R → Admissible R Ω := by
  have hg : Tendsto (fun J : ℕ => exp (4 * κ * J)) atTop atTop :=
    tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by positivity : 0 < 4 * κ) tendsto_natCast_atTop_atTop)
  filter_upwards [hg.eventually (eventually_ge_atTop (1 / L)),
    hg.eventually (eventually_gt_atTop (1 / (η * L)))] with J hl hs
  intro R hR
  have hR' : 0 < (R : ℝ) := (exp_pos _).trans_le hR
  exact admissible_of_relative ha hL hη hΩ hsep (by exact_mod_cast hR')
    ((div_le_iff₀ hL).mp (hl.trans hR))
    ((div_lt_iff₀ (mul_pos hη hL)).mp (hs.trans_le hR))

/-- An explicit integer choice independent of the number of edges. -/
def scale (κ : ℝ) (J : ℕ) : ℕ := ⌈exp (4 * κ * J)⌉₊

theorem scale_ge (κ : ℝ) (J : ℕ) : exp (4 * κ * J) ≤ (scale κ J : ℝ) :=
  Nat.le_ceil _

namespace Admissible

variable (h : Admissible R Ω)
include h

theorem cast_ω (i : Label) : (ω R Ω i : ℝ) = (round ((R : ℝ) * Ω i) : ℝ) := by
  have hr : 0 ≤ (round ((R : ℝ) * Ω i) : ℝ) := by
    linarith [(abs_le.mp (abs_sub_round ((R : ℝ) * Ω i))).2, h.lower i]
  have hri : 0 ≤ round ((R : ℝ) * Ω i) := by exact_mod_cast hr
  unfold ω
  exact_mod_cast Int.toNat_of_nonneg hri

theorem rounding (i : Label) : |(ω R Ω i : ℝ) - R * Ω i| ≤ 1 / 2 := by
  rw [abs_sub_comm, h.cast_ω i]
  exact abs_sub_round _

theorem positive (i : Label) : 0 < ω R Ω i := by
  have hp : 0 < (ω R Ω i : ℝ) := by linarith [(abs_le.mp (h.rounding i)).1, h.lower i]
  exact_mod_cast hp

theorem injective : Injective (ω R Ω) := by
  intro i j hij
  by_contra hne
  have h1 := h.rounding i
  rw [hij, abs_sub_comm] at h1
  exact (h.separated i j hne).not_ge
    ((abs_sub_le _ (ω R Ω j : ℝ) _).trans (by linarith [h.rounding j]))

theorem freq_index (i : Label) : freq (index R Ω i) = (ω R Ω i : ℝ) := by
  unfold freq index
  rw [Nat.cast_sub (h.positive i), Nat.cast_one, sub_add_cancel]

theorem index_injective : Injective (index R Ω) := by
  intro i j hij
  have hh := congrArg freq hij
  rw [h.freq_index, h.freq_index] at hh
  exact h.injective (by exact_mod_cast hh)

/-- The embedding is fixed globally, even when a finite system uses just a prefix. -/
def embedding : Label ↪ ℕ := ⟨index R Ω, h.index_injective⟩

@[simp] theorem freq_embedding (i : Label) : freq (h.embedding i) = (ω R Ω i : ℝ) :=
  h.freq_index i

theorem comparison (i : Label) :
    (R : ℝ) * Ω i / 2 ≤ ω R Ω i ∧ (ω R Ω i : ℝ) ≤ 3 * ((R : ℝ) * Ω i) / 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (h.rounding i)
  constructor <;> linarith [h.lower i]

theorem shape (i : Label) (hl : L * a ^ i.1 ≤ Ω i) (hu : Ω i ≤ U * a ^ i.1) :
    L / 2 * (R * a ^ i.1) ≤ ω R Ω i ∧
      (ω R Ω i : ℝ) ≤ (3 * U / 2) * (R * a ^ i.1) := by
  have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  constructor
  · exact le_trans (by linarith [mul_le_mul_of_nonneg_left hl hR]) (h.comparison i).1
  · exact le_trans (h.comparison i).2 (by linarith [mul_le_mul_of_nonneg_left hu hR])

theorem scaled_shape (ha : 0 < a) (j : ℕ) (i : Label)
    (hl : L * a ^ i.1 ≤ Ω i) (hu : Ω i ≤ U * a ^ i.1) :
    L / 2 * (a ^ i.1 / a ^ j) ≤ ρ R Ω a j i ∧
      ρ R Ω a j i ≤ (3 * U / 2) * (a ^ i.1 / a ^ j) := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast h.pos
  unfold ρ
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have hl' := (h.shape i hl hu).1
  have hu' := (h.shape i hl hu).2
  constructor
  · convert hl' using 1
    field_simp
  · convert hu' using 1
    field_simp

theorem scaled_rounding (ha : 0 < a) (j : ℕ) (i : Label) :
    |ρ R Ω a j i - Ω i / a ^ j| ≤ 1 / (2 * R * a ^ j) := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast h.pos
  have heq : ρ R Ω a j i - Ω i / a ^ j =
      ((ω R Ω i : ℝ) - R * Ω i) / (R * a ^ j) := by
    unfold ρ
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < (R : ℝ) * a ^ j), mul_assoc,
    ← div_div (1 : ℝ) 2 ((R : ℝ) * a ^ j)]
  exact div_le_div_of_nonneg_right (h.rounding i) (by positivity)

end Admissible

section Extension

variable {ι : Type*}

/-- Extend by zero at all unused positive sine frequencies, indexed from zero. -/
def fill (e : ι ↪ ℕ) (x : ι → ℝ) : ℕ → ℝ :=
  extend e x (fun _ => 0)

@[simp] theorem fill_apply (e : ι ↪ ℕ) (x : ι → ℝ) (i : ι) : fill e x (e i) = x i :=
  e.injective.extend_apply x _ i

theorem fill_off (e : ι ↪ ℕ) (x : ι → ℝ) {n : ℕ} (hn : n ∉ Set.range e) :
    fill e x n = 0 :=
  extend_apply' x (fun _ => 0) n hn

theorem hasSum_fill_iff (e : ι ↪ ℕ) (x : ι → ℝ) {r : ℝ} :
    HasSum (fill e x) r ↔ HasSum x r := by
  rw [← e.injective.hasSum_iff (fun _ hn => fill_off e x hn)]
  simp only [fill, extend_comp e.injective]

theorem summable_fill_iff (e : ι ↪ ℕ) (x : ι → ℝ) :
    Summable (fill e x) ↔ Summable x := by
  simp only [Summable, hasSum_fill_iff]

theorem tsum_fill (e : ι ↪ ℕ) (x : ι → ℝ) :
    ∑' n, fill e x n = ∑' i, x i := by
  rw [← e.injective.tsum_eq (support_subset_iff'.mpr (fun _ hn => fill_off e x hn))]
  simp only [fill_apply]

theorem fill_map (e : ι ↪ ℕ) (x : ι → ℝ) (F : ℕ → ℝ → ℝ) (hF : ∀ n, F n 0 = 0) :
    (fun n => F n (fill e x n)) = fill e (fun i => F (e i) (x i)) := by
  funext n
  by_cases hn : n ∈ range e
  · obtain ⟨i, rfl⟩ := hn
    simp only [fill_apply]
  · rw [fill_off _ _ hn, fill_off _ _ hn, hF]

theorem summable_fill_moment_iff (e : ι ↪ ℕ) (x : ι → ℝ) (w : ℕ → ℝ) :
    Summable (fun n => w n * fill e x n ^ 2) ↔
      Summable (fun i => w (e i) * x i ^ 2) := by
  rw [fill_map e x (fun n y => w n * y ^ 2) (by simp), summable_fill_iff]

theorem tsum_fill_moment (e : ι ↪ ℕ) (x : ι → ℝ) (w : ℕ → ℝ) :
    ∑' n, w n * fill e x n ^ 2 = ∑' i, w (e i) * x i ^ 2 := by
  rw [fill_map e x (fun n y => w n * y ^ 2) (by simp), tsum_fill]

theorem tsum_fill_sq (e : ι ↪ ℕ) (x : ι → ℝ) :
    ∑' n, fill e x n ^ 2 = ∑' i, x i ^ 2 := by
  simpa only [one_mul] using tsum_fill_moment e x (fun _ => 1)

theorem modalStrain_fill (e : ι ↪ ℕ) (x : ℝ → ι → ℝ) (t : ℝ) :
    modalStrain (fun s => fill e (x s)) t = ∑' i, x t i ^ 2 :=
  tsum_fill_sq e (x t)

theorem hasDerivWithinAt_fill (e : ι ↪ ℕ) {x : ℝ → ι → ℝ} {v : ι → ℝ}
    {s : Set ℝ} {t : ℝ} (hd : ∀ i, HasDerivWithinAt (fun r => x r i) (v i) s t) (n : ℕ) :
    HasDerivWithinAt (fun r => fill e (x r) n) (fill e v n) s t := by
  by_cases hn : n ∈ range e
  · obtain ⟨i, rfl⟩ := hn
    simpa only [fill_apply] using hd i
  · simp only [fill_off _ _ hn]
    exact hasDerivWithinAt_const _ _ _

variable {b T : ℝ} {x v : ℝ → ι → ℝ}

/-- The same summable majorants work on the full sine index set after extension. -/
theorem rapidOn_fill (e : ι ↪ ℕ) (ν : ι → ℝ) (he : ∀ i, freq (e i) = ν i)
    (hx : ∀ τ ∈ Ico 0 T, ∀ k : ℕ, ∃ M : ι → ℝ, Summable M ∧
      ∀ t ∈ Icc 0 τ, ∀ i, ν i ^ k * |x t i| ≤ M i) :
    RapidOn T (fun t => fill e (x t)) := by
  intro τ hτ k
  obtain ⟨M, hM, hbound⟩ := hx τ hτ k
  refine ⟨fill e M, (summable_fill_iff _ _).mpr hM, ?_⟩
  intro t ht n
  by_cases hn : n ∈ range e
  · obtain ⟨i, rfl⟩ := hn
    simp only [fill_apply, he]
    exact hbound t ht i
  · simp only [fill_off _ _ hn, abs_zero, mul_zero, le_refl]

/-- A solution at the selected integer frequencies solves every sine-mode
equation after extension. The coefficient is unchanged by inserting zeros. -/
theorem modalSolution_fill (e : ι ↪ ℕ) (ν : ι → ℝ) (he : ∀ i, freq (e i) = ν i)
    (hx : ∀ τ ∈ Ico 0 T, ∀ k : ℕ, ∃ M : ι → ℝ, Summable M ∧
      ∀ t ∈ Icc 0 τ, ∀ i, ν i ^ k * |x t i| ≤ M i)
    (hv : ∀ τ ∈ Ico 0 T, ∀ k : ℕ, ∃ M : ι → ℝ, Summable M ∧
      ∀ t ∈ Icc 0 τ, ∀ i, ν i ^ k * |v t i| ≤ M i)
    (hdx : ∀ t ∈ Ico 0 T, ∀ i,
      HasDerivWithinAt (fun s => x s i) (ν i * v t i) (Ici 0) t)
    (hdv : ∀ t ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun s => v s i)
      (-(ν i) * (b + ∑' k, x t k ^ 2) * x t i) (Ici 0) t) :
    ModalSolution b T (fun s => fill e (x s)) (fun s => fill e (v s)) := by
  refine ⟨rapidOn_fill e ν he hx, rapidOn_fill e ν he hv, ?_, ?_⟩
  · intro t ht n
    have hdx' := hasDerivWithinAt_fill e (x := x) (v := fun i => ν i * v t i)
      (hdx t ht) n
    have hf := fill_map e (v t) (fun n y => freq n * y) (by simp)
    simp only [he] at hf
    rw [← hf] at hdx'
    exact hdx'
  · intro t ht n
    have hdv' := hasDerivWithinAt_fill e (x := v)
      (v := fun i => -(ν i) * (b + ∑' k, x t k ^ 2) * x t i) (hdv t ht) n
    have hf := fill_map e (x t) (fun n y => -freq n * (b + ∑' k, x t k ^ 2) * y)
      (by simp)
    simp only [he] at hf
    rw [← hf] at hdv'
    rw [modalStrain_fill]
    exact hdv'

end Extension

namespace Admissible

variable (h : Admissible R Ω)
include h

/-- In generation time the rounding error is bounded by half of the square
of the internal tolerance, with an extra factor independent of the generation. -/
theorem scaled_delta (ha : 0 < a) (hκ : 0 < κ) (hk : κ = log a / 3)
    (hR : exp (4 * κ * J) ≤ R) (j : ℕ) (i : Label) :
    |ρ R Ω a j i - Ω i / a ^ j| ≤
      exp (-(2 * κ * J)) / 2 * exp (-κ * (J + (j : ℝ))) ^ 2 := by
  have hbase : exp (2 * κ) ≤ a :=
    (exp_le_exp.mpr (by linarith : 2 * κ ≤ log a)).trans_eq (exp_log ha)
  have hden := mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ) ≤ 2))
    (pow_le_pow_left₀ (exp_pos _).le hbase j)
    (by positivity) (by positivity)
  refine (h.scaled_rounding ha j i).trans
    ((one_div_le_one_div_of_le (by positivity) hden).trans_eq ?_)
  rw [← exp_natCast_mul, mul_assoc, ← exp_add, ← div_div (1 : ℝ) 2, div_eq_mul_inv,
    ← exp_neg, sq, ← exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add]
  ring_nf

/-- The entire normalized error tends uniformly to zero as `J` increases.
The generation `j` and the label `i` may both vary with `J`. -/
theorem uniform_error (ha : 0 < a) (hκ : 0 < κ) (hk : κ = log a / 3)
    (hR : exp (4 * κ * J) ≤ R) (j : ℕ) (i : Label) :
    |ρ R Ω a j i - Ω i / a ^ j| / exp (-κ * (J + (j : ℝ))) ^ 2 ≤
      exp (-(2 * κ * J)) / 2 :=
  (div_le_iff₀ (by positivity)).mpr (h.scaled_delta ha hκ hk hR j i)

/-- Active frequencies in a generation have a uniform two-sided comparison,
including the marked endpoints of the last edge. -/
theorem active_shape (ha : 1 ≤ a) (hL : 0 < L) (hU : 0 < U)
    {m : ℕ} {i : Label} (hact : i ∈ activeAt m)
    (hl : L * a ^ i.1 ≤ Ω i) (hu : Ω i ≤ U * a ^ i.1) :
    (L / 2 * R) * a ^ (m / 4) ≤ freq (h.embedding i) ∧
      freq (h.embedding i) ≤ (3 * U / 2 * R * a) * a ^ (m / 4) := by
  have hgen := mem_active_generation hact
  have hlo := pow_le_pow_right₀ ha (show m / 4 ≤ i.1 by omega)
  have hhi := pow_le_pow_right₀ ha (show i.1 ≤ m / 4 + 1 by omega)
  rw [pow_succ] at hhi
  rw [h.freq_embedding]
  obtain ⟨hl', hu'⟩ := h.shape i hl hu
  rw [← mul_assoc] at hl' hu'
  constructor
  · exact (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ L / 2 * R)).trans hl'
  · exact hu'.trans ((mul_le_mul_of_nonneg_left hhi
      (by positivity : 0 ≤ 3 * U / 2 * R)).trans_eq (by ring))

end Admissible

/-- Every admissible scale has the same normalized error bound for all
generations and labels. The threshold can be made arbitrarily small. -/
theorem eventually_uniform (ha : 1 < a) (hL : 0 < L) (hη : 0 < η)
    (hκ : 0 < κ) (hk : κ = log a / 3)
    (hΩ : ∀ i : Label, L * a ^ i.1 ≤ Ω i)
    (hsep : ∀ i j : Label, i ≠ j → η * max (Ω i) (Ω j) ≤ |Ω i - Ω j|)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, exp (4 * κ * J) ≤ R →
      Admissible R Ω ∧ ∀ j : ℕ, ∀ i : Label,
        |ρ R Ω a j i - Ω i / a ^ j| < ε * exp (-κ * (J + (j : ℝ))) ^ 2 := by
  have ht : Tendsto (fun J : ℕ => exp (-(2 * κ * J))) atTop (nhds 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop
      (by positivity : 0 < 2 * κ) tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_admissible ha.le hL hη hκ hΩ hsep,
    ht.eventually (gt_mem_nhds (by positivity : 0 < 2 * ε))] with J hJ he
  intro R hR
  have h := hJ R hR
  refine ⟨h, fun j i => ?_⟩
  have he' : exp (-(2 * κ * J)) < 2 * ε := he
  exact (h.scaled_delta (zero_lt_one.trans ha) hκ hk hR j i).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) (by positivity))

end Kirchhoff.Cascade.Frequencies
