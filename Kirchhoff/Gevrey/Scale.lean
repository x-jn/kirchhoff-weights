module

public import Kirchhoff.Gevrey.FarSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parameters of the logarithmic waiting schedule

Fix the growth a and the shift L before choosing the initial index J. The
integer rounding is retained in H and in every bound below. The constants
in the estimates are independent of the cutoff and of any additional
returns in a bounded waiting window.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter
open FarSum (profile profile_weight ceilClock)
open scoped Topology

/-- Minimum number of returns per half at a mark of generation j. -/
def wait (a : ℝ) (L : Shift) (J j : ℕ) : ℕ := ⌈(J:ℝ)^2 * a^j * profile L j⌉₊

/-- The same count in real-valued estimates. -/
def H (a : ℝ) (L : Shift) (J j : ℕ) : ℝ := (wait a L J j : ℝ)

/-- Minimum counts indexed by marks rather than generations. -/
def base (a : ℝ) (L : Shift) (J m : ℕ) : ℕ := wait a L J (m / 4)

/-- Width of the active trial box. -/
def eps (J : ℕ) : ℝ := exp (-(J:ℝ))

/-- Variation scale of one short return in generation j. -/
def tol (a : ℝ) (J j : ℕ) : ℝ := eps J * (a^j)⁻¹

/-- Passive radius of either label of generation j. -/
def rad (a : ℝ) (L : Shift) (r : ℝ) (J j : ℕ) : ℝ := exp (-r * H a L J j)

/-- A lower ratio for the unrounded sequence. -/
def ratio (a : ℝ) (L : Shift) : ℝ := a * FarSum.profile L 1

variable {a : ℝ} {L : Shift} {r : ℝ} {J j k : ℕ}

theorem H_eq (a : ℝ) (L : Shift) (J : ℕ) : H a L J = ceilClock a J (profile L) := rfl

@[simp] theorem cast_base (a : ℝ) (L : Shift) (J m : ℕ) :
    (base a L J m : ℝ) = H a L J (m / 4) := rfl

theorem H_nonneg (a : ℝ) (L : Shift) (J j : ℕ) : 0 ≤ H a L J j := Nat.cast_nonneg _

theorem eps_pos (J : ℕ) : 0 < eps J := exp_pos _
theorem eps_le_one (J : ℕ) : eps J ≤ 1 := exp_le_one_iff.mpr (by simp)
theorem tol_pos (ha : 0 < a) (J j : ℕ) : 0 < tol a J j :=
  mul_pos (eps_pos J) (by positivity)
theorem tol_le_eps (ha : 1 < a) (J j : ℕ) : tol a J j ≤ eps J :=
  mul_le_of_le_one_right (eps_pos _).le (inv_le_one_of_one_le₀ (one_le_pow₀ ha.le))

theorem rad_pos (a : ℝ) (L : Shift) (r : ℝ) (J j : ℕ) : 0 < rad a L r J j := exp_pos _
theorem rad_le_one (hr : 0 ≤ r) (a : ℝ) (L : Shift) (J j : ℕ) : rad a L r J j ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (H_nonneg ..))

theorem eps_tendsto : Tendsto eps atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

/-- The shift is a fixed real parameter chosen independently of J. -/
theorem choose_shift (ha : 1 < a) {p : ℝ} (hp : 1 < p) :
    ∃ L : Shift, L.p = p ∧ 0 < L.x ∧ 1 < ratio a L := by
  have hinv : Tendsto (fun x : ℝ => (x + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hx : Tendsto (fun x : ℝ => x / (x+1)) atTop (𝓝 1) := by
    have ht := hinv.const_sub 1
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
    ring
  have ht := (hx.rpow_const (p := p) (Or.inl one_ne_zero)).const_mul a
  rw [Real.one_rpow, mul_one] at ht
  obtain ⟨x,hx,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_const_lt ha)).exists
  exact ⟨⟨x,p,hp⟩,rfl,hx,by rw [ratio, FarSum.profile_one]; exact h⟩

theorem H_lower (a : ℝ) (L : Shift) (J j : ℕ) :
    (J : ℝ)^2 * a^j * profile L j ≤ H a L J j := Nat.le_ceil _

theorem profile_step (hL : 0 < L.x) (j : ℕ) :
    profile L j * profile L 1 ≤ profile L (j+1) := FarSum.profile_mul hL j 1

theorem ratio_step (ha : 1 < a) (hL : 0 < L.x) (j : ℕ) :
    a^j * profile L j * ratio a L ≤ a^(j+1) * profile L (j+1) := by
  have ha' := zero_lt_one.trans ha
  calc
    _ = a^(j+1) * (profile L j * FarSum.profile L 1) := by rw [ratio, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (profile_step hL j) (by positivity)

theorem ratio_pow (ha : 1 < a) (hL : 0 < L.x) (j : ℕ) :
    ratio a L ^ j ≤ a^j * profile L j := by
  have ha' := zero_lt_one.trans ha
  induction j with
  | zero => simp [profile, hL.ne']
  | succ j ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (by unfold ratio profile; positivity)).trans (ratio_step ha hL j)

theorem H_ratio_lower (ha : 1 < a) (hL : 0 < L.x) (J j : ℕ) :
    (J:ℝ)^2 * ratio a L ^ j ≤ H a L J j := by
  apply le_trans _ (H_lower a L J j)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ratio_pow ha hL j) (sq_nonneg _)

theorem H_sq_le (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1) (J j : ℕ) :
    (J:ℝ)^2 ≤ H a L J j :=
  (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hg.le)).trans (H_ratio_lower ha hL J j)

theorem H_one_le (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (j : ℕ) : 1 ≤ H a L J j :=
  (one_le_pow₀ (show (1:ℝ) ≤ J by exact_mod_cast hJ)).trans (H_sq_le ha hL hg J j)

theorem H_mono (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1) (J : ℕ) :
    Monotone (H a L J) := by
  have ha' := zero_lt_one.trans ha
  apply monotone_nat_of_le_succ
  intro j
  apply Nat.cast_le.mpr
  apply Nat.ceil_mono
  rw [mul_assoc, mul_assoc _ (a ^ (j+1))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (le_mul_of_one_le_right (by unfold profile; positivity) hg.le).trans (ratio_step ha hL j)

/-- The shift condition ensures the ceiling costs at most a factor two as
soon as J is positive. -/
theorem clock (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J) :
    FarSum.Clock a J 2 (profile L) (H a L J) := by
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  refine ⟨hJ', by norm_num, H_lower a L J, ?_⟩
  intro j
  have hv : 1 ≤ a^j * profile L j := (one_le_pow₀ hg.le).trans (ratio_pow ha hL j)
  have hh : 1 ≤ (J:ℝ)^2 * a^j * profile L j := by
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hJ') hv
  have hu : H a L J j < (J:ℝ)^2 * a^j * profile L j + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans hh)
  linarith only [hu, hh]

theorem H_add_le (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (j k : ℕ) : H a L J (j+k) ≤ 2 * a^k * H a L J j := by
  have ha' := zero_lt_one.trans ha
  have hu := (profile_weight ha hL).decreasing (Nat.le_add_right j k)
  calc
    _ ≤ 2 * (J:ℝ)^2 * a^(j+k) * profile L (j+k) := (clock ha hL hg hJ).upper _
    _ ≤ 2 * (J:ℝ)^2 * a^(j+k) * profile L j := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 2 * a^k * ((J:ℝ)^2 * a^j * profile L j) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (H_lower a L J j) (by positivity)

theorem H_next (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (j : ℕ) : H a L J (j+1) ≤ 2 * a * H a L J j := by
  simpa only [pow_one] using H_add_le ha hL hg hJ j 1

theorem duration (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) :
    Summable (fun j : ℕ => H a L J j * (a⁻¹)^j) ∧
      (∑' j, H a L J j * (a⁻¹)^j) ≤ 2 * (J:ℝ)^2 * (FarSum.total L) :=
  (clock ha hL hg hJ).duration_summable (profile_weight ha hL)

end Kirchhoff.Gevrey.Scale
