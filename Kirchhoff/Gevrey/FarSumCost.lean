module

public import Kirchhoff.Gevrey.Averaging
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Far-future losses for a near-analytic cascade clock

The estimates hold on arbitrary finite sets of generations. The coefficient
of the geometric tail depends only on the initial compact frequency box and
the fixed time and counting bounds. The variation and mismatch constants
may be chosen later. The weight supplies a uniform estimate of the sum
of the smaller of the rotation time and one, before taking the cutoff.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarSum

open Real Set Finset Filter Averaging

/-- Uniform smallness relative to the unrounded waiting time at the label.
The finite set of later generations is allowed to depend on all parameters. -/
def Cap (a J Z : ℝ) (w : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ l : ℕ, ∀ s : Finset ℕ, (∑ j ∈ s, min 1 (Z * J^2 * a^l * w j)) ≤
    ε * (J^2 * a^l * w l)

/-- A near-analytic clock uses Hⱼ comparable to J² aʲ wⱼ. -/
structure Weight (a B S : ℝ) (w : ℕ → ℝ) : Prop where
  growth : 1 < a
  factor : 1 ≤ B
  initial : w 0 = 1
  positive : ∀ j, 0 < w j
  decreasing : Antitone w
  lower : ∀ j : ℕ, √(a^j) ≤ B * (a^j * w j)
  sums_weight : ∀ s : Finset ℕ, (∑ j ∈ s, w j) ≤ S
  cap : ∀ Z : ℝ, 0 ≤ Z → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ J : ℝ in atTop, Cap a J Z w ε

/-- The upper bound C includes the number of edges and waits per generation
when H bounds returns directly. Exact ceilings are treated below. -/
structure Clock (a J C : ℝ) (w H : ℕ → ℝ) : Prop where
  scale : 1 ≤ J
  margin : 1 ≤ C
  lower : ∀ j : ℕ, J^2 * a^j * w j ≤ H j
  upper : ∀ j : ℕ, H j ≤ C * J^2 * a^j * w j

variable {a B S J C M W V D₀ E : ℝ} {w H η D : ℕ → ℝ} {j l K N : ℕ}

theorem sqrt_pow (ha : 0 ≤ a) (n : ℕ) : (√a) ^ n = √(a^n) := by
  have hx : 0 ≤ (√a) ^ n := by positivity
  rw [← Real.sqrt_sq hx, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt ha]

namespace Weight

theorem a_pos (h : Weight a B S w) : 0 < a := zero_lt_one.trans h.growth
theorem B_pos (h : Weight a B S w) : 0 < B := zero_lt_one.trans_le h.factor

theorem le_one (h : Weight a B S w) (j : ℕ) : w j ≤ 1 :=
  (h.decreasing (Nat.zero_le j)).trans_eq h.initial

theorem S_pos (h : Weight a B S w) : 0 < S := by
  have h₁ := h.sums_weight {0}
  simp only [sum_singleton, h.initial] at h₁
  exact zero_lt_one.trans_le h₁

theorem ge_one (h : Weight a B S w) (j : ℕ) : 1 ≤ B * (a^j * w j) :=
  (Real.one_le_sqrt.mpr (one_le_pow₀ h.growth.le)).trans (h.lower j)

theorem base_ge_one (h : Weight a B S w) (hj : B ≤ J) (j : ℕ) :
    1 ≤ J^2 * a^j * w j := by
  have hJ := h.factor.trans hj
  have hB : B ≤ J^2 := hj.trans (by nlinarith)
  have ha := h.a_pos
  have hw := h.positive j
  rw [mul_assoc]
  exact (h.ge_one j).trans (mul_le_mul_of_nonneg_right hB (by positivity))

end Weight

def ceilClock (a J : ℝ) (w : ℕ → ℝ) (j : ℕ) : ℝ := ↑⌈J^2 * a^j * w j⌉₊

theorem Weight.ceil_clock (h : Weight a B S w) (hj : B ≤ J) :
    Clock a J 2 w (ceilClock a J w) := by
  refine ⟨h.factor.trans hj, by norm_num, fun j => Nat.le_ceil _, ?_⟩
  intro j
  have h₁ := h.base_ge_one hj j
  have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
  unfold ceilClock
  linarith only [h₁, h₂]

namespace Clock

theorem J_pos (h : Clock a J C w H) : 0 < J := zero_lt_one.trans_le h.scale
theorem C_pos (h : Clock a J C w H) : 0 < C := zero_lt_one.trans_le h.margin

theorem positive (h : Clock a J C w H) (hw : Weight a B S w) (j : ℕ) : 0 < H j := by
  have ha := hw.a_pos
  have hw' := hw.positive j
  have hj := h.J_pos
  exact lt_of_lt_of_le (by positivity) (h.lower j)

theorem duration (h : Clock a J C w H) (hw : Weight a B S w) (s : Finset ℕ) :
    (∑ j ∈ s, H j * (a⁻¹)^j) ≤ C * J^2 * S := by
  have ha := hw.a_pos
  have hc := h.C_pos
  calc
    _ ≤ ∑ j ∈ s, C * J^2 * w j := by
      apply sum_le_sum
      intro i _
      apply (mul_le_mul_of_nonneg_right (h.upper i) (by positivity : 0 ≤ (a⁻¹)^i)).trans
      rw [inv_pow]
      apply le_of_eq
      field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hw.sums_weight s) (by positivity)

theorem sqrt_bound (h : Clock a J C w H) (hw : Weight a B S w) (l : ℕ) :
    J * √(a^l) ≤ B / J * H l := by
  have hJ := h.J_pos
  have hB := hw.B_pos
  calc
    _ ≤ J * (B * (a^l * w l)) := mul_le_mul_of_nonneg_left (hw.lower l) hJ.le
    _ = B / J * (J^2 * a^l * w l) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.lower l) (by positivity)

theorem lower_scaled (h : Clock a J C w H) (hw : Weight a B S w) (l : ℕ) :
    1 ≤ B / J * H l :=
  (one_le_mul_of_one_le_of_one_le h.scale
    (Real.one_le_sqrt.mpr (one_le_pow₀ hw.growth.le))).trans (h.sqrt_bound hw l)

end Clock

theorem Clock.mul (h : Clock a J C w H) {F : ℝ} (hf : 1 ≤ F) (hw : Weight a B S w) :
    Clock a J (F*C) w (fun j => F * H j) := by
  refine ⟨h.scale, one_le_mul_of_one_le_of_one_le hf h.margin, ?_, ?_⟩
  · intro j
    exact (h.lower j).trans (le_mul_of_one_le_left (h.positive hw j).le hf)
  · intro j
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.upper j) (zero_le_one.trans hf)

def geometric (a : ℝ) := (1 - a⁻¹)⁻¹

theorem geometric_pos (ha : 1 < a) : 0 < geometric a :=
  inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha))

/-- Frequency cap of label l on generation j, in the generation clock. -/
def freq (a W : ℝ) (l j : ℕ) := W * (a⁻¹)^(j-l)

theorem freq_nonneg (ha : 0 < a) (hW : 0 ≤ W) (l j : ℕ) : 0 ≤ freq a W l j := by
  unfold freq
  positivity

theorem shift_power (ha : 0 < a) (hl : l ≤ j) : (a⁻¹)^(j-l) * a^j = a^l := by
  rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity : a^(j-l) ≠ 0), ← pow_add,
    Nat.add_sub_of_le hl]

variable {s : Finset ℕ}

theorem shifted_geometric_sum (ha : 1 < a) (hj : ∀ j ∈ s, l + K ≤ j) :
    (∑ j ∈ s, (a⁻¹)^(j-l)) ≤ geometric a * (a⁻¹)^K := by
  have h₀ := zero_lt_one.trans ha
  have h₁ := (inv_pos.mpr h₀).le
  have h₂ := inv_lt_one_of_one_lt₀ ha
  have hinj : Set.InjOn (fun j => j - (l + K)) (s : Set ℕ) := by
    intro i hi j hj' hij
    change i - (l + K) = j - (l + K) at hij
    rw [← Nat.sub_add_cancel (hj i hi), ← Nat.sub_add_cancel (hj j hj'), hij]
  calc
    _ = ∑ j ∈ s, (a⁻¹)^(j - (l+K)) * (a⁻¹)^K := by
      apply sum_congr rfl
      intro i hi
      have h := hj i hi
      rw [← pow_add, show i - (l+K) + K = i - l by omega]
    _ = (∑ i ∈ s.image (fun j => j - (l + K)), (a⁻¹)^i) * (a⁻¹)^K := by
      rw [sum_image hinj, ← Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [geometric, ← tsum_geometric_of_lt_one h₁ h₂]
      exact (summable_geometric_of_lt_one h₁ h₂).sum_le_tsum _ (fun _ _ => by positivity)

namespace Clock

theorem cap_estimate (h : Clock a J C w H) (hw : Weight a B S w) (hW : 0 ≤ W)
    (hl : l ≤ j) : freq a W l j * H j ≤ W * C * J^2 * a^l * w j := by
  calc
    _ ≤ freq a W l j * (C * J^2 * a^j * w j) :=
      mul_le_mul_of_nonneg_left (h.upper j) (freq_nonneg hw.a_pos hW _ _)
    _ = W * C * J^2 * ((a⁻¹)^(j-l) * a^j) * w j := by unfold freq; ring
    _ = _ := by rw [shift_power hw.a_pos hl]

theorem cap_uniform (h : Clock a J C w H) (hw : Weight a B S w) (hW : 0 ≤ W)
    (hl : l ≤ j) : freq a W l j * H j ≤ W * C * H l := by
  have ha := hw.a_pos
  have hc := h.C_pos
  calc
    _ ≤ W * C * J^2 * a^l * w j := h.cap_estimate hw hW hl
    _ ≤ W * C * J^2 * a^l * w l := mul_le_mul_of_nonneg_left (hw.decreasing hl) (by positivity)
    _ = W * C * (J^2 * a^l * w l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.lower l) (by positivity)

theorem sum_min (h : Clock a J C w H) (hw : Weight a B S w) (hW : 0 ≤ W)
    (hE : 0 ≤ E) (hcap : Cap a J (W*C) w E) (hj : ∀ j ∈ s, l ≤ j) :
    (∑ j ∈ s, min 1 (freq a W l j * H j)) ≤ E * H l := by
  calc
    _ ≤ ∑ j ∈ s, min 1 (W*C * J^2 * a^l * w j) := by
      apply sum_le_sum
      intro i hi
      exact min_le_min le_rfl (h.cap_estimate hw hW (hj _ hi))
    _ ≤ E * (J^2 * a^l * w l) := hcap l s
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.lower l) hE

theorem sum_square (h : Clock a J C w H) (hw : Weight a B S w) (hW : 0 ≤ W)
    (hj : ∀ j ∈ s, l + K ≤ j) :
    (∑ j ∈ s, (freq a W l j)^2 * H j) ≤ W^2 * C * geometric a * (a⁻¹)^K * H l := by
  have hc := h.C_pos
  have hl := h.positive hw l
  calc
    _ ≤ ∑ j ∈ s, W^2 * C * H l * (a⁻¹)^(j-l) := by
      apply sum_le_sum
      intro i hi
      have hi' := le_trans (Nat.le_add_right l K) (hj _ hi)
      rw [pow_two, mul_assoc]
      apply (mul_le_mul_of_nonneg_left (h.cap_uniform hw hW hi')
        (freq_nonneg hw.a_pos hW l i)).trans
      exact le_of_eq (by unfold freq; ring)
    _ = W^2 * C * H l * ∑ j ∈ s, (a⁻¹)^(j-l) := by rw [Finset.mul_sum]
    _ ≤ W^2 * C * H l * (geometric a * (a⁻¹)^K) :=
      mul_le_mul_of_nonneg_left (shifted_geometric_sum hw.growth hj) (by positivity)
    _ = _ := by ring

theorem sum_mismatch (h : Clock a J C w H) (hw : Weight a B S w) (hW : 0 ≤ W)
    (hj : ∀ j ∈ s, l ≤ j) (hd : 0 ≤ D₀)
    (hD : ∀ j ∈ s, D j ≤ D₀ + H j * η j)
    (hn : ∀ j ∈ s, 0 ≤ η j) (he : (∑ j ∈ s, η j) ≤ E) :
    (∑ j ∈ s, freq a W l j * D j) ≤
      (W * D₀ * geometric a * B / J + W * C * E) * H l := by
  have hl := h.positive hw l
  have hc := h.C_pos
  have hg := geometric_pos hw.growth
  have hz : (∑ j ∈ s, (a⁻¹)^(j-l)) ≤ geometric a := by
    simpa only [pow_zero, mul_one] using
      (shifted_geometric_sum (l := l) (K := 0) hw.growth (s := s) hj)
  calc
    _ ≤ ∑ j ∈ s, (W * D₀ * (a⁻¹)^(j-l) + W * C * H l * η j) := by
      apply sum_le_sum
      intro i hi
      apply (mul_le_mul_of_nonneg_left (hD i hi) (freq_nonneg hw.a_pos hW l i)).trans
      rw [mul_add, ← mul_assoc (freq a W l i) (H i)]
      exact add_le_add (le_of_eq (by unfold freq; ring))
        (mul_le_mul_of_nonneg_right (h.cap_uniform hw hW (hj _ hi)) (hn _ hi))
    _ = W * D₀ * (∑ j ∈ s, (a⁻¹)^(j-l)) + W * C * H l * (∑ j ∈ s, η j) := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ W * D₀ * geometric a + W * C * H l * E :=
      add_le_add (mul_le_mul_of_nonneg_left hz (by positivity))
        (mul_le_mul_of_nonneg_left he (by positivity))
    _ ≤ W * D₀ * geometric a * (B / J * H l) + W * C * H l * E :=
      add_le_add (le_mul_of_one_le_right (by positivity) (h.lower_scaled hw l)) le_rfl
    _ = _ := by ring

end Clock

/-- The first term can absorb fixed band constants by increasing J. -/
def fixedLoss (a B M W D₀ : ℝ) := 4*M^2*W*D₀*geometric a*B

/-- This term determines the needed band width, independently of V and D₀. -/
def geometricLoss (a C M W : ℝ) := 8*M^5*W^2*C*geometric a

/-- The final tolerance E bounds both the cap ratio and the total mismatch. -/
def budget (a B C M W V D₀ J E : ℝ) (K : ℕ) :=
  fixedLoss a B M W D₀ / J + geometricLoss a C M W * (a⁻¹)^K +
    (2*M^2 + 2*M + M*V + 4*M^2*W*C)*E

/-- Total logarithmic cost for squared lengths. A fixed discrepancy D₀ per
generation is harmless. The discrepancy proportional to the number of
returns only requires small total weight E. -/
theorem Clock.sum_cost (h : Clock a J C w H) (hw : Weight a B S w)
    (hcap : Cap a J (W*C) w E)
    (hM : 1 ≤ M) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hj : ∀ j ∈ s, l + K ≤ j) (hd : 0 ≤ D₀)
    (hD : ∀ j ∈ s, D j ≤ D₀ + H j * η j)
    (hn : ∀ j ∈ s, 0 ≤ η j) (he : (∑ j ∈ s, η j) ≤ E) :
    (∑ j ∈ s, generationCost M (freq a W l j) (H j) V (D j)) ≤
      budget a B C M W V D₀ J E K * H l := by
  have hm := zero_lt_one.trans_le hM
  have hE : 0 ≤ E := (sum_nonneg hn).trans he
  have hl : ∀ j ∈ s, l ≤ j := fun j hi => le_trans (Nat.le_add_right l K) (hj j hi)
  let U := 2 * M ^ 2 + 2 * M + M * V
  have hu : 0 ≤ U := by unfold U; positivity
  calc
    _ = U * (∑ j ∈ s, min 1 (freq a W l j * H j)) +
        4 * M^2 * (∑ j ∈ s, freq a W l j * D j) +
        8 * M^5 * (∑ j ∈ s, (freq a W l j)^2 * H j) := by
      unfold generationCost U
      simp only [mul_assoc, sum_add_distrib, Finset.mul_sum]
    _ ≤ U * (E * H l) +
        4 * M^2 * ((W * D₀ * geometric a * B / J + W * C * E) * H l) +
        8 * M^5 * (W^2 * C * geometric a * (a⁻¹)^K * H l) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h.sum_min hw hW hE hcap hl) hu)
        (mul_le_mul_of_nonneg_left (h.sum_mismatch hw hW hl hd hD hn he) (by positivity)))
        (mul_le_mul_of_nonneg_left (h.sum_square hw hW hj) (by positivity))
    _ = _ := by unfold budget fixedLoss geometricLoss U; ring

/-- Parameter order. The band width is fixed first, before the clock
comparison constants and any variation or mean-mismatch bounds. -/
theorem choose_budget (ha : 1 < a) (hC : 0 ≤ C) (M : ℝ) (hW : 0 ≤ W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ {B S : ℝ} {w : ℕ → ℝ}, Weight a B S w → ∀ V D₀ : ℝ,
      ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∃ E₀ : ℝ, 0 < E₀ ∧ ∀ J ≥ J₀,
        Cap a J (W*C) w E₀ ∧ budget a B C M W V D₀ J E₀ K ≤ δ := by
  have h₃ : 0 < δ/3 := by positivity
  have hz : Tendsto (fun k : ℕ => geometricLoss a C M W * (a⁻¹)^k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_pos.mpr (zero_lt_one.trans ha)).le (inv_lt_one_of_one_lt₀ ha)).const_mul
        (geometricLoss a C M W)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hz.eventually_lt_const h₃)
  refine ⟨K₀, ?_⟩
  intro K hk B S w hw V D₀
  let P := fixedLoss a B M W D₀
  let Q := 2*M^2 + 2*M + M*V + 4*M^2*W*C
  let E := (δ/3) / (|Q| + 1)
  have he : 0 < E := by unfold E; positivity
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (hw.cap (W*C) (mul_nonneg hW hC) he)
  refine ⟨max (max 1 (P / (δ/3))) J₁, (le_max_left ..).trans (le_max_left ..), E, he, ?_⟩
  intro J hJ
  refine ⟨hJ₁ J ((le_max_right ..).trans hJ), ?_⟩
  have hj := (le_max_left ..).trans hJ
  have hj' := zero_lt_one.trans_le ((le_max_left ..).trans hj)
  have hp : P / J ≤ δ / 3 := by
    apply (div_le_iff₀ hj').mpr
    rw [mul_comm]
    exact (div_le_iff₀ h₃).mp ((le_max_right ..).trans hj)
  have hq : Q * E ≤ δ / 3 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show Q ≤ |Q| + 1 by linarith only [le_abs_self Q]) he.le)
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < |Q| + 1)).mp (le_refl E)
  have hg : geometricLoss a C M W * (a⁻¹)^K < δ / 3 := hK₀ K hk
  change P / J + _ + Q * E ≤ δ
  linarith only [hp, hq, hg]

/-- Direct path estimate for the actual return products. The index i of U
is local to this partial path. Its physical generation is j₀ + i.
Each constituent chain can itself be a subchain. -/
theorem Clock.product (h : Clock a J C w H) (hw : Weight a B S w)
    (hcap : Cap a J (W*C) w E)
    {U : ℕ → ℕ → Arc} {n : ℕ → ℕ} {b : ℕ → ℕ → ℝ} {j₀ : ℕ}
    (hW : 0 ≤ W) (hV : 0 ≤ V) (hd : 0 ≤ D₀) (hj : l + K ≤ j₀)
    (hc : ∀ i ≤ N, Chain M (U i) (n i))
    (hjoin : ∀ i < N, (U i (n i)).S (U i (n i)).T = (U (i+1) 0).S 0)
    (hb : ∀ i ≤ N, ∀ k ≤ n i, Admissible M (b i k))
    (hr : ∀ i ≤ N, ∀ k ≤ n i, (U i k).ρ ≤ freq a W l (j₀ + i))
    (hcount : ∀ i ≤ N, ↑(n i + 1) ≤ H (j₀ + i))
    (hvar : ∀ i ≤ N, variation (b i) (n i) ≤ V)
    (hD : ∀ i ≤ N, mismatch (U i) (b i) (n i) ≤ D₀ + H (j₀ + i) * η (j₀ + i))
    (hn : ∀ i ≤ N, 0 ≤ η (j₀ + i))
    (he : (∑ i ∈ range (N+1), η (j₀ + i)) ≤ E) :
    Distortion (budget a B C M W V D₀ J E K * H l)
      ((U 0 0).S 0) ((U N (n N)).S (U N (n N)).T) := by
  let A := (range (N+1)).image (fun i => j₀+i)
  have hinj : Set.InjOn (fun i => j₀+i) (Finset.range (N+1) : Set ℕ) :=
    fun _ _ _ _ hij => Nat.add_left_cancel hij
  have hj' : ∀ j ∈ A, l + K ≤ j := by
    intro j hj'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj'
    exact hj.trans (Nat.le_add_right _ _)
  have hn' : ∀ j ∈ A, 0 ≤ η j := by
    intro j hj'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj'
    exact hn i (Nat.le_of_lt_succ (mem_range.mp hi))
  have he' : (∑ j ∈ A, η j) ≤ E := by
    unfold A
    rw [sum_image hinj]
    exact he
  have hc' := h.sum_cost hw hcap (hc 0 (Nat.zero_le _)).one hW hV hj' hd
    (D := fun j => D₀ + H j * η j) (fun _ _ => le_rfl) hn' he'
  unfold A at hc'
  rw [sum_image hinj] at hc'
  have hp := Averaging.product (r := fun i => freq a W l (j₀+i))
    (H := fun i => H (j₀+i)) (B := b) (V := fun _ => V)
    (D := fun i => D₀ + H (j₀+i) * η (j₀+i)) hc hjoin hb hr hcount hD hvar
  exact hp.mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _) hc'

theorem Clock.duration_summable (h : Clock a J C w H) (hw : Weight a B S w) :
    Summable (fun j => H j * (a⁻¹)^j) ∧ (∑' j, H j * (a⁻¹)^j) ≤ C * J^2 * S := by
  have ha := hw.a_pos
  have hn : 0 ≤ (fun j => H j * (a⁻¹)^j) :=
    fun j => mul_nonneg (h.positive hw j).le (by positivity)
  have hs := summable_of_sum_le hn (h.duration hw)
  exact ⟨hs, hs.tsum_le_of_sum_le (h.duration hw)⟩

/-- The relative error from a tube of width u a⁻ʲ plus the drift of
a reference stiffness changing by at most v a⁻ʲ at each return. -/
theorem Clock.sum_errors (h : Clock a J C w H) (hw : Weight a B S w)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (herr : ∀ j ∈ s, η j ≤ (u + v * H j) * (a⁻¹)^j) :
    (∑ j ∈ s, η j) ≤ u * geometric a + v * (C * J^2 * S) := by
  have hg : (∑ j ∈ s, (a⁻¹)^j) ≤ geometric a := by
    simpa using (shifted_geometric_sum (l := 0) (K := 0) (s := s)
      hw.growth (fun _ _ => Nat.zero_le _))
  apply (sum_le_sum herr).trans
  simpa only [Finset.mul_sum, ← sum_add_distrib, add_mul, mul_assoc] using
    add_le_add (mul_le_mul_of_nonneg_left hg hu)
      (mul_le_mul_of_nonneg_left (h.duration hw s) hv)

end Kirchhoff.Gevrey.FarSum

#print axioms Kirchhoff.Gevrey.FarSum.Clock.duration_summable
#print axioms Kirchhoff.Gevrey.FarSum.Clock.sum_errors
#print axioms Kirchhoff.Gevrey.FarSum.Clock.sum_cost
#print axioms Kirchhoff.Gevrey.FarSum.choose_budget
#print axioms Kirchhoff.Gevrey.FarSum.Clock.product
