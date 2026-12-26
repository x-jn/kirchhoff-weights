module

public import Damping.StringDefs
public import Damping.ModalGrowth
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local uniform moment bounds on the string

The estimates start from the two spectral Sobolev hypotheses at time zero.
For each closed interval preceding the terminal time, the same modal growth
factor works at every frequency. Its size can depend on the interval.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ : ℝ → ℝ} {T t τ : ℝ}

/-- Positive coefficient of the string, in the unscaled variables. -/
def stiffness (u : ℝ → ℕ → ℝ) (t : ℝ) : ℝ :=
  1 + Local.strain Measure.count (fun n : ℕ => (n : ℝ)) (u t)

theorem stiffness_ge (u : ℝ → ℕ → ℝ) (t : ℝ) : 1 ≤ stiffness u t :=
  le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem Solves.mode (hs : Solves γ (Ico 0 T) u₀ v₀ u v) (n : ℕ) :
    Local.IsModal (Ico 0 T) 0 (n : ℝ) (γ n) (stiffness u) (u₀ n) (v₀ n)
      (fun t => u t n) (fun t => v t n) :=
  (Measure.ae_count_iff.mp hs.2.2.modes) n

/-- Only a single additional moment is needed to pass from the squared
Sobolev moments to absolute summability of the coefficients. -/
theorem SmoothData.absolute {f : ℕ → ℝ} (hf : SmoothData f) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ)^k * |f n|) := by
  have hm := hf (↑((k + 1) * 2) / 4) (by positivity)
  rw [show 4 * (↑((k + 1) * 2) / 4 : ℝ) = ↑((k + 1) * 2) by ring] at hm
  simp_rw [Real.rpow_natCast, pow_mul] at hm
  refine Summable.of_norm_bounded_eventually_nat
    (hm.add ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide))) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hab : ((n : ℝ)^(k+1) * |f n|) * (n : ℝ)⁻¹ = (n : ℝ)^k * |f n| := by
    rw [pow_succ]
    field_simp
  have hsq := sq_nonneg ((n : ℝ)^(k+1) * |f n| - (n : ℝ)⁻¹)
  rw [sub_sq, mul_pow, sq_abs, inv_pow, mul_assoc 2, hab] at hsq
  rw [Real.norm_of_nonneg (by positivity)]
  linarith only [hsq, show 0 ≤ (n : ℝ)^k * |f n| by positivity]

/-- The value of a local Lipschitz bound for the coefficient affects only
the constant in the majorant. -/
def UpperSlope (c : ℝ → ℝ) (τ K : ℝ) : Prop :=
  ∀ t ∈ Icc 0 τ, ∀ s ∈ Icc t τ, c s - c t ≤ K * (s - t)

theorem Solves.growth (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hγ : ∀ n : ℕ, 0 ≤ γ n) {K : ℝ} (hK : 0 ≤ K) (hτ : τ < T)
    (hc : ContinuousOn (stiffness u) (Icc 0 τ)) (hL : UpperSlope (stiffness u) τ K)
    (ht : t ∈ Icc 0 τ) (n : ℕ) :
    (v t n)^2 + ((n : ℝ) * u t n)^2 ≤
      ((v₀ n)^2 + stiffness u 0 * ((n : ℝ) * u₀ n)^2) * Real.exp (K * τ) := by
  let x := fun r => (n : ℝ) • u r n
  let w := fun r => v r n
  have hmode := hs.mode n
  have hsub : Icc (0 : ℝ) t ⊆ Ico 0 T := fun _ h =>
    ⟨h.1, h.2.trans_lt (ht.2.trans_lt hτ)⟩
  have sub : Icc (0 : ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc_right ht.2
  have hL' : ∀ r ∈ Icc (0 : ℝ) t, ∀ s ∈ Icc r t,
      stiffness u s - stiffness u r ≤ K * (s - r) :=
    fun r hr s h => hL r (sub hr) s ⟨h.1, h.2.trans ht.2⟩
  have hx : ContinuousOn x (Icc 0 t) := fun r hr =>
    ((hmode.du r (hsub hr)).mono hsub).continuousWithinAt.const_smul (n : ℝ)
  have hw : ContinuousOn w (Icc 0 t) := fun r hr =>
    ((hmode.dv r (hsub hr)).mono hsub).continuousWithinAt
  have H := Modal.energy_growth (ω := (n : ℝ)) ht.1 zero_lt_one hK (hγ n)
    (hc.mono sub) (fun r _ => stiffness_ge u r) hL' hx hw (by
      intro r hr
      have hrt := hsub (Ico_subset_Icc_self hr)
      have hn : Ico (0 : ℝ) T ∈ 𝓝[Ici r] r :=
        mem_of_superset (Ico_mem_nhdsGE hrt.2) (Ico_subset_Ico_left hrt.1)
      exact ⟨((hmode.du r hrt).mono_of_mem_nhdsWithin hn).const_smul (n : ℝ),
        (hmode.dv r hrt).mono_of_mem_nhdsWithin hn⟩)
  have hiu : u 0 n = u₀ n := hmode.initialU
  have hiv : v 0 n = v₀ n := hmode.initialV
  simp only [Modal.energy, x, w, smul_eq_mul, Real.norm_eq_abs, sq_abs, hiu, hiv,
    div_one, sub_zero] at H
  refine le_trans (b := (v t n)^2 + stiffness u t * ((n : ℝ) * u t n)^2)
    (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (stiffness_ge u t))) ?_
  exact H.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
    (add_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans (stiffness_ge u 0))
      (sq_nonneg _))))


/-- A spectral square estimate yields a pointwise bound by a fixed multiple
of the original energy amplitude. -/
private theorem amplitude {a b x y c F : ℝ} (hc : 1 ≤ c) (hF : 1 ≤ F)
    (h : y^2 + x^2 ≤ (b^2 + c * a^2) * F) :
    |x| ≤ c * F * (|a| + |b|) ∧ |y| ≤ c * F * (|a| + |b|) := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hF₀ : 0 ≤ F := zero_le_one.trans hF
  have h₀ : 0 ≤ c * F * (|a| + |b|) := by positivity
  have h₁ : 1 ≤ c * F := one_le_mul_of_one_le_of_one_le hc hF
  have hp : b^2 + c * a^2 ≤ c * (|a| + |b|)^2 := by
    rw [add_sq, sq_abs, sq_abs]
    linarith only [le_mul_of_one_le_left (sq_nonneg b) hc,
      mul_nonneg hc₀ (mul_nonneg (abs_nonneg a) (abs_nonneg b))]
  have H : y^2 + x^2 ≤ (c * F * (|a| + |b|))^2 := by
    refine (h.trans (mul_le_mul_of_nonneg_right hp hF₀)).trans ?_
    rw [mul_pow]
    have hcF : c * F ≤ (c * F)^2 := by
      rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₁
    convert mul_le_mul_of_nonneg_right hcF (sq_nonneg (|a| + |b|)) using 1
    ring
  exact ⟨abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) H) h₀,
    abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) H) h₀⟩

/-- The common majorant for both the frequency-weighted displacement and
velocity is summable after multiplication by each natural power. -/
theorem Solves.moment (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hγ : ∀ n : ℕ, 0 ≤ γ n) (hu : SmoothData u₀) (hv : SmoothData v₀)
    {K : ℝ} (hK : 0 ≤ K) (hτ : τ ∈ Ico 0 T)
    (hc : ContinuousOn (stiffness u) (Icc 0 τ)) (hL : UpperSlope (stiffness u) τ K)
    (k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ t ∈ Icc 0 τ, ∀ n : ℕ,
      (n : ℝ)^k * |(n : ℝ) * u t n| ≤ M n ∧ (n : ℝ)^k * |v t n| ≤ M n := by
  let C := stiffness u 0 * Real.exp (K * τ)
  refine ⟨_, ((hu.absolute (k+1)).add (hv.absolute k)).mul_left C, ?_⟩
  intro t ht n
  obtain ⟨hx, hy⟩ := amplitude (stiffness_ge u 0)
    (Real.one_le_exp_iff.mpr (mul_nonneg hK hτ.1)) (hs.growth hγ hK hτ.2 hc hL ht n)
  have hpos : 0 ≤ (n : ℝ)^k := by positivity
  have H : (n : ℝ)^k * (C * (|(n : ℝ) * u₀ n| + |v₀ n|)) =
      C * ((n : ℝ)^(k+1) * |u₀ n| + (n : ℝ)^k * |v₀ n|) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), pow_succ]
    ring
  exact ⟨(mul_le_mul_of_nonneg_left hx hpos).trans_eq H,
    (mul_le_mul_of_nonneg_left hy hpos).trans_eq H⟩

end Damping.String
