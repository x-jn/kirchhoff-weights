module

public import Damping.GrowthBounds
public import Damping.WaitsTail

@[expose] public section

/-!
# Geometric shells for Lemma 3.3

The square-root correction telescopes by concavity. No differentiability
of the monotone weight and no ratio bound on consecutive long waits is used.
-/

noncomputable section
namespace Damping.Waits

open Filter MeasureTheory Set Topology

variable {γ φ : ℝ → ℝ} {R a C L r u x : ℝ} {k : ℕ}

theorem log_four_bound (hL : 1 ≤ L) (hr : L ≤ r) :
    Real.log L ^ 4 ≤ 4096 * r ^ (1 / 2 : ℝ) := by
  have hL0 := zero_lt_one.trans_le hL
  have hr0 := hL0.le.trans hr
  have hlog := (Real.log_le_log hL0 hr).trans
    (Real.log_le_rpow_div hr0 (by norm_num : (0 : ℝ) < 1 / 8))
  calc
    _ ≤ (r ^ (1 / 8 : ℝ) / (1 / 8)) ^ 4 := pow_le_pow_left₀ (Real.log_nonneg hL) hlog 4
    _ = _ := by
      rw [div_pow, ← Real.rpow_mul_natCast hr0,
        show (1 / 8 : ℝ) * ((4 : ℕ) : ℝ) = 1 / 2 by norm_num]
      ring

/-- The pointwise estimate behind the short-wait term. -/
theorem short_density_le (hγ0 : ∀ z ≥ 0, 0 ≤ γ z) (hφ0 : ∀ z ≥ 1, 0 ≤ φ z)
    (hL : 1 ≤ L) (hr : L ≤ r) (hu : 0 ≤ u) (hup : u ≤ 1 + γ r) :
    (u + Real.log L ^ 2) * u / r ^ 2 ≤ envelope γ φ r := by
  have hr1 := hL.trans hr
  have hg := hγ0 r (zero_le_one.trans hr1)
  have hf := hφ0 r hr1
  have hp := Real.one_le_rpow hr1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hu2 : u ^ 2 ≤ 1 + 2 * ((1 + γ r) * (φ r + γ r)) := by
    apply (pow_le_pow_left₀ hu hup 2).trans
    nlinarith [mul_nonneg hg hf, sq_nonneg (γ r)]
  unfold envelope
  apply div_le_div_of_nonneg_right _ (sq_nonneg r)
  have hy : (u + Real.log L ^ 2) * u ≤ 2 * u ^ 2 + Real.log L ^ 4 := by
    nlinarith only [sq_nonneg (u - Real.log L ^ 2), sq_nonneg u, sq_nonneg (Real.log L ^ 2)]
  linarith only [hp, hy, hu2, log_four_bound hL hr]

/-- A useful form of concavity that is valid even when `s=t`. -/
theorem sqrt_gap {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (s - t) / Real.sqrt s ≤ 2 * (Real.sqrt s - Real.sqrt t) := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hs)]
  nlinarith only [Real.sq_sqrt hs.le, Real.sq_sqrt ht, sq_nonneg (Real.sqrt s - Real.sqrt t)]

/-- Using a constant lower bound at the right endpoint costs a factor of `a`. -/
def shellFactor (a : ℝ) (k : ℕ) : ℝ := a ^ k * a ^ 2 / (a - 1)

theorem shellFactor_pos (ha : 1 < a) (k : ℕ) : 0 < shellFactor a k :=
  div_pos (mul_pos (pow_pos (zero_lt_one.trans ha) k) (sq_pos_of_pos (zero_lt_one.trans ha)))
    (sub_pos.mpr ha)

theorem scaled_shell {f : ℝ → ℝ} {c : ℝ} (hf : IntegrableOn f (Ioi 1))
    (ha : 1 < a) (hL : 1 ≤ L) (hx : x = L * a ^ k) (hc : 0 ≤ c)
    (hl : ∀ z ∈ Ioc x (x * a), c / z ^ 2 ≤ f z) :
    c / L ≤ shellFactor a k * ((∫ z in Ioi x, f z) - (∫ z in Ioi (x * a), f z)) := by
  have hx1 : 1 ≤ x := by rw [hx]; exact one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ ha.le)
  have hxa := le_mul_of_one_le_right (zero_le_one.trans hx1) ha.le
  have ha0 := zero_lt_one.trans ha
  have hL0 := zero_lt_one.trans_le hL
  have hsub := sub_pos.mpr ha
  calc
    c / L = shellFactor a k * ((x * a - x) * (c / (x * a) ^ 2)) := by
      rw [hx, shellFactor]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (shell_lower hf hx1 hxa hc hl) (shellFactor_pos ha k).le

/-- The decrease in this potential controls both parts of the wait. -/
def potential (γ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ r in Ioi x, envelope γ φ r) + 2 * Real.sqrt (tail γ φ x)

theorem potential_nonneg (hγ0 : ∀ z ≥ 0, 0 ≤ γ z) (hφ0 : ∀ z ≥ 1, 0 ≤ φ z)
    (hx : 1 ≤ x) : 0 ≤ potential γ φ x := by
  unfold potential
  refine add_nonneg (setIntegral_nonneg measurableSet_Ioi ?_) (by positivity)
  intro r hr
  have hb := density_bounds hγ0 hφ0 (hx.trans (mem_Ioi.mp hr).le)
  exact (by positivity : 0 ≤ 1 / r ^ 2).trans (hb.1.trans hb.2)

theorem potential_tendsto_zero
    (hi : IntegrableOn (density γ φ) (Ioi 1)) (he : IntegrableOn (envelope γ φ) (Ioi 1)) :
    Tendsto (potential γ φ) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi 1 he (tendsto_id (α := ℝ))
  have ht := h.const_sub (∫ r in Ioi 1, envelope γ φ r)
  rw [sub_self] at ht
  have he' : Tendsto (fun x => ∫ r in Ioi x, envelope γ φ r) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    change (∫ r in Ioi 1, envelope γ φ r) - (∫ r in (1 : ℝ)..x, envelope γ φ r) = _
    rw [sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_interval_add_Ioi he
      (he.mono_set (Ioi_subset_Ioi hx))).symm
  unfold potential
  simpa only [Real.sqrt_zero, mul_zero, add_zero] using
    he'.add ((tail_tendsto_zero hi).sqrt.const_mul 2)

/-- One shell controls one full wait. The offset `k` is fixed,
independently of `R` and of the generation. -/
theorem wait_cost_le (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ z ≥ 0, 0 ≤ γ z)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ z ≥ 1, 0 ≤ φ z)
    (hi : IntegrableOn (density γ φ) (Ioi 1)) (he : IntegrableOn (envelope γ φ) (Ioi 1))
    (ha : 1 < a) (hC : 1 ≤ C) (hshift : C ≤ a ^ k) (hR : 1 ≤ R) (j : ℕ) :
    long γ φ (tail γ φ) R a C k j * ups γ R a C j / freq R a j ≤
      shellFactor a k * (potential γ φ (freq R a (j + k)) -
        potential γ φ (freq R a (j + 1 + k))) := by
  let L := freq R a j
  let x := freq R a (j + k)
  let u := ups γ R a C j
  have hL : 1 ≤ L := one_le_freq hR ha.le j
  have hx : x = L * a ^ k := freq_add R a j k
  have hc : 1 ≤ C * L := one_le_mul_of_one_le_of_one_le hC hL
  have hcx : C * L ≤ x := by
    rw [hx, mul_comm C]; exact mul_le_mul_of_nonneg_left hshift (zero_le_one.trans hL)
  have hlx := (le_mul_of_one_le_left (zero_le_one.trans hL) hC).trans hcx
  have hx1 := hL.trans hlx
  have hu : 0 ≤ u := add_nonneg zero_le_one (hγ0 _ (zero_le_one.trans hc))
  have hup (z : ℝ) (hz : x ≤ z) : u ≤ 1 + γ z :=
    add_le_add_right (hγ (zero_le_one.trans hc)
      (zero_le_one.trans (hx1.trans hz)) (hcx.trans hz)) 1
  have hs : (u + Real.log L ^ 2) * u / L ≤ shellFactor a k *
      ((∫ r in Ioi x, envelope γ φ r) - (∫ r in Ioi (x * a), envelope γ φ r)) := by
    apply scaled_shell he ha hL hx (mul_nonneg (add_nonneg hu (sq_nonneg _)) hu)
    exact fun z hz => short_density_le hγ0 hφ0 hL (hlx.trans hz.1.le) hu (hup z hz.1.le)
  have hp : (1 + φ x) * u / L ≤ shellFactor a k * (tail γ φ x - tail γ φ (x * a)) := by
    apply scaled_shell hi ha hL hx (mul_nonneg (add_nonneg zero_le_one (hφ0 _ hx1)) hu)
    intro z hz
    have hz1 := hx1.trans hz.1.le
    unfold density
    apply div_le_div_of_nonneg_right _ (sq_nonneg z)
    rw [mul_comm (1 + φ x)]
    exact mul_le_mul (hup z hz.1.le) (add_le_add_right (hφ hx1 hz1 hz.1.le) 1)
      (add_nonneg zero_le_one (hφ0 _ hx1)) (hu.trans (hup z hz.1.le))
  have ht := tail_pos hγ0 hφ0 hi x hx1
  have ht' := tail_pos hγ0 hφ0 hi (x * a) (one_le_mul_of_one_le_of_one_le hx1 ha.le)
  have hq : Phi φ (tail γ φ) x * u / L ≤ shellFactor a k *
      (2 * (Real.sqrt (tail γ φ x) - Real.sqrt (tail γ φ (x * a)))) := by
    calc
      _ = ((1 + φ x) * u / L) / Real.sqrt (tail γ φ x) := by unfold Phi; ring
      _ ≤ (shellFactor a k * (tail γ φ x - tail γ φ (x * a))) /
          Real.sqrt (tail γ φ x) := div_le_div_of_nonneg_right hp (Real.sqrt_nonneg _)
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (sqrt_gap ht ht'.le) (shellFactor_pos ha k).le
  rw [show j + 1 + k = j + k + 1 by omega, freq_succ]
  change (u + Real.log L ^ 2 + Phi φ (tail γ φ) x) * u / L ≤
    shellFactor a k * (potential γ φ x - potential γ φ (x * a))
  rw [add_mul, add_div]
  apply (add_le_add hs hq).trans
  unfold potential
  exact le_of_eq (by ring)

end Damping.Waits
