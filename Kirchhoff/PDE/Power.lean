module

public import Kirchhoff.Statement
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral weights and the energy topology

The displacement coordinates carry one extra factor of frequency. Squaring the
spectral multipliers gives the same weight in both energy coordinates.
-/

noncomputable section

namespace Kirchhoff

open Filter Set MeasureTheory
open scoped Topology

private theorem one_le_frequency (n : ℕ) : 1 ≤ freq n :=
  le_add_of_nonneg_left (Nat.cast_nonneg n)

private theorem frequency_positive (n : ℕ) : 0 < freq n :=
  zero_lt_one.trans_le (one_le_frequency n)

@[simp] theorem mode_zero (f : ℝ → ℝ) (n : ℕ) :
    mode 0 f n = coeff f n := by
  simp [mode]

@[simp] theorem mode_half (f : ℝ → ℝ) (n : ℕ) :
    mode (1 / 2) f n = freq n * coeff f n := by
  rw [mode, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

theorem mode_half_add (s : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    mode (1 / 2 + s) f n = freq n ^ (2 * s) * (freq n * coeff f n) := by
  rw [mode, show (2 : ℝ) * (1 / 2 + s) = 2 * s + 1 by ring,
    Real.rpow_add_one (frequency_positive n).ne', mul_assoc]

theorem mode_sq (s : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    mode s f n ^ 2 = freq n ^ (4 * s) * coeff f n ^ 2 := by
  rw [mode, mul_pow, ← Real.rpow_mul_natCast (frequency_positive n).le,
    show 2 * s * ((2 : ℕ) : ℝ) = 4 * s by push_cast; ring]

theorem mode_pair_sq (s : ℝ) (f g : ℝ → ℝ) (n : ℕ) :
    mode (1 / 2 + s) f n ^ 2 + mode s g n ^ 2 =
      freq n ^ (4 * s) * ((freq n * coeff f n) ^ 2 + coeff g n ^ 2) := by
  rw [mode_half_add, mul_pow, ← Real.rpow_mul_natCast (frequency_positive n).le,
    show 2 * s * ((2 : ℕ) : ℝ) = 4 * s by push_cast; ring, mode_sq, mul_add]

variable {f g : ℝ → ℝ} {s r σ : ℝ}

/-- Lower powers require no new regularity because the first frequency is one. -/
theorem InDomain.of_le (hf : InDomain s f) (h : r ≤ s) : InDomain r f := by
  refine ⟨hf.1, Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ hf.2⟩
  intro n
  rw [mode_sq, mode_sq]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_frequency n)
      (mul_le_mul_of_nonneg_left h (by norm_num))) (sq_nonneg _)

/-- Integer power bounds are equivalent to membership in all nonnegative power domains. -/
theorem inDomain_all_nat_iff :
    (∀ k : ℕ, InDomain (k : ℝ) f) ↔ (∀ s : ℝ, 0 ≤ s → InDomain s f) := by
  constructor
  · intro h s _
    obtain ⟨k, hk⟩ := exists_nat_ge s
    exact (h k).of_le hk
  · exact fun h k => h _ (Nat.cast_nonneg k)

theorem summable_weightedEnergy (hf : InDomain (1 / 2 + σ) f) (hg : InDomain σ g) :
    Summable (fun n => freq n ^ (4 * σ) * ((freq n * coeff f n) ^ 2 + coeff g n ^ 2)) :=
  (hf.2.add hg.2).congr (mode_pair_sq σ f g)

theorem weightedEnergy_eq (hf : InDomain (1 / 2 + σ) f) (hg : InDomain σ g) :
    normSq (1 / 2 + σ) f + normSq σ g =
      ∑' n, freq n ^ (4 * σ) * ((freq n * coeff f n) ^ 2 + coeff g n ^ 2) := by
  rw [normSq, normSq, ← hf.2.tsum_add hg.2]
  exact tsum_congr (mode_pair_sq σ f g)

/-- For square-integrable functions the single weighted series controls both domains. -/
theorem weightedEnergy_inDomain_iff
    (hf : MemLp f 2 (volume.restrict (Ioo 0 Real.pi)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 Real.pi))) :
    InDomain (1 / 2 + σ) f ∧ InDomain σ g ↔
      Summable (fun n => freq n ^ (4 * σ) * ((freq n * coeff f n) ^ 2 + coeff g n ^ 2)) := by
  refine ⟨fun h => summable_weightedEnergy h.1 h.2, fun h => ?_⟩
  have hs : Summable (fun n => mode (1 / 2 + σ) f n ^ 2 + mode σ g n ^ 2) :=
    h.congr fun n => (mode_pair_sq σ f g n).symm
  exact ⟨⟨hf, Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hs⟩,
    ⟨hg, Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) hs⟩⟩

variable {u : ℝ → ℝ → ℝ} {t T : ℝ} {a b : ℕ → ℝ}

theorem summable_energyDiff (hf : InDomain (1 / 2) (u t)) (hg : InDomain 0 (velocity u t))
    (hab : Summable (fun n => a n ^ 2 + b n ^ 2)) : Summable (energyDiff u t a b) := by
  refine Summable.of_nonneg_of_le (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    (((hf.2.add hg.2).add hab).mul_left 2)
  intro n
  rw [energyDiff, mode_half, mode_zero]
  nlinarith only [sq_nonneg (freq n * coeff (u t) n + a n),
    sq_nonneg (coeff (velocity u t) n + b n)]

/-- Each of the two energy coordinates lives in the usual real sequence space. -/
abbrev EnergySeq := lp (fun _ : ℕ => ℝ) 2

theorem mem_energySeq_iff {a : ℕ → ℝ} :
    Memℓp a 2 ↔ Summable (fun n => a n ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem EnergySeq.summable_sq (x : EnergySeq) : Summable (fun n => x n ^ 2) :=
  mem_energySeq_iff.mp (lp.memℓp x)

theorem EnergySeq.norm_sq (x : EnergySeq) : ‖x‖ ^ 2 = ∑' n, x n ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    using lp.norm_rpow_eq_tsum (by norm_num) x

/-- The energy path lifted to the product of two real ℓ² spaces. Values outside the
time interval are set to zero and play no role in the left limit. -/
def energyPath (u : ℝ → ℝ → ℝ) (T : ℝ)
    (h : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t))
    (t : ℝ) : EnergySeq × EnergySeq :=
  if ht : t ∈ Ico 0 T then
    (⟨mode (1 / 2) (u t), mem_energySeq_iff.mpr (h t ht).1.2⟩,
     ⟨mode 0 (velocity u t), mem_energySeq_iff.mpr (h t ht).2.2⟩)
  else 0

variable (h : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t))

theorem energyPath_fst (ht : t ∈ Ico 0 T) (n : ℕ) :
    (energyPath u T h t).1 n = freq n * coeff (u t) n := by
  rw [energyPath, dite_eq_left ht]
  exact mode_half _ _

theorem energyPath_snd (ht : t ∈ Ico 0 T) (n : ℕ) :
    (energyPath u T h t).2 n = coeff (velocity u t) n := by
  rw [energyPath, dite_eq_left ht]
  exact mode_zero _ _

theorem energyPath_dist_sq (ht : t ∈ Ico 0 T) (p : EnergySeq × EnergySeq) :
    ‖(energyPath u T h t).1 - p.1‖ ^ 2 + ‖(energyPath u T h t).2 - p.2‖ ^ 2 =
      ∑' n, energyDiff u t p.1 p.2 n := by
  rw [EnergySeq.norm_sq, EnergySeq.norm_sq,
    ← (EnergySeq.summable_sq _).tsum_add (EnergySeq.summable_sq _)]
  apply tsum_congr
  intro n
  rw [FunLike.coe_sub, FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply, energyPath_fst h ht,
    energyPath_snd h ht, energyDiff]

/-- Convergence in the product topology is equivalent to convergence of the sum of
the two squared distances. This works for arbitrary filters and seminormed spaces. -/
theorem tendsto_prod_iff_norm_sq_add {α X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {l : Filter α} {z : α → X × Y} {p : X × Y} :
    Tendsto z l (𝓝 p) ↔
      Tendsto (fun i => ‖(z i).1 - p.1‖ ^ 2 + ‖(z i).2 - p.2‖ ^ 2) l (𝓝 0) := by
  constructor
  · intro hz
    have hx := (tendsto_iff_norm_sub_tendsto_zero.mp hz.fst_nhds).pow 2
    have hy := (tendsto_iff_norm_sub_tendsto_zero.mp hz.snd_nhds).pow 2
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using hx.add hy
  · intro hs
    have component (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
        (hbound : ∀ i, f i ^ 2 ≤ ‖(z i).1 - p.1‖ ^ 2 + ‖(z i).2 - p.2‖ ^ 2) :
        Tendsto f l (𝓝 0) := by
      have hsq : Tendsto (fun i => f i ^ 2) l (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
          (fun _ => sq_nonneg _) hbound
      simpa only [Real.sqrt_sq (hf _), Real.sqrt_zero] using hsq.sqrt
    have hx : Tendsto (fun i => (z i).1) l (𝓝 p.1) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (component _ (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_right (sq_nonneg _)))
    have hy : Tendsto (fun i => (z i).2) l (𝓝 p.2) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (component _ (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_left (sq_nonneg _)))
    exact hx.prodMk_nhds hy

/-- The squared coefficient distance tests genuine product-space convergence,
including along any filter eventually inside the interval. -/
theorem energyPath_tendsto_iff {l : Filter ℝ} (hl : Ico 0 T ∈ l)
    (p : EnergySeq × EnergySeq) :
    Tendsto (energyPath u T h) l (𝓝 p) ↔
      Tendsto (fun t => ∑' n, energyDiff u t p.1 p.2 n) l (𝓝 0) := by
  rw [tendsto_prod_iff_norm_sq_add]
  exact tendsto_congr' ((eventually_mem_set.mpr hl).mono fun _ ht => energyPath_dist_sq h ht p)

/-- The quantification over coefficient sequences in the statement ranges over
exactly the possible strong limits in the two real ℓ² spaces. -/
theorem noStrongTrace_iff_lp (hT : 0 < T)
    (h : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t)) :
    NoStrongTrace u T ↔
      ∀ p : EnergySeq × EnergySeq, ¬ Tendsto (energyPath u T h) (𝓝[<] T) (𝓝 p) := by
  constructor
  · intro H p hp
    have hs := (EnergySeq.summable_sq p.1).add (EnergySeq.summable_sq p.2)
    exact (H p.1 p.2 hs).2 ((energyPath_tendsto_iff h (Ico_mem_nhdsLT hT) p).mp hp)
  · intro H a b hab
    refine ⟨fun t ht => summable_energyDiff (h t ht).1 (h t ht).2 hab, ?_⟩
    have ha : Summable (fun n => a n ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hab
    have hb : Summable (fun n => b n ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_left (sq_nonneg _)) hab
    let p : EnergySeq × EnergySeq :=
      (⟨a, mem_energySeq_iff.mpr ha⟩, ⟨b, mem_energySeq_iff.mpr hb⟩)
    exact fun hp => H p ((energyPath_tendsto_iff h (Ico_mem_nhdsLT hT) p).mpr hp)

end Kirchhoff
