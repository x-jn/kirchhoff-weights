module

public import Unified.JoinString
public import Damping.PowersSharpData

@[expose] public section

/-!
# Exponential tests on physical L² pairs

A graph moment already controls the unweighted graph norm on the
Dirichlet string. When the weight dominates the common logarithmic
correction, it gives smooth data and hence a classical solution on the
positive side. The negative side uses the actual traces of a singular wave.
-/

noncomputable section

open Set Filter MeasureTheory Real Kirchhoff Kirchhoff.Threshold.Zero

namespace Damping.String

theorem PhysicalSingularity.initial_energy {γ φ : ℝ → ℝ} {T c r : ℝ} {w : ℝ → ℝ → ℝ}
    (H : PhysicalSingularity γ φ T c w) (hφ : Weight φ) (hr : 0 < r) :
    Weights.InitialEnergy φ r (w 0) (velocity w 0) := by
  have h₀ := H.domains 0 (left_mem_Ico.mpr H.time_pos) 0
  exact initialEnergy_iff.mpr ⟨h₀.1.1,h₀.2.1,
    ((allWeights_iff.mpr H.data).implications hφ).2 r hr⟩

end Damping.String

namespace Damping.Powers

open Damping.LogWeights

variable {f g φ γ : ℝ → ℝ} {δ σ p r : ℝ}

theorem graph_of_initial_energy (hφ : Weight φ) (hr : 0 < r)
    (he : Weights.InitialEnergy φ r f g) :
    Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) (data f) (data g) := by
  have hd : Summable (fun n => freq n * (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => by have := freq_pos n; positivity) ?_ he.2.2
    intro n
    have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hh := Real.one_le_exp (mul_nonneg hr.le (hφ.2 _ hn))
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by have := freq_pos n; positivity) hh
  apply string_graph
  · apply (summable_nat_add_iff 1).mp
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hd
    intro n
    rw [String.freq_cast,data_succ]
    linarith only [mul_nonneg (freq_pos n).le (sq_nonneg (coeff g n))]
  · apply (summable_nat_add_iff 1).mp
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hd
    intro n
    rw [String.freq_cast,data_succ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (freq_pos n).le

/-- This is spectral solvability with the coefficients of the prescribed
pair as initial data. The one in the high-frequency condition is included. -/
def EveryWeightedSpectral (γ φ : ℝ → ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, (∃ r > (0 : ℝ), Weights.InitialEnergy φ r f g) →
    GloballySolvable Measure.count (fun n : ℕ => (n : ℝ)) (fun n => γ n)
      (fun s => 1+s) (data f) (data g)

/-- For the smooth logarithmic classes the actual initial traces also
agree with the prescribed pair in L². -/
def EveryWeightedDirichlet (γ φ : ℝ → ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, (∃ r > (0 : ℝ), Weights.InitialEnergy φ r f g) →
    DirichletSolution γ f g

theorem not_weighted_spectral (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) : ¬ EveryWeightedSpectral γ φ := by
  intro h
  obtain ⟨_,S,H,_,_⟩ := short_strong_string hγ hφ hfin one_pos one_pos
  have hs := h _ _ ⟨1,one_pos,H.physical.initial_energy hφ one_pos⟩
  rw [S.data_initial.1,S.data_initial.2] at hs
  exact S.solves.no_unique_global S.escape_consequences.2 hs

theorem weighted_spectral_iff (hγ : RegularDamping γ) (hφ : Weight φ) :
    EveryWeightedSpectral γ φ ↔ Waits.criterion γ φ = ⊤ := by
  rw [← Waits.infinite_iff hγ.1 hγ.2.1 hφ.1 hφ.2]
  refine ⟨fun h hc => not_weighted_spectral hγ hφ hc h,?_⟩
  rintro hi f g ⟨r,hr,he⟩
  exact dichotomy_positive hγ hφ hi string_law (measurable_of_countable _) Nat.cast_nonneg
    (graph_of_initial_energy hφ hr he) ⟨r,hr,(initialEnergy_iff.mp he).2.2⟩

theorem power_weighted_spectral_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hφ : Weight φ) : EveryWeightedSpectral (power δ σ) φ ↔
      Waits.criterion (power δ σ) φ = ⊤ := by
  rcases lt_or_ge σ (1/4) with hlt | hbig
  · exact weighted_spectral_iff ((regular_iff hδ hσ).mpr (by linarith)) hφ
  constructor
  · intro _
    exact not_lt_top_iff.mp fun hc => hbig.not_gt ((integral_finite_iff hδ hσ hφ).mp hc).1
  · rintro _ f g ⟨r,hr,he⟩
    exact graph_global hδ hbig hle string_law (measurable_of_countable _) Nat.cast_nonneg
      (graph_of_initial_energy hφ hr he)

theorem supercritical_of_initial_energy (hlt : σ < 1/4)
    (hdom : ∀ᶠ x : ℝ in atTop, weight σ x ≤ φ x)
    (hr : 0 < r) (he : Weights.InitialEnergy φ r f g) :
    ∀ s > critical σ, ∀ t > (0 : ℝ), Moment f g s t := by
  intro s hs t ht
  have hf : Tendsto freq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ freq n from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply he.2.2.of_norm_bounded_eventually_nat
  filter_upwards [hf.eventually hdom,
    hf.eventually (supercritical_eventually hlt.le hs (div_pos ht hr))] with n h₁ h₂
  have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hle : 2*t*freq n^(1/s) ≤ r * φ (freq n) := by
    calc
      _ = r * (2*(t/r)*freq n^(1/s)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₂.trans h₁) hr.le
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul ((exp_le_exp.mpr hle).trans (le_mul_of_one_le_right (exp_pos _).le hn))
    (add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hn)) le_rfl)
    (by positivity) (by positivity)

theorem weighted_dirichlet_iff_of_domination (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hφ : Weight φ) (hdom : ∀ᶠ x : ℝ in atTop, weight σ x ≤ φ x) :
    EveryWeightedDirichlet (power δ σ) φ ↔ Waits.criterion (power δ σ) φ = ⊤ := by
  have hγ := (regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
  constructor
  · intro h
    by_contra hi
    have hf := (Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr (lt_top_iff_ne_top.mpr hi)
    obtain ⟨_,S,H,_,_⟩ := short_strong_string hγ hφ hf one_pos one_pos
    exact S.no_dirichlet_solution (fun n => hγ.2.1 n (Nat.cast_nonneg n))
      (h _ _ ⟨1,one_pos,H.physical.initial_energy hφ one_pos⟩)
  · rintro hi f g ⟨r,hr,he⟩
    obtain ⟨u,v,hs,_⟩ := (weighted_spectral_iff hγ hφ).mpr hi f g ⟨r,hr,he⟩
    have hm := supercritical_of_initial_energy hlt hdom hr he _ (lt_add_one _) 1 one_pos
    obtain ⟨ha,hb⟩ := exists_moment_iff.mp ⟨1,one_pos,hm⟩
    have hs₀ : 0 < critical σ + 1 := (zero_lt_one.trans_le (critical_range hσ hlt).1).trans
      (lt_add_one _)
    have hsol : String.Solves (power δ σ) (Ici 0) (data f) (data g) u v := ⟨rfl,rfl,hs⟩
    have hw := hsol.global_wave (fun n => hγ.2.1 n (Nat.cast_nonneg n)) hδ.le
      (fun n => power_growth hδ.le hσ (by linarith) (Nat.cast_nonneg n))
      (Friction.smooth_of_gevrey hs₀ ha) (Friction.smooth_of_gevrey hs₀ hb)
    exact ⟨u,v,hw,hw.initial_ae he.1 he.2.1⟩

theorem log_weight_dirichlet_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (p : ℝ) :
    EveryWeightedDirichlet (power δ σ) (criticalWeight σ p (max 4 (2*p))) ↔ p ≤ 1 := by
  have hφ := shifted_weight hlt.le p
  rw [← integral_log_weight hδ hσ hlt p]
  constructor
  · intro h
    by_contra hi
    have hγ := (regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
    have hf := (Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr (lt_top_iff_ne_top.mpr hi)
    obtain ⟨_,S,H,_,_⟩ := short_strong_string hγ hφ hf one_pos one_pos
    exact S.no_dirichlet_solution (fun n => hγ.2.1 n (Nat.cast_nonneg n))
      (h _ _ ⟨1,one_pos,H.physical.initial_energy hφ one_pos⟩)
  · intro hi
    have hp := (integral_log_weight hδ hσ hlt p).mp hi
    refine (weighted_dirichlet_iff_of_domination hδ hσ hlt hφ ?_).mpr hi
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx₀ := zero_lt_one.trans_le hx
    have hl : 1 ≤ 4 + log x := by linarith [log_nonneg hx]
    rw [weight,criticalWeight,max_eq_left (by linarith : 2*p ≤ 4),← Real.rpow_two]
    exact div_le_div_of_nonneg_left (rpow_nonneg hx₀.le _)
      (rpow_pos_of_pos (zero_lt_one.trans_le hl) _)
      (rpow_le_rpow_of_exponent_le hl (by linarith))

theorem iterated_weight_dirichlet_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (p : ℝ) :
    EveryWeightedDirichlet (power δ σ) (iteratedWeight σ p) ↔ p ≤ 1 := by
  have hdom := critical_le_iterated hσ hlt (by norm_num : (1:ℝ) < 2) p
  have he : criticalWeight σ 2 (max 4 (2*2)) = weight σ := by
    funext x
    rw [criticalWeight,weight,show max 4 (2*(2:ℝ)) = 4 by norm_num,Real.rpow_two]
  rw [he] at hdom
  rw [weighted_dirichlet_iff_of_domination hδ hσ hlt (iterated_weight hlt p) hdom,
    ← not_lt_top_iff,integral_iterated_iff hδ hσ hlt p,not_lt]

end Damping.Powers
