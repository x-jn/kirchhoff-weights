module

public import Kirchhoff.PDE.Bootstrap
public import Kirchhoff.PDE.Spatial
public import Kirchhoff.PDE.Rescale
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From modal equations to the classical string

The local moment estimates justify differentiation at the initial time from the right.
We first control the series themselves, then differentiate the modal energy and the
sine series. The resulting classical field uses the same time parameter as the modes.
-/

noncomputable section

namespace Kirchhoff

open Set Filter MeasureTheory
open scoped Topology ContDiff

variable {b T t : ℝ} {x v : ℝ → ℕ → ℝ}

namespace RapidOn

private theorem freq_ge_one (n : ℕ) : 1 ≤ freq n :=
  le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem div_freq (h : RapidOn T x) : RapidOn T (fun s n => x s n / freq n) := by
  intro τ hτ k
  obtain ⟨M, hM, hdom⟩ := h τ hτ k
  refine ⟨M, hM, fun s hs n => ?_⟩
  rw [abs_div, abs_of_pos (freq_pos n)]
  exact (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) (freq_ge_one n))
    (pow_nonneg (freq_pos n).le _)).trans (hdom s hs n)

theorem mul_sine (h : RapidOn T x) (y : ℝ) :
    RapidOn T (fun s n => x s n * sine n y) := by
  intro τ hτ k
  obtain ⟨M, hM, hdom⟩ := h τ hτ k
  refine ⟨_, hM.mul_right (Real.sqrt (2 / Real.pi)), fun s hs n => ?_⟩
  rw [abs_mul, ← mul_assoc]
  have hn := mul_nonneg (pow_nonneg (freq_pos n).le k) (abs_nonneg (x s n))
  exact mul_le_mul (hdom s hs n) (abs_sine_le n y) (abs_nonneg _) (hn.trans (hdom s hs n))

/-- The polynomial majorants control every real exponent at every physical time. -/
theorem summable_rpow (h : RapidOn T x) (ht : t ∈ Ico 0 T) (r : ℝ) :
    Summable (fun n => freq n ^ r * x t n) := by
  obtain ⟨k, hk⟩ := exists_nat_ge r
  obtain ⟨M, hM, hdom⟩ := h t ht k
  refine hM.of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (freq_pos n).le r)]
  have hkr := Real.rpow_le_rpow_of_exponent_le (freq_ge_one n) hk
  rw [Real.rpow_natCast] at hkr
  exact (mul_le_mul_of_nonneg_right hkr (abs_nonneg _)).trans (hdom t ⟨ht.1, le_rfl⟩ n)

theorem summable_rpow_sq (h : RapidOn T x) (ht : t ∈ Ico 0 T) (r : ℝ) :
    Summable (fun n => (freq n ^ r * x t n) ^ 2) := by
  have hs := (h.summable_rpow ht r).norm
  have hdiag : Function.Injective (fun n : ℕ => (n, n)) := fun _ _ h => congrArg Prod.fst h
  exact ((summable_mul_of_summable_norm hs hs).comp_injective hdiag).congr
    (fun n => (sq _).symm)

end RapidOn

namespace ModalSolution

/-- The acceleration coefficients themselves have all local moment bounds. -/
theorem rapidAcceleration (h : ModalSolution b T x v) :
    RapidOn T (fun s n => -(freq n) * (b + modalStrain x s) * x s n) := by
  have hr := ((h.rapidX.const_mul b).add (h.rapidX.modalStrain_mul h.rapidX)).mul_freq
  exact (hr.const_mul (-1)).congr fun _ _ _ => by ring

private theorem zero_energy_derivative
    (hs : HasDerivWithinAt (modalStrain x)
      (∑' n, 2 * x t n * (freq n * v t n)) (Ici 0) t)
    (hk : HasDerivWithinAt (modalStrain v)
      (∑' n, 2 * v t n * (-(freq n) * (b + modalStrain x t) * x t n)) (Ici 0) t) :
    HasDerivWithinAt (modalEnergy b x v) 0 (Ici 0) t := by
  have hcancel : (∑' n, 2 * v t n * (-(freq n) * (b + modalStrain x t) * x t n)) =
      -(b + modalStrain x t) * (∑' n, 2 * x t n * (freq n * v t n)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by ring
  apply ((hk.add (hs.const_mul b)).add ((hs.pow 2).div_const 2)).congr_deriv
  rw [hcancel]
  push_cast
  ring

/-- Termwise differentiation cancels the kinetic and potential contributions. -/
theorem hasDerivWithinAt_energy (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (modalEnergy b x v) 0 (Ici 0) t :=
  zero_energy_derivative
    (h.rapidX.hasDerivWithinAt_modalStrain h.rapidV.mul_freq h.dx t ht)
    (h.rapidV.hasDerivWithinAt_modalStrain h.rapidAcceleration h.dv t ht)

/-- Conservation holds already for the shifted coefficient. -/
theorem energy_eq (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) :
    modalEnergy b x v t = modalEnergy b x v 0 := by
  have hc : ContinuousOn (modalEnergy b x v) (Icc 0 t) := by
    intro s hs
    have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact (h.hasDerivWithinAt_energy hsT).continuousWithinAt.mono Icc_subset_Ici_self
  refine constant_of_has_deriv_right_zero hc ?_ t ⟨ht.1, le_rfl⟩
  intro s hs
  exact (h.hasDerivWithinAt_energy (t := s) ⟨hs.1, hs.2.trans ht.2⟩).mono (Ici_subset_Ici.2 hs.1)

/-- The first time derivative recovers the unweighted velocity series. -/
theorem time_derivative (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) (y : ℝ) :
    HasDerivWithinAt (fun r => reconstruct x r y) (sineSeries (v t) y) (Ici 0) t := by
  refine (h.rapidX.div_freq.mul_sine y).hasDerivWithinAt_tsum (h.rapidV.mul_sine y) ?_ t ht
  intro s hs n
  have hn := (h.dx s hs n).div_const (freq n)
  rw [mul_div_cancel_left₀ _ (freq_ne_zero n)] at hn
  exact hn.mul_const (sine n y)

theorem velocity_eq (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) :
    velocity (reconstruct x) t = sineSeries (v t) :=
  funext fun y => (h.time_derivative ht y).derivWithin (uniqueDiffOn_Ici 0 t ht.1)

theorem strain_eq (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) :
    strain (reconstruct x t) = modalStrain x t :=
  strain_displacement (h.rapidX.summable ht)

theorem laplacian_eq (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) (y : ℝ) :
    laplacian (reconstruct x t) y = sineSeries (fun n => freq n * x t n) y :=
  laplacian_displacement (h.rapidX.summable ht) (h.rapidX.mul_freq.summable ht) y

/-- The second time derivative is computed within the physical half-line.
Only the identity of the velocity series near the time in question is needed. -/
theorem velocity_derivative (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) (y : ℝ) :
    HasDerivWithinAt (fun r => velocity (reconstruct x) r y)
      (-(b + strain (reconstruct x t)) * laplacian (reconstruct x t) y) (Ici 0) t := by
  have hd := (h.rapidV.mul_sine y).hasDerivWithinAt_tsum (h.rapidAcceleration.mul_sine y)
    (fun s hs n => (h.dv s hs n).mul_const (sine n y)) t ht
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq_of_mem ?_ ht.1
  · rw [h.strain_eq ht, h.laplacian_eq ht, sineSeries, ← tsum_mul_left]
    exact tsum_congr fun n => by ring
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with s hs hsT
    exact congrFun (h.velocity_eq (t := s) ⟨hs, hsT⟩) y

theorem equation (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) (y : ℝ) :
    acceleration (reconstruct x) t y +
      (b + strain (reconstruct x t)) * laplacian (reconstruct x t) y = 0 := by
  have he := (h.velocity_derivative ht y).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  change acceleration (reconstruct x) t y = _ at he
  rw [he, neg_mul, neg_add_cancel]

/-- The physical field returns exactly the original weighted positions. -/
theorem coeff_x (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) (n : ℕ) :
    freq n * coeff (reconstruct x t) n = x t n :=
  freq_mul_coeff_displacement (h.rapidX.summable ht) n

/-- The recovered velocity has exactly the original Fourier coefficients. -/
theorem coeff_v (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) (n : ℕ) :
    coeff (velocity (reconstruct x) t) n = v t n := by
  rw [h.velocity_eq ht, coeff_sineSeries (h.rapidV.summable ht)]

/-- Both components belong to all power domains at all times before the endpoint. -/
theorem inDomain (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) (s : ℝ) :
    InDomain s (reconstruct x t) ∧ InDomain s (velocity (reconstruct x) t) := by
  rw [h.velocity_eq ht]
  refine ⟨⟨memLp_displacement (h.rapidX.summable ht), ?_⟩,
    ⟨memLp_sineSeries (h.rapidV.summable ht), ?_⟩⟩
  · apply (h.rapidX.div_freq.summable_rpow_sq ht (2 * s)).congr
    intro n
    change _ = mode s (displacement (x t)) n ^ 2
    rw [mode, coeff_displacement (h.rapidX.summable ht)]
  · apply (h.rapidV.summable_rpow_sq ht (2 * s)).congr
    intro n
    rw [mode, coeff_sineSeries (h.rapidV.summable ht)]

theorem initial_data (h : ModalSolution b T x v) (hT : 0 < T) (k : ℕ) :
    InDomain (k : ℝ) (reconstruct x 0) ∧ InDomain (k : ℝ) (sineSeries (v 0)) := by
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  rw [← h.velocity_eq ht]
  exact h.inDomain ht k

theorem doubledEnergy_eq_modal (h : ModalSolution b T x v) (ht : t ∈ Ico 0 T) :
    doubledEnergy (reconstruct x) t = modalEnergy 1 x v t := by
  rw [doubledEnergy, h.velocity_eq ht, integral_sineSeries_sq (h.rapidV.summable ht),
    h.strain_eq ht, modalEnergy, one_mul]
  rfl

theorem doubledEnergy_eq_initial (h : ModalSolution 1 T x v) (ht : t ∈ Ico 0 T) :
    doubledEnergy (reconstruct x) t = doubledEnergy (reconstruct x) 0 := by
  rw [h.doubledEnergy_eq_modal ht,
    h.doubledEnergy_eq_modal (t := 0) ⟨le_rfl, ht.1.trans_lt ht.2⟩, h.energy_eq ht]

/-- Smoothness is joint in both independent variables, including the initial time. -/
theorem smooth (h : ModalSolution b T x v) :
    ContDiffOn ℝ ∞ (Function.uncurry (reconstruct x)) (Ico 0 T ×ˢ Icc 0 Real.pi) := by
  obtain ⟨X, V, hX, _, hr, _, hd, _⟩ := h.derivatives
  rw [← hX]
  exact reconstruct_contDiffOn hr hd

/-- Reconstruction of the classical Dirichlet solution for the normalized law. -/
theorem smoothSolution (h : ModalSolution 1 T x v) (hT : 0 < T) :
    SmoothSolution (reconstruct x) T (reconstruct x 0) (sineSeries (v 0)) where
  smooth := h.smooth
  initial := fun y _ => ⟨rfl, congrFun (h.velocity_eq (t := 0) ⟨le_rfl, hT⟩) y⟩
  boundary := fun t _ => ⟨displacement_zero (x t), displacement_pi (x t)⟩
  time := by
    intro t ht y _
    have hu := uniqueDiffOn_Ici 0 t ht.1
    have h₁ := h.time_derivative ht y
    have h₂ := h.velocity_derivative ht y
    exact ⟨h₁.congr_deriv (h₁.derivWithin hu).symm, h₂.congr_deriv (h₂.derivWithin hu).symm⟩
  space := by
    intro t ht y _
    have h₁ := hasDerivAt_displacement (h.rapidX.summable ht) y
    have h₂ := hasDerivAt_deriv_displacement (h.rapidX.summable ht)
      (h.rapidX.mul_freq.summable ht) y
    exact ⟨h₁.congr_deriv h₁.deriv.symm, h₂.congr_deriv h₂.deriv.symm⟩
  integrable := by
    intro t ht
    rw [h.velocity_eq ht]
    exact ⟨integrableOn_deriv_displacement_sq (h.rapidX.summable ht),
      integrableOn_sineSeries_sq (h.rapidV.summable ht)⟩
  equation := fun _ ht y _ => h.equation ht y

variable {c : ℝ}

/-- A quantitative loss of compactness excludes every strong subsequential limit,
even if one first passes to a net of times approaching the endpoint. -/
theorem no_strong_subsequence (h : ModalSolution b T x v) (hT : 0 < T)
    (hc : 0 < c) (he : Escape.Escapes (𝓝[<] T) x v c)
    {a d : ℕ → ℝ} (had : Summable (fun n => a n ^ 2 + d n ^ 2))
    {ι : Type*} {f : ι → ℝ} {k : Filter ι} [k.NeBot] (hf : Tendsto f k (𝓝[<] T)) :
    ¬ Tendsto (fun j => ∑' n, energyDiff (reconstruct x) (f j) a d n) k (𝓝 0) := by
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  exact Escape.no_strong_subsequence hT hc
    (he.congr (ht.mono fun _ h₀ => h.coeff_x h₀) (ht.mono fun _ h₀ => h.coeff_v h₀))
    (fun _ h₀ => ⟨(h.inDomain h₀ _).1, (h.inDomain h₀ _).2⟩) had hf

theorem terminal (h : ModalSolution b T x v) (hT : 0 < T) (hc : 0 < c)
    (he : Escape.Escapes (𝓝[<] T) x v c) :
    NoStrongTrace (reconstruct x) T ∧
      ∀ σ : ℝ, 0 < σ →
        Tendsto (fun t => normSq (1 / 2 + σ) (reconstruct x t) +
          normSq σ (velocity (reconstruct x) t)) (𝓝[<] T) atTop :=
  Escape.terminal hT hc he (fun _ ht => h.coeff_x ht) (fun _ ht => h.coeff_v ht)
    (fun _ ht s _ => h.inDomain ht s)

/-- Reconstruction at unit offset keeps one time, one solution and one pair of
data through all of the terminal assertions. -/
theorem classicalBlowup_one (h : ModalSolution 1 T x v) (hT : 0 < T) (hc : 0 < c)
    (he : Escape.Escapes (𝓝[<] T) x v c) : ClassicalBlowup :=
  ⟨T, reconstruct x 0, sineSeries (v 0), reconstruct x, hT, h.initial_data hT,
    h.smoothSolution hT, fun _ ht s _ => h.inDomain ht s,
    fun _ ht => h.doubledEnergy_eq_initial ht, h.terminal hT hc he⟩

/-- The analytic implication at the end of the cascade. The hypotheses concern
the shifted modal system before the change of time and amplitude. -/
theorem classicalBlowup (h : ModalSolution b T x v) (hb : 0 < b)
    (hT : 0 < T) (hc : 0 < c) (he : Escape.Escapes (𝓝[<] T) x v c) : ClassicalBlowup := by
  obtain ⟨d, hd, he'⟩ := Rescale.escapes hb hc he
  exact (Rescale.normalize hb h).classicalBlowup_one (Rescale.terminal_pos hb hT) hd he'

end ModalSolution

end Kirchhoff
