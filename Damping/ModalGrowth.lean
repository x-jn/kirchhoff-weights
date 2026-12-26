module

public import Damping.ModalBasic

@[expose] public section

/-!
# Modal growth estimates for the local theory

A time-dependent forcing can be absorbed up to a constant error in the
derivative. Adding the unused portion of this error to the energy gives an
estimate uniform in frequency. These lemmas do not divide by the frequency.
-/

noncomputable section
open Set
open scoped RealInnerProductSpace NNReal

namespace Damping.Modal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b μ k ω γ r A : ℝ} {c : ℝ → ℝ} {x v f : ℝ → E}

/-- The estimate controls a forced equation, including the mode at frequency zero. -/
theorem energy_growth_with_error
    (hab : a ≤ b) (hμ : 0 < μ) (hk : 0 ≤ k) (hγ : 0 ≤ γ)
    (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hc : ContinuousOn c (Icc a b)) (hcμ : ∀ t ∈ Icc a b, μ ≤ c t)
    (hck : ∀ t ∈ Icc a b, ∀ s ∈ Icc t b, c s - c t ≤ k * (s - t))
    (hx : ContinuousOn x (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hode : ∀ t ∈ Ico a b, HasDerivWithinAt x (ω • v t) (Ici t) t ∧
      HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t + f t) (Ici t) t)
    (hforce : ∀ t ∈ Ico a b, 2 * ⟪v t, f t⟫ ≤ r * energy (c t) (x t) (v t) + A) :
    energy (c b) (x b) (v b) ≤ (energy (c a) (x a) (v a) + (b - a) * A) *
      Real.exp ((k / μ + r) * (b - a)) := by
  let p := fun s : ℝ => (k / μ + r) * s
  let E₀ := fun s => energy (c s) (x s) (v s) + (b - s) * A
  have hE : ContinuousOn E₀ (Icc a b) := (continuousOn_energy hc hx hv).add
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
  have hp : ContinuousOn p (Icc a b) := continuousOn_const.mul continuousOn_id
  have hp' : ∀ t ∈ Ico a b, HasDerivWithinAt p (k / μ + r) (Ici t) t := by
    intro t _
    simpa [p] using (hasDerivWithinAt_id t (Ici t)).const_mul (k / μ + r)
  have hfinal : E₀ b ≤ E₀ a * Real.exp (p b - p a) := by
    apply growth_of_upper_support (p' := fun _ => k / μ + r) hab hE hp hp'
    intro t ht
    let C := fun s => c t + k * (s - t)
    have hCt : C t = c t := by simp [C]
    have hCd : HasDerivWithinAt C k (Ici t) t := by
      simpa [C] using
        (((hasDerivWithinAt_id t (Ici t)).sub_const t).const_mul k).const_add (c t)
    obtain ⟨hxt, hvt⟩ := hode t ht
    rw [← hCt] at hvt
    have hderiv := hasDerivWithinAt_energy_forced hCd hxt hvt
    have herr : HasDerivWithinAt (fun s => (b - s) * A) (-A) (Ici t) t := by
      simpa using ((hasDerivWithinAt_id t (Ici t)).const_sub b).mul_const A
    refine ⟨fun s => energy (C s) (x s) (v s) + (b - s) * A, _, ?_, ?_,
      hderiv.add herr, ?_⟩
    · simp [E₀, hCt]
    · intro s hs
      have hcst : c s ≤ C s := by
        unfold C
        linarith only [hck t (Ico_subset_Icc_self ht) s hs]
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcst (sq_nonneg _))) le_rfl
    · have hlow := energy_ge (hcμ t (Ico_subset_Icc_self ht)) (x t) (v t)
      have hkx : k * ‖x t‖ ^ 2 ≤ k / μ * energy (c t) (x t) (v t) := by
        calc
          _ = k / μ * (μ * ‖x t‖ ^ 2) := by
            rw [← mul_assoc, div_mul_cancel₀ k hμ.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hlow (div_nonneg hk hμ.le)
      have hvel : 0 ≤ 4 * γ * ‖v t‖ ^ 2 := by positivity
      have hmargin : 0 ≤ (k / μ + r) * ((b - t) * A) :=
        mul_nonneg (add_nonneg (div_nonneg hk hμ.le) hr)
          (mul_nonneg (sub_nonneg.mpr ht.2.le) hA)
      dsimp only [E₀]
      linarith only [hkx, hvel, hmargin, hforce t ht]
  simpa [E₀, p, ← mul_sub] using hfinal

/-- The homogeneous estimate needed for propagation of the initial integrable bound. -/
theorem energy_growth
    (hab : a ≤ b) (hμ : 0 < μ) (hk : 0 ≤ k) (hγ : 0 ≤ γ)
    (hc : ContinuousOn c (Icc a b)) (hcμ : ∀ t ∈ Icc a b, μ ≤ c t)
    (hck : ∀ t ∈ Icc a b, ∀ s ∈ Icc t b, c s - c t ≤ k * (s - t))
    (hx : ContinuousOn x (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hode : ∀ t ∈ Ico a b, HasDerivWithinAt x (ω • v t) (Ici t) t ∧
      HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t) (Ici t) t) :
    energy (c b) (x b) (v b) ≤ energy (c a) (x a) (v a) *
      Real.exp (k / μ * (b - a)) := by
  simpa using energy_growth_with_error (ω := ω) (f := fun _ => 0)
    hab hμ hk hγ (r := 0) le_rfl (A := 0) le_rfl hc hcμ hck hx hv
    (by simpa using hode) (by simp)

/-- Stability estimate with bounded squared forcing. -/
theorem energy_growth_forced
    (hab : a ≤ b) (hμ : 0 < μ) (hk : 0 ≤ k) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (hc : ContinuousOn c (Icc a b)) (hcμ : ∀ t ∈ Icc a b, μ ≤ c t)
    (hck : ∀ t ∈ Icc a b, ∀ s ∈ Icc t b, c s - c t ≤ k * (s - t))
    (hx : ContinuousOn x (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hode : ∀ t ∈ Ico a b, HasDerivWithinAt x (ω • v t) (Ici t) t ∧
      HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t + f t) (Ici t) t)
    (hf : ∀ t ∈ Ico a b, ‖f t‖ ^ 2 ≤ A) :
    energy (c b) (x b) (v b) ≤ (energy (c a) (x a) (v a) + (b - a) * A) *
      Real.exp ((k / μ + 1) * (b - a)) := by
  apply energy_growth_with_error hab hμ hk hγ zero_le_one hA hc hcμ hck hx hv hode
  intro t ht
  have hcross := le_trans (le_abs_self _) (abs_real_inner_le_norm (v t) (f t))
  have hcpos := hμ.le.trans (hcμ t (Ico_subset_Icc_self ht))
  unfold energy
  linarith only [hcross, sq_nonneg (‖v t‖ - ‖f t‖), hf t ht,
    mul_nonneg hcpos (sq_nonneg ‖x t‖)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The one-sided increment hypothesis follows from the usual Lipschitz bound. -/
theorem increment_le_of_lipschitzOnWith {K : ℝ≥0}
    (hc : LipschitzOnWith K c (Icc a b)) (t : ℝ) (ht : t ∈ Icc a b)
    (s : ℝ) (hs : s ∈ Icc t b) : c s - c t ≤ (K : ℝ) * (s - t) := by
  have h := hc.dist_le_mul s ⟨ht.1.trans hs.1, hs.2⟩ t ht
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] at h
  exact (le_abs_self _).trans h

end Damping.Modal
