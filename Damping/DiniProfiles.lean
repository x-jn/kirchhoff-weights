module

public import Damping.DiniCriterion

@[expose] public section

/-!
# Which data profiles can pass the general test?

For a regular damping law, the ordinary integral diverges exactly when
the general Osgood test succeeds for some continuous lower profiles
bounded pointwise by the damping and the data weight. The necessity
here is only for this test. It makes no assertion about the lifetime of
any solution.
-/

open Set MeasureTheory

namespace Damping.Dini

variable {γ δ φ ψ : ℝ → ℝ} {r : ℝ}

private theorem measurable_on_tail (hφ : Weight φ) :
    AEMeasurable φ (volume.restrict (Ioi 1)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
  have hm : Monotone (fun x : Ioi (1 : ℝ) => φ x) :=
    fun x y hxy => hφ.1 (mem_Ioi.mp x.property).le (mem_Ioi.mp y.property).le hxy
  exact hm.measurable

/-- No monotonicity or growth assumption on the two upper bounds is
needed to rule out a finite Dini integral when the lower test succeeds. -/
theorem not_converges_of_minorants (hδ : Weight δ) (hψ : Weight ψ)
    (hd : ∀ x ≥ 1, δ x ≤ γ x) (hp : ∀ x ≥ 1, ψ x ≤ r * φ x)
    (hr : 0 < r) (hdiv : Osgood.Diverges (fun x => ψ x + δ x) (Osgood.running δ)) :
    ¬ Converges γ φ := by
  intro hi
  have hcomp : Converges δ ψ := by
    have hm := measurable_on_tail hδ
    have hn := measurable_on_tail hψ
    have hx := (measurable_id' (α := ℝ)).aemeasurable
      (μ := volume.restrict (Ioi 1)) |>.pow_const (2 : ℕ)
    refine Integrable.mono_nonneg (Integrable.const_mul hi (r + 1))
      (((aemeasurable_const.add hm).mul (hn.add hm)).div hx).aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact div_nonneg (mul_nonneg (add_nonneg zero_le_one (hδ.2 _ (mem_Ioi.mp hx).le))
        (add_nonneg (hψ.2 _ (mem_Ioi.mp hx).le) (hδ.2 _ (mem_Ioi.mp hx).le))) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h1 := (mem_Ioi.mp hx).le
      have hγ := (hδ.2 x h1).trans (hd x h1)
      have hφ := (mul_nonneg_iff_of_pos_left hr).mp ((hψ.2 x h1).trans (hp x h1))
      have hle : ψ x + δ x ≤ (r + 1) * (φ x + γ x) := by
        linarith only [hd x h1, hp x h1, hφ, mul_nonneg hr.le hγ]
      rw [← mul_div_assoc, mul_left_comm (r + 1)]
      exact div_le_div_of_nonneg_right (mul_le_mul (add_le_add le_rfl (hd x h1)) hle
        (add_nonneg (hψ.2 _ h1) (hδ.2 _ h1)) (add_nonneg zero_le_one hγ)) (sq_nonneg _)
  obtain ⟨p, N, h0, hmono, hlt⟩ :=
    hdiv ((1 + 1) * remainder (fun x => (1 + δ x) * (ψ x + δ x)) 1)
  have hb := lower_sums_bounded hδ.1 hδ.2 hψ.1 hψ.2 hcomp zero_lt_one h0 hmono N
  simp only [one_mul] at hb
  exact hlt.not_ge hb

/-- An exact criterion for the existence of profiles usable in the
general theorem with a pointwise comparison at the prescribed radius. -/
theorem criterion_iff_profiles (hγ : RegularDamping γ) (hφ : Weight φ) (hr : 0 < r) :
    Waits.criterion γ φ = ⊤ ↔
      ∃ δ ψ : ℝ → ℝ, GlobalProfiles (fun x => γ (max 0 x)) δ ψ ∧
        ∀ x ≥ 1, ψ x ≤ r * φ x := by
  rw [← Waits.infinite_iff hγ.1 hγ.2.1 hφ.1 hφ.2]
  constructor
  · intro hI
    obtain ⟨hg, hg0, θ, hθ, hq⟩ := hγ
    have hm : MonotoneOn γ (Ici 1) := hg.mono (Ici_subset_Ici.mpr zero_le_one)
    have hp : ∀ x ≥ 1, 0 ≤ γ x := fun x hx => hg0 x (zero_le_one.trans hx)
    obtain ⟨ψ, hc, hψ, hψ0, hle, _, hd⟩ :=
      exists_continuous_minorant hm hp hθ hq hφ.1 hφ.2 hI hr
    refine ⟨γ, ψ, ⟨measurable_extension hg, fun _ _ => hg0 _ (le_max_left _ _),
      ⟨1 + γ 1, add_nonneg zero_le_one (hp 1 le_rfl), ?_⟩,
      ⟨hm, hp⟩, damping_continuous hm hp hθ hq, ?_,
      ⟨hψ.monotoneOn _, fun _ _ => hψ0 _⟩, hc.continuousOn, diverges_running hp hθ hq hd⟩, hle⟩
    · intro x hx
      dsimp only
      rw [max_eq_right hx]
      exact damping_linear_bound hg hg0 hθ hq x hx
    · intro x hx
      dsimp only
      rw [max_eq_right (zero_le_one.trans hx)]
  · rintro ⟨δ, ψ, ⟨_, _, _, hδ, _, hd, hψ, _, hdiv⟩, hle⟩
    refine not_converges_of_minorants hδ hψ ?_ hle hr hdiv
    intro x hx
    simpa only [max_eq_right (zero_le_one.trans hx)] using hd x hx

end Damping.Dini
