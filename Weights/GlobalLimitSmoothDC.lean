module

public import Weights.GlobalLimitSmooth
public import Weights.DenjoyCarleman

@[expose] public section

/-!
# The strong and smooth thresholds for Denjoy–Carleman data

The Fourier integration-by-parts estimate at any fixed order gives
arbitrarily many summable moments. There is no estimate comparing
different terms of the defining sequence in this step.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory Real SpatialGevrey

variable {M : ℕ → ℝ} {f g : ℝ → ℝ}

theorem Beurling.roumieu (h : Beurling M f) : Roumieu M f := by
  obtain ⟨F,he,hF,hd⟩ := h
  exact ⟨F,he,hF,1,zero_lt_one,hd _ zero_lt_one⟩

theorem Roumieu.moments (h : Roumieu M f) : Moments (coeff f) := by
  obtain ⟨F,he,hF,B,_,C,_,hd⟩ := h
  have ha : F =ᵐ[stringMeasure] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact he (Ioo_subset_Icc_self hx)
  have hE : Extension f F := ⟨ha,hF.1,hF.2.2,hF.2.1⟩
  have hp : Summable (fun n => 1 / freq n ^ 2) := by
    simpa only [freq,Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  rw [← coeff_ae ha]
  intro k
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg
    (pow_nonneg (freq_pos n).le k) (abs_nonneg _)) (fun n => ?_)
    (hp.mul_left (C * B^(k+2) * M (k+2) * √(2/π) * π))
  rw [mul_one_div,le_div_iff₀ (pow_pos (freq_pos n) _),mul_right_comm,← pow_add]
  exact dc_coeff_order_bound hF.1 hE.compatible n (k+2) (fun x _ => hd (k+2) x)

/-- A single smooth trajectory for every pair of Roumieu initial data
in the quasi-analytic case. -/
theorem dc_global_smooth (hM : DCSequence M) (hq : QuasiAnalytic M)
    (hf : Roumieu M f) (hg : Roumieu M g) :
    ∃ w : ℝ → ℝ → ℝ, (∀ S : ℝ, 0 < S → SmoothSolution w S f g) ∧
      (∀ t ≥ 0, ∀ q : ℝ, InDomain q (w t) ∧ InDomain q (velocity w t)) ∧
      ∀ t ≥ 0, doubledEnergy w t = doubledEnergy w 0 :=
  (dc_global hM hq hf hg).smooth hf.continuousOn hg.continuousOn hf.moments hg.moments

/-- No global strong solution can realize the same Beurling data as a
singular trajectory. -/
theorem BeurlingBreakdown.obstruction (h : BeurlingBreakdown M) :
    ∃ f g, Beurling M f ∧ Beurling M g ∧ ¬ GlobalString f g := by
  obtain ⟨T,f,g,u,hT,hf,hg,hu,hd,htr,_⟩ := h
  exact ⟨f,g,hf,hg,no_global_of_noStrongTrace hT hu (hd 0 ⟨le_rfl,hT⟩) htr⟩

theorem BeurlingBreakdown.not_quasiAnalytic (h : BeurlingBreakdown M)
    (hM : DCSequence M) : ¬ QuasiAnalytic M := by
  obtain ⟨f,g,hf,hg,hn⟩ := h.obstruction
  exact fun hq => hn (dc_global hM hq hf.roumieu hg.roumieu)

/-- The forward implication is unconditional. The converse invokes
precisely the finite-integral construction for the string. -/
theorem dc_global_iff_of_finiteDirection (hb : FiniteDirection) (hM : DCSequence M) :
    QuasiAnalytic M ↔ (∀ f g, Roumieu M f → Roumieu M g → GlobalString f g) := by
  refine ⟨fun hq _ _ => dc_global hM hq,fun hu => ?_⟩
  by_contra hn
  obtain ⟨f,g,hf,hg,hh⟩ := (dc_breakdown_of_finite hb hM hn).obstruction
  exact hh (hu f g hf.roumieu hg.roumieu)

theorem dc_breakdown_iff_of_finiteDirection (hb : FiniteDirection) (hM : DCSequence M) :
    BeurlingBreakdown M ↔ ¬ QuasiAnalytic M :=
  ⟨fun h => h.not_quasiAnalytic hM,dc_breakdown_of_finite hb hM⟩

end Kirchhoff.Weights

