module

public import Damping.GlobalGraphLift
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IsLUB

@[expose] public section

/-!
# Identifying a strong derivative by modal representatives

At a fixed time, take difference quotients along a countable sequence
from the right. Strong convergence in L² gives a subsequence converging
almost everywhere. Modal differentiability then identifies the strong
derivative, without a joint choice of representatives for Hilbert
derivatives at different times.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Filter Set
open scoped Topology

variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {T t : ℝ} {P : ℝ → H} {Z : H}
  {f : ℝ → Y → ℝ} {d : Y → ℝ}

theorem derivative_ae (ht : t ∈ Ico 0 T)
    (hP : ∀ s ∈ Ico 0 T, ⇑(U (P s)) =ᵐ[ν] f s)
    (hd : HasDerivWithinAt P Z (Ico 0 T) t)
    (hf : ∀ᵐ y ∂ν, HasDerivWithinAt (fun s => f s y) (d y) (Ico 0 T) t) :
    ⇑(U Z) =ᵐ[ν] d := by
  obtain ⟨r,-,hr,hr'⟩ := exists_seq_strictAnti_tendsto' ht.2
  have hm (n : ℕ) : r n ∈ Ico 0 T := ⟨ht.1.trans (hr n).1.le,(hr n).2⟩
  have hl : Tendsto r atTop (𝓝[Ico 0 T \ {t}] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr',Eventually.of_forall fun n =>
      ⟨hm n, (hr n).1.ne'⟩⟩
  have hu : Tendsto (fun n => U (slope P t (r n))) atTop (𝓝 (U Z)) :=
    U.continuous.continuousAt.tendsto.comp ((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp hl)
  obtain ⟨φ,hφ,hφ'⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have he (n : ℕ) : ∀ᵐ y ∂ν, U (slope P t (r n)) y =
      slope (fun s => f s y) t (r n) := by
    rw [slope_def_module,map_smul,map_sub]
    filter_upwards [Lp.coeFn_smul (r n - t)⁻¹ (U (P (r n)) - U (P t)),
      Lp.coeFn_sub (U (P (r n))) (U (P t)),hP _ (hm n),hP _ ht] with y h1 h2 h3 h4
    rw [h1,Pi.smul_apply,h2,Pi.sub_apply,h3,h4,slope_def_module]
  filter_upwards [hφ',hf,ae_all_iff.mpr he] with y h1 h2 h3
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp h2).comp (hl.comp hφ.tendsto_atTop)
  exact tendsto_nhds_unique h1 (hs.congr' (Eventually.of_forall fun n => (h3 (φ n)).symm))

end Damping.Spectral
