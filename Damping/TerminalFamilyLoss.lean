module

public import Damping.TerminalFamily

@[expose] public section

/-!
# Dissipation computed from the derivatives of the Fourier coefficients

The derivative is taken on the nonnegative time axis, as for the
physical velocity. The loss is the integral of an actual summable
series, including at time zero.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Cascade Damping.String Set MeasureTheory Filter
open scoped Topology

def coefficientLoss (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n, g (freq n) * derivWithin (fun r => coeff (u r) n) (Ici 0) t ^ 2

namespace FamilySolution

variable {a L R A μ C T t c : ℝ} {ω : Label → ℕ} {H : ℕ → ℝ}
    {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : FamilySolution ω R a L A μ C H g T c u)

include h

theorem coefficient_derivative (ht : t ∈ Ico 0 T) (n : ℕ) :
    HasDerivWithinAt (fun r => coeff (u r) n) (coeff (velocity u t) n) (Ici 0) t := by
  obtain ⟨X,Y,hxy,hs,_⟩ := h.modal
  have hi : Ico (0:ℝ) T ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with s hs hst using ⟨hs,hst⟩
  have hd := ((hs.mode (n+1)).du t ht).mono_of_mem_nhdsWithin hi
  rw [← sineCoefficient_succ (velocity u t) n,(hxy t ht).2]
  refine hd.congr_of_eventuallyEq_of_mem ?_ ht.1
  filter_upwards [hi] with s hs'
  exact (sineCoefficient_succ _ _).symm.trans (congrFun (hxy s hs').1 _)

theorem coefficient_loss (ht : t ∈ Ico 0 T) :
    Summable (fun n => g (freq n) * derivWithin (fun r => coeff (u r) n) (Ici 0) t ^ 2) ∧
    coefficientLoss g u t = spatialPower g u t := by
  have he (n : ℕ) := (h.coefficient_derivative ht n).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  obtain ⟨hs,_,hp,_⟩ := h.physical.loss _ ht
  refine ⟨?_,?_⟩
  · simpa only [he] using hs
  simp only [coefficientLoss,he,hp,power]

theorem integrated_loss :
    IntegrableOn (coefficientLoss g u) (Ico 0 T) ∧
    (∫ t in Ico 0 T, coefficientLoss g u t) = ∫ t in Ico 0 T, spatialPower g u t := by
  have he : coefficientLoss g u =ᵐ[volume.restrict (Ico 0 T)] spatialPower g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact (h.coefficient_loss ht).2
  exact ⟨h.physical.lifetime.1.congr_fun_ae he.symm,integral_congr_ae he⟩

/-- The failure of a strong trace persists along every cofinal approach
to T, even when one only tests the two energy components. -/
theorem no_operator_subsequence {U V W D : OperatorPath} (hw : StrongWave g u T U V W D)
    {ι : Type*} {f : ι → ℝ} {l : Filter ι} [l.NeBot] (hf : Tendsto f l (𝓝[<] T))
    (p q : Dirichlet.H) :
    ¬ Tendsto (fun i => (U (f i) (1/2),V (f i) 0)) l (𝓝 (p,q)) := by
  intro hlim
  let B (x : Dirichlet.H × Dirichlet.H) := (sineBasis.repr x.1,sineBasis.repr x.2)
  have hc : Continuous B := (sineBasis.repr.continuous.comp continuous_fst).prodMk
    (sineBasis.repr.continuous.comp continuous_snd)
  apply h.physical.no_strong_subsequence hf (B (p,q))
  refine (hc.continuousAt.tendsto.comp hlim).congr' ?_
  filter_upwards [hf.eventually (Ico_mem_nhdsLT h.physical.time_pos)] with i hi
  obtain ⟨_,hu,hv⟩ := Dirichlet.physicalPath_apply h.physical.energy_domains hi
  obtain ⟨hU,hV,_⟩ := hw.powers _ hi
  change (sineBasis.repr (U (f i) (1/2)),sineBasis.repr (V (f i) 0)) =
    energyPath u T h.physical.energy_domains (f i)
  rw [← Dirichlet.coordinates_physicalPath,Function.comp_apply,Dirichlet.coordinates_apply,
    hu,hv,hU.applyPower_eq (s := 1/2) (by norm_num),hV.toLp_eq]

end FamilySolution
end Damping.Terminal
