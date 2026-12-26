module

public import Damping.FrictionBasis
public import Kirchhoff.PDE.Bootstrap
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# From local spectral majorants to a strong solution on the actual string

On each compact interval the sine series is a uniformly convergent series
of vectors in real L². The derivative is obtained by integrating the
continuous candidate and testing every coefficient. This argument also
works at the initial endpoint.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff
open scoped Topology

namespace Damping.Friction

variable {a : ℝ → ℕ → ℝ} {T t : ℝ}

/-- Reconstruct an L² trajectory by the orthonormal sine series. -/
def expand (a : ℝ → ℕ → ℝ) (t : ℝ) : StringSpace :=
  ∑' n, a t n • sineLp n

theorem expand_coeff (ha : RapidOn T a) (ht : t ∈ Ico 0 T) (n : ℕ) :
    sineBasis.repr (expand a t) n = a t n := by
  obtain ⟨x,hx⟩ := Dirichlet.repr_onto sineBasis (a := a t) (ha.square.summable ht)
  have hs : HasSum (fun n => a t n • sineLp n) x := by
    simpa only [coe_sineBasis, hx] using sineBasis.hasSum_repr x
  rw [expand, hs.tsum_eq, hx]

theorem expand_cont (ha : RapidOn T a)
    (hc : ∀ n, ContinuousOn (fun t => a t n) (Ico 0 T)) :
    ContinuousOn (expand a) (Ico 0 T) := by
  intro t ht
  obtain ⟨τ, htτ, hτ⟩ := exists_between ht.2
  have hsub : Icc 0 τ ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt hτ⟩
  obtain ⟨M,hM,hbound⟩ := ha.majorant (τ := τ) ⟨ht.1.trans htτ.le, hτ⟩
  have hc' : ContinuousOn (expand a) (Icc 0 τ) := by
    refine continuousOn_tsum (f := fun n r => a r n • sineLp n)
      (fun n => ((hc n).mono hsub).smul continuousOn_const) hM ?_
    intro n r hr
    rw [norm_smul, orthonormal_sineLp.norm_eq_one n, mul_one]
    exact hbound r hr n
  have hmem : Icc 0 τ ∈ 𝓝[Ico 0 T] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htτ)]
      with y hy hyt using ⟨hy.1,hyt⟩
  exact (hc' t ⟨ht.1, htτ.le⟩).mono_of_mem_nhdsWithin hmem

/-- Identify the vector derivative through the continuous derivative of
the scalar projections. There is no interchange with a limit of a formal
series of derivatives. -/
theorem strong_derivative {U V : ℝ → StringSpace}
    (hc : ContinuousOn V (Ico 0 T))
    (hd : ∀ s ∈ Ico 0 T, ∀ n,
      HasDerivWithinAt (fun r => sineBasis.repr (U r) n)
        (sineBasis.repr (V s) n) (Ico 0 T) s) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt U (V t) (Ico 0 T) t := by
  have sub (s : ℝ) (hs : s ∈ Ico 0 T) : Icc 0 s ⊆ Ico 0 T :=
    fun _ h => ⟨h.1, h.2.trans_lt hs.2⟩
  have hi (s : ℝ) (hs : s ∈ Ico 0 T) : IntervalIntegrable V volume 0 s :=
    (hc.mono (sub s hs)).intervalIntegrable_of_Icc hs.1
  have heq : ∀ s ∈ Ico 0 T, U s = U 0 + ∫ r in (0 : ℝ)..s, V r := by
    intro s hs
    refine sineBasis.repr.injective (lp.ext (funext fun n => ?_))
    let L : StringSpace →L[ℝ] ℝ :=
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).comp sineBasis.repr.toLinearIsometry.toContinuousLinearMap
    have hL : ContinuousOn (fun r => L (V r)) (Icc 0 s) :=
      L.continuous.comp_continuousOn (hc.mono (sub s hs))
    have he : (∫ r in (0 : ℝ)..s, L (V r)) = L (U s) - L (U 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun r => L (U r)) hs.1 _ _ (hL.intervalIntegrable_of_Icc hs.1)
      · exact fun r hr => ((hd r (sub s hs hr) n).mono (sub s hs)).continuousWithinAt
      · intro r hr
        exact (hd r ⟨hr.1.le, hr.2.trans hs.2⟩ n).hasDerivAt
          (Ico_mem_nhds hr.1 (hr.2.trans hs.2))
    change L (U s) = L (U 0 + ∫ r in (0 : ℝ)..s, V r)
    rw [map_add, ← L.intervalIntegral_comp_comm (hi s hs), he]
    ring
  obtain ⟨τ, htτ, hτ⟩ := exists_between ht.2
  have hcc := hc.mono (sub τ ⟨ht.1.trans htτ.le,hτ⟩)
  have ht' : t ∈ Icc 0 τ := ⟨ht.1,htτ.le⟩
  have := Fact.mk ht'
  have hfull : HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, V r)
      (V t) (Icc 0 τ) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (hi t ht)
      (hcc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hcc t ht')
  have hnear : Icc 0 τ ∈ 𝓝[Ico 0 T] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htτ)]
      with y hy hyt using ⟨hy.1,hyt⟩
  exact ((hfull.mono_of_mem_nhdsWithin hnear).const_add (U 0)).congr heq (heq t ht)

end Damping.Friction
