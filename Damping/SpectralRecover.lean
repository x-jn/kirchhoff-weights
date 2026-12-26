module

public import Damping.GlobalGraphLift
public import Damping.UniquenessNormalize

@[expose] public section

/-!
# Identifying a concrete Hilbert trajectory after a change of time

The coordinate formulas need hold only on the specified time interval.
The solution produced by the abstract lifting theorem must agree with
these formulas there because the transform is injective.
-/

noncomputable section
namespace Damping.Spectral
open Set MeasureTheory Filter

variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : H →ₗ.[ℝ] H} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω g : Y → ℝ}
  {J : Set ℝ} {P Q : ℝ → H} {p z : Y → ℝ} {m : ℝ → ℝ} {f v : ℝ → Y → ℝ}

theorem Represents.recover (hA : Represents A U ω) (hJ : J.OrdConnected)
    (hs : Local.IsSolution ν ω g m J 0 p z f v)
    (hP : ∀ t ∈ J, ⇑(U (P t)) =ᵐ[ν] f t) (hQ : ∀ t ∈ J, ⇑(U (Q t)) =ᵐ[ν] v t) :
    Evolution U ω g m J (P 0) (Q 0) P Q := by
  have hs' : Local.IsSolution ν ω g m J 0 (U (P 0)) (U (Q 0)) f v := by
    refine ⟨hs.start,hs.domain,hs.cont,?_⟩
    filter_upwards [hs.modes,hP 0 hs.start,hQ 0 hs.start] with y hy he he'
    rw [he,he',hy.initialU,hy.initialV]
    exact hy
  obtain ⟨R,S,he,hRS⟩ := hA.lift hs' hJ
  have hp : EqOn P R J := fun t ht => U.injective
    (Lp.ext ((hP t ht).trans (hRS t ht).1.symm))
  have hq : EqOn Q S J := fun t ht => U.injective
    (Lp.ext ((hQ t ht).trans (hRS t ht).2.symm))
  refine ⟨⟨rfl,rfl⟩, ⟨he.cont.1.congr hp,he.cont.2.congr hq⟩, ?_, ?_,
    ⟨f,v,hs',fun t ht => ⟨hP t ht,hQ t ht⟩⟩⟩
  · intro t ht
    rw [hq ht]
    exact (he.derivative t ht).congr_of_mem (fun _ hx => hp hx) ht
  · obtain ⟨X,V,hX,hV,hpow⟩ := he.graphs
    refine ⟨X,V,hX,hV,?_⟩
    intro t ht
    rw [hp ht,hq ht]
    exact hpow t ht

theorem Evolution.normalization {β T : ℝ} (hβ : 0 < β) (hA : Represents A U ω)
    (hs : Evolution U ω (fun y => Real.sqrt β * g y) (fun s => β + s)
      (Ico 0 T) (P 0) (Q 0) P Q) :
    let d := Real.sqrt β
    Evolution U ω g (fun s => 1 + s) (Ico 0 (d*T))
      (d⁻¹ • P 0) (β⁻¹ • Q 0) (fun t => d⁻¹ • P (t/d)) (fun t => β⁻¹ • Q (t/d)) := by
  obtain ⟨u,v,huv,hcoords⟩ := hs.modal
  have ht : MapsTo (fun t => t / Real.sqrt β) (Ico (0:ℝ) (Real.sqrt β*T)) (Ico 0 T) :=
    fun _ h => ⟨div_nonneg h.1 (Real.sqrt_nonneg _),(div_lt_iff₀' (Real.sqrt_pos.mpr hβ)).mpr h.2⟩
  have he := Local.IsSolution.normalization hβ huv hA.1 hA.2.1
  have hp (t : ℝ) (h : t ∈ Ico (0:ℝ) (Real.sqrt β*T)) :
      ⇑(U ((Real.sqrt β)⁻¹ • P (t/Real.sqrt β))) =ᵐ[ν]
        fun y => (Real.sqrt β)⁻¹ • u (t/Real.sqrt β) y := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (Real.sqrt β)⁻¹ (U (P (t/Real.sqrt β))),
      (hcoords _ (ht h)).1] with y h1 h2
    rw [h1,Pi.smul_apply,h2]
  have hq (t : ℝ) (h : t ∈ Ico (0:ℝ) (Real.sqrt β*T)) :
      ⇑(U (β⁻¹ • Q (t/Real.sqrt β))) =ᵐ[ν] fun y => β⁻¹ • v (t/Real.sqrt β) y := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul β⁻¹ (U (Q (t/Real.sqrt β))),
      (hcoords _ (ht h)).2] with y h1 h2
    rw [h1,Pi.smul_apply,h2]
  simpa only [zero_div] using hA.recover (P := fun t => (Real.sqrt β)⁻¹ • P (t/Real.sqrt β))
    (Q := fun t => β⁻¹ • Q (t/Real.sqrt β)) ordConnected_Ico he hp hq

end Damping.Spectral
