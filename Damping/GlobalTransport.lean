module

public import Damping.GlobalGraphNorm
public import Damping.GlobalMultipliers
public import Damping.GlobalFundamental
public import Damping.GluePaste

@[expose] public section

/-!
# Spectral solutions on a change of representation

On a compact forward interval the coefficient of the first solution
is fixed before solving the scalar equations. Its two real fundamental
columns propagate the data on every spectrum. Equality of scalar
measures transfers each time slice and the coefficient and graph
distance. The equations hold on one full-measure set of modes.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Spectral

variable {𝕜 H Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {μ : Measure Z}
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ}
    {ω : Y → ℝ} {ξ : Z → ℝ} {A : H →ₗ.[𝕜] H} {p q : H}
    {P Q : ℝ → H} {m γ : ℝ → ℝ} {J : Set ℝ} {T : ℝ}

private theorem domain_congr {u v f g : Y → 𝕜} (hd : Local.InDomain ν ω u v)
    (hu : u =ᵐ[ν] f) (hv : v =ᵐ[ν] g) : Local.InDomain ν ω f g := by
  refine ⟨hd.measU.congr hu, hd.measV.congr hv, hd.disp.congr ?_, hd.weighted.congr ?_⟩
  · filter_upwards [hu] with y hy
    rw [hy]
  · filter_upwards [hu,hv] with y hy hy'
    rw [hy,hy']

theorem SameMeasures.evolution_window (h : SameMeasures U ω V ξ)
    (hU : Represents A U ω) (hV : Represents A V ξ)
    (hγ : Measurable γ) (hm : ContinuousOn m (Ici 0))
    (hs : Evolution U ω (γ ∘ ω) m J p q P Q)
    (hJ : J.OrdConnected) (ht : T ∈ J) (hT : 0 ≤ T) :
    Evolution V ξ (γ ∘ ξ) m (Icc 0 T) p q P Q := by
  obtain ⟨u,v,hsol,huv⟩ := hs.modal
  have hI : Icc 0 T ⊆ J := hJ.out hsol.start ht
  have hs' := hsol.restrictTo hI (left_mem_Icc.mpr hT)
  let c (s : ℝ) := m (Local.strain ν ω (u s))
  have hc : ContinuousOn c (Icc 0 T) :=
    hs'.continuousOn_coefficient ordConnected_Icc hU.2.1 hU.1 hm
  let X (s : ℝ) (y : Z) :=
    Fundamental.position hT hc γ (ξ y) (V p y) (V q y) s
  let D (s : ℝ) (y : Z) :=
    Fundamental.velocity hT hc γ (ξ y) (V p y) (V q y) s
  have hXD (s : ℝ) (hts : s ∈ Icc 0 T) :
      ⇑(V (P s)) =ᵐ[μ] X s ∧ ⇑(V (Q s)) =ᵐ[μ] D s := by
    have h₁ := Fundamental.measurable hT hc hγ 1 0 hts
    have h₂ := Fundamental.measurable hT hc hγ 0 1 hts
    have he : ∀ᵐ y ∂ν,
        u s y = Fundamental.position hT hc γ (ω y) (U p y) (U q y) s ∧
        v s y = Fundamental.velocity hT hc γ (ω y) (U p y) (U q y) s := by
      filter_upwards [hs'.modes] with y hy
      exact hy.unique (Fundamental.modal hT hc γ (ω y) _ _) hc s hts
    obtain ⟨hP,hQ⟩ := huv s (hI hts)
    exact ⟨h.linear (x := p) (y := q) (z := P s) hU.1 hV.1 h₁.fst h₂.fst
        (hP.trans (he.mono fun _ hy => hy.1)),
      h.linear (x := p) (y := q) (z := Q s) hU.1 hV.1 h₁.snd h₂.snd
        (hQ.trans (he.mono fun _ hy => hy.2))⟩
  obtain ⟨W,Z',hw,hz,hwz⟩ := hs.graphs
  have hWV (s : ℝ) (hts : s ∈ Icc 0 T) :
      Multiplies V (fun y => ξ y ^ (2 * (3/4 : ℝ))) (P s) (W s) ∧
      Multiplies V (fun y => ξ y ^ (2 * (1/4 : ℝ))) (Q s) (Z' s) :=
    ⟨h.multiplies hU.1 hV.1 (measurable_id.pow_const (2 * (3/4 : ℝ))) (hwz s (hI hts)).1,
     h.multiplies hU.1 hV.1 (measurable_id.pow_const (2 * (1/4 : ℝ))) (hwz s (hI hts)).2⟩
  have hD (s : ℝ) (hts : s ∈ Icc 0 T) : Local.InDomain μ ξ (X s) (D s) :=
    domain_congr (hV.domain_iff.mpr ⟨⟨W s, (hWV s hts).1⟩, ⟨Z' s, (hWV s hts).2⟩⟩)
      (hXD s hts).1 (hXD s hts).2
  have hcoeff (s : ℝ) (hts : s ∈ Icc 0 T) :
      m (Local.strain μ ξ (X s)) = c s := by
    unfold c
    rw [strain_eq_integral hV.1 (hXD s hts).1, strain_eq_integral hU.1 (huv s (hI hts)).1,
      h (P s)]
  refine ⟨hs.initial, ⟨hs.cont.1.mono hI, hs.cont.2.mono hI⟩, ?_,
    ⟨W,Z',hw.mono hI,hz.mono hI,hWV⟩, ⟨X,D,⟨hs'.start,hD,?_,?_⟩,hXD⟩⟩
  · let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
    exact fun t ht => (hs.derivative t (hI ht)).mono hI
  · intro t ht
    apply (hs'.cont t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hts
    rw [graph_eq_integral hU.1 hU.2.1 (hs'.domain s hts) (hs'.domain t ht)
        (huv s (hI hts)).1 (huv s (hI hts)).2 (huv t (hI ht)).1 (huv t (hI ht)).2,
      graph_eq_integral hV.1 hV.2.1 (hD s hts) (hD t ht)
        (hXD s hts).1 (hXD s hts).2 (hXD t ht).1 (hXD t ht).2,
      h (P s - P t), h (Q s - Q t)]
  · refine Eventually.of_forall fun y => ?_
    have hmode := Fundamental.modal hT hc γ (ξ y) (V p y) (V q y)
    refine ⟨hmode.initialU,hmode.initialV,hmode.du,?_⟩
    intro t ht
    rw [hcoeff t ht]
    exact hmode.dv t ht

end Damping.Spectral
