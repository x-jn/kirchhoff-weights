module

public import Damping.GlobalIndependent
public import Damping.DichotomyIntrinsicData
public import Damping.UniquenessLimits

@[expose] public section

/-!
# Hilbert trajectories and extension across spectral representations

The solution and a putative extension can use different multiplication
models of the same operator. Their graph powers agree on the common
interval. Divergence at order 1/4 contradicts continuity at the endpoint.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Spectral Damping.Local

variable {H Y Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {μ : Measure Z}
  {ω g : Y → ℝ} {ξ : Z → ℝ} {m γ : ℝ → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {G : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ}
  {A : H →ₗ.[ℝ] H} {T : ℝ} {J : Set ℝ}
  {u v : ℝ → Y → ℝ} {U V : ℝ → H}

theorem evolution_of_coordinates (hA : Represents A F ω)
    (h : IsSolution ν ω g m J 0 (u 0) (v 0) u v)
    (hUV : ∀ t ∈ J, ∀ᵐ y ∂ν, F (U t) y = u t y ∧ F (V t) y = v t y)
    (hJ : J.OrdConnected) :
    Evolution F ω g m J (U 0) (V 0) U V := by
  have hm := h.change_initial
    (p := F (U 0)) (q := F (V 0))
    ((hUV _ h.start).mono fun _ hy => hy.1.symm)
    ((hUV _ h.start).mono fun _ hy => hy.2.symm)
  obtain ⟨P,Q,hPQ,hcoord⟩ := hA.lift (p := U 0) (q := V 0) hm hJ
  have hP : EqOn U P J := by
    intro t ht
    apply F.injective
    apply Lp.ext
    filter_upwards [hUV t ht, (hcoord t ht).1] with y hy hz
    exact hy.1.trans hz.symm
  have hQ : EqOn V Q J := by
    intro t ht
    apply F.injective
    apply Lp.ext
    filter_upwards [hUV t ht, (hcoord t ht).2] with y hy hz
    exact hy.2.trans hz.symm
  exact hPQ.congr_on (fun _ ht => hP ht) (fun _ ht => hQ ht)

variable [CompleteSpace H]

theorem OperatorBlowup.change_model (h : OperatorBlowup F ω T U V)
    (hF : Represents A F ω) (hG : Represents A G ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) :
    OperatorBlowup G ξ T U V := by
  obtain ⟨hT,⟨X,hX,hno⟩,hD⟩ := h
  refine ⟨hT,⟨X,fun t ht => (hF.multiplies_iff hG hA hnn measurable_id).mp
    (hX t ht),hno⟩,?_⟩
  intro b hb
  obtain ⟨W,R,hWR,hdiv⟩ := hD b hb
  refine ⟨W,R,?_,hdiv⟩
  intro t ht
  exact ⟨(hF.multiplies_iff hG hA hnn (measurable_id.pow_const (2 * (1 / 2 + b)))).mp
    (hWR t ht).1,
    (hF.multiplies_iff hG hA hnn (measurable_id.pow_const (2 * b))).mp (hWR t ht).2⟩

/-- The obstruction is independent of the spectral representation used
by a putative graph-class extension. -/
theorem OperatorBlowup.no_evolution {p q : H}
    (h : OperatorBlowup F ω T U V)
    (hs : Evolution F ω (γ ∘ ω) m (Ico 0 T) p q U V)
    (hF : Represents A F ω) (hG : Represents A G ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) (hg : ∀ r ≥ 0, 0 ≤ γ r)
    (hm : Damping.KirchhoffLaw m) (hJ : J.OrdConnected) (hT : T ∈ J) :
    ¬ ∃ W R, Evolution G ξ (γ ∘ ξ) m J p q W R := by
  rintro ⟨W,R,hWR⟩
  obtain ⟨_,_,hc,_⟩ := hWR.modal
  have hsub : Ico 0 T ⊆ J := Ico_subset_Icc_self.trans (hJ.out hc.start hT)
  have heq (t : ℝ) (ht : t ∈ Ico 0 T) : U t = W t ∧ V t = R t :=
    hs.independent hWR hF hG hA hnn hγ hg hm ordConnected_Ico hJ ht (hsub ht) ht.1
  have h' := h.change_model hF hG hA hnn
  obtain ⟨X,Y,hX,hY,hXY⟩ := hWR.graphs
  have hpow (t : ℝ) (ht : t ∈ Ico 0 T) :
      Multiplies G (fun y => ξ y ^ (2 * (1/2 + (1/4 : ℝ)))) (U t) (X t) ∧
      Multiplies G (fun y => ξ y ^ (2 * (1/4 : ℝ))) (V t) (Y t) := by
    rw [(heq t ht).1,(heq t ht).2, show (1 / 2 + 1 / 4 : ℝ) = 3 / 4 by norm_num]
    exact hXY t (hsub ht)
  have ht : 𝓝[Ico 0 T] T ≤ 𝓝[J] T := nhdsWithin_mono _ hsub
  have hlim := ((((hX T hT).tendsto.mono_left ht).norm.pow 2).add
    (((hY T hT).tendsto.mono_left ht).norm.pow 2))
  have : (𝓝[Ico 0 T] T).NeBot := h'.lifespan.2.1
  exact not_tendsto_atTop_of_tendsto_nhds hlim
    (h'.divergence (b := 1/4) (by norm_num)
      (fun t ht => (hpow t ht).1) (fun t ht => (hpow t ht).2))

end Damping.SpectralTail
