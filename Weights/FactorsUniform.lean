module

public import Weights.FactorsPreparation

@[expose] public section

/-!
# Preparation rate before the choice of K

The lower rate at the distinguished hyperbolic marks must be fixed
before narrowing the passive bands. Other hyperbolic marks only need
a lower rate after the width is chosen.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.MarkTemplates
open Set Filter Topology Function

variable {a f g lo hi β E : ℝ} {y : Key → Pair} {T : Key → ℝ} {V : Set Key}
  {P : CutAssembly.System a f g β E y T}

private theorem trace_margin (B : CutBox P V lo hi)
    (ha : 0 < a) (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hpos : ∀ k ∈ V, 0 < T k) (r : Fin 4) (d : Bool) (ρ : ℝ) (k : Fin 4)
    (hh : ∀ z : Profile.Quad, (∀ i, z i ∈ Icc lo hi) →
      2 < markTrace a β y T d (Profile.template a f g r z) (ρ * z k)) :
    ∀ᶠ μ : ℝ in 𝓝 0, ∀ z : Profile.Quad, (∀ i, z i ∈ Icc lo hi) →
      Real.exp (4*μ) + 1 + μ < markTrace a β y T d (Profile.template a f g r z) (ρ * z k) := by
  let C : Set Profile.Quad := Set.Icc (fun _ => lo) (fun _ => hi)
  have hc : IsCompact C := isCompact_Icc
  have h0 : (fun _ => 1) ∈ C := ⟨fun _ => B.lower.le, fun _ => B.upper.le⟩
  let e := Profile.template a f g r
  have he : Continuous e := Profile.continuous_template a f g r
  have hv : MapsTo (key a d ∘ e) C V := fun z hz =>
    (B.inside z (fun i => ⟨hz.1 i,hz.2 i⟩) r).2 d
  have hc' : Continuous (uncurry (fun z : C =>
      profile β (endpoint d (e z.val)) (y (key a d (e z.val))))) := by
    refine continuous_profile β ((continuous_endpoint d).comp (he.comp continuous_subtypeVal)) ?_
    exact continuousOn_iff_continuous_domRestrict.mp
      (hy.comp ((continuous_key a d).comp he).continuousOn hv)
  have ht : Continuous (fun z : C => duration a T d (e z.val)) := by
    have hV : MapsTo (key a d) (e '' C) V := by
      rintro _ ⟨z,hz,rfl⟩
      exact hv hz
    exact continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_duration a hT hV).comp he.continuousOn (mapsTo_image _ _))
  have ht' (z : C) : 0 < duration a T d (e z.val) := duration_pos ha hpos (hv z.property)
  let F := fun z : Profile.Quad => markTrace a β y T d (e z) (ρ * z k)
  have hf : ContinuousOn F C := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_trace hc' ht ht'
      (continuous_const.mul ((continuous_apply k).comp continuous_subtypeVal))).abs
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ⟨_,h0⟩ hf
  have hlt : Real.exp (4*0) + 1 + 0 < F x := by
    norm_num
    exact hh x (fun i => ⟨hx.1 i,hx.2 i⟩)
  have hcont : Continuous (fun μ : ℝ => Real.exp (4*μ) + 1 + μ) := by fun_prop
  filter_upwards [(hcont.tendsto 0).eventually (Iio_mem_nhds hlt)] with μ hμ z hz
  have hz' : z ∈ C := ⟨fun i => (hz i).1,fun i => (hz i).2⟩
  exact lt_of_lt_of_le hμ (hmin hz')

theorem CutBox.uniform_margin (B : CutBox P V lo hi)
    (ha : 0 < a) (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hpos : ∀ k ∈ V, 0 < T k) :
    ∀ᶠ μ : ℝ in 𝓝 0, ∀ (p : ℕ) [NeZero p] (K : ℕ) (z : Param p),
      Chosen (piecesOf P) a f g lo hi K z → ∀ i m, preparationMark i m →
        Real.exp (4*μ) + 1 + μ < |Elliptic.tr ((itinerary P (factors z)).U i m)| := by
  have hm := trace_margin B ha hy hT hpos
  filter_upwards [hm 0 false (a*f) 2 (fun z hz => (B.traces z hz).newF),
    hm 0 true f 0 (fun z hz => (B.traces z hz).oldF),
    hm 2 false (a*g) 3 (fun z hz => (B.traces z hz).newG),
    hm 2 true g 1 (fun z hz => (B.traces z hz).oldG),
    hm 0 false (a*g) 3 (fun z hz => (B.traces z hz).left)]
    with μ hnF hoF hnG hoG hl p hp K z H i m h
  have hq := quad_mem (b := factors z) (fun i => Ioo_subset_Icc_self (H.box_mem i))
  have hn (j : ℕ) (d : Letter) := Profile.localFreq_next ha f g (factors z) (4*j) d
  have ho (j : ℕ) (d : Letter) := Profile.localFreq_now ha f g (factors z) (4*j) d
  have hn' (j : ℕ) (d : Letter) := Profile.localFreq_next ha f g (factors z) (4*j+2) d
  have ho' (j : ℕ) (d : Letter) := Profile.localFreq_now ha f g (factors z) (4*j+2) d
  simp only [show ∀ j, 4*j/4 = (j : ℕ) by intro j; omega,
    show ∀ j, (4*j+2)/4 = (j : ℕ) by intro j; omega] at hn ho hn' ho'
  rcases h with rfl | ⟨hi,h⟩
  · rcases i with ⟨j,d⟩
    cases d
    · apply lt_of_lt_of_eq _ (trace_zero H _ j true).symm
      rw [ho]
      exact hoF _ (hq j)
    · apply lt_of_lt_of_eq _ (trace_two H _ j true).symm
      rw [ho']
      exact hoG _ (hq j)
  · rcases i with ⟨_|j,d⟩
    · exact (lt_irrefl 0 hi).elim
    have he : 4*(j+1,d).1-4 = 4*j := by dsimp; omega
    cases d
    · have hh : m = 4*j := h.elim
        (fun ht => ht.trans (by simp [introEdge]; omega)) (fun ht => ht.trans he)
      rw [hh]
      apply lt_of_lt_of_eq _ (trace_zero H _ j false).symm
      rw [hn]
      exact hnF _ (hq j)
    · rcases h with ht|ht
      · rw [ht,show introEdge (j+1,.G) = 4*j+2 by simp [introEdge]; omega]
        apply lt_of_lt_of_eq _ (trace_two H _ j false).symm
        rw [hn']
        exact hnG _ (hq j)
      · rw [ht,he]
        apply lt_of_lt_of_eq _ (trace_zero H _ j false).symm
        rw [hn]
        exact hl _ (hq j)

end Kirchhoff.Weights.Coupled
