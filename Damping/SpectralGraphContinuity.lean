module

public import Damping.GlobalGraphSpace
public import Damping.ClustersProjection

@[expose] public section

/-!
# Graph continuity from the Hilbert space

Four continuous Hilbert space curves give the graph distance required
in the definition of a local spectral solution. Equality to a coordinate
representative is needed only separately at each time.
-/

noncomputable section
namespace Damping.Spectral
open Set Filter MeasureTheory Damping.Local
open scoped Topology

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
  {ω : Y → ℝ} {x v X V : H} {u z : Y → ℝ}

theorem domain_of_coordinates (hm : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hu : ⇑(U x) =ᵐ[ν] u) (hz : ⇑(U v) =ᵐ[ν] z)
    (hX : ⇑(U X) =ᵐ[ν] fun y => Graph.factor (3/4) (ω y) (u y))
    (hV : ⇑(U V) =ᵐ[ν] fun y => Graph.factor (1/4) (ω y) (z y)) :
    InDomain ν ω u z :=
  (inDomain_iff_powers hm hω).mpr
    ⟨MemLp.ae_eq hu (Lp.memLp _), MemLp.ae_eq hz (Lp.memLp _),
      MemLp.ae_eq hX (Lp.memLp _), MemLp.ae_eq hV (Lp.memLp _)⟩

private theorem graph_size_nonneg {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    0 ≤ Graph.size r a b :=
  (sq_nonneg _).trans (Graph.below hr a b).1

theorem graph_bound_coordinates (hω : ∀ y, 0 ≤ ω y)
    (hu : ⇑(U x) =ᵐ[ν] u) (hz : ⇑(U v) =ᵐ[ν] z)
    (hX : ⇑(U X) =ᵐ[ν] fun y => Graph.factor (3/4) (ω y) (u y))
    (hV : ⇑(U V) =ᵐ[ν] fun y => Graph.factor (1/4) (ω y) (z y)) :
    (∫ y, Graph.size (ω y) (u y) (z y) ∂ν) ≤
      2 * (‖x‖^2 + ‖v‖^2 + ‖X‖^2 + ‖V‖^2) := by
  have hi (w : H) : Integrable (fun y => (U w y)^2) ν := (Lp.memLp _).integrable_sq
  have he (w : H) : ‖w‖ ^ 2 = ∫ y, (U w y)^2 ∂ν := by
    rw [← U.norm_map w, Clusters.sq_norm_l2]
  have hi1 : Integrable (fun y => (U x y)^2 + (U v y)^2) ν := (hi x).add (hi v)
  have hi2 : Integrable (fun y => (U x y)^2 + (U v y)^2 + (U X y)^2) ν := hi1.add (hi X)
  have hi3 : Integrable (fun y => (U x y)^2 + (U v y)^2 + (U X y)^2 + (U V y)^2) ν :=
    hi2.add (hi V)
  rw [he x, he v, he X, he V, ← integral_add (hi x) (hi v),
    ← integral_add hi1 (hi X), ← integral_add hi2 (hi V), ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
    graph_size_nonneg (hω y) _ _) (hi3.const_mul 2) ?_
  filter_upwards [hu,hz,hX,hV] with y hy hy' hyX hyV
  simp only [hy, hy', hyX, hyV]
  simpa only [Real.norm_eq_abs, sq_abs] using Graph.size_le (hω y) (u y) (z y)

private theorem coe_difference {x' : H} {u' : Y → ℝ}
    (h : ⇑(U x) =ᵐ[ν] u) (h' : ⇑(U x') =ᵐ[ν] u') :
    ⇑(U (x-x')) =ᵐ[ν] fun y => u y - u' y := by
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (h.sub h')

private theorem factor_difference {X' : H} {u' : Y → ℝ} {q : ℝ}
    (h : ⇑(U X) =ᵐ[ν] fun y => Graph.factor q (ω y) (u y))
    (h' : ⇑(U X') =ᵐ[ν] fun y => Graph.factor q (ω y) (u' y)) :
    ⇑(U (X-X')) =ᵐ[ν] fun y => Graph.factor q (ω y) (u y - u' y) := by
  simpa only [Graph.factor, smul_sub] using coe_difference h h'

theorem graph_tendsto_of_coordinates {J : Set ℝ} {P Q L M : ℝ → H}
    {p v : ℝ → Y → ℝ} (hω : ∀ y, 0 ≤ ω y)
    (hP : ContinuousOn P J) (hQ : ContinuousOn Q J)
    (hL : ContinuousOn L J) (hM : ContinuousOn M J)
    (hp : ∀ t ∈ J, ⇑(U (P t)) =ᵐ[ν] p t) (hv : ∀ t ∈ J, ⇑(U (Q t)) =ᵐ[ν] v t)
    (hl : ∀ t ∈ J, ⇑(U (L t)) =ᵐ[ν] fun y => Graph.factor (3/4) (ω y) (p t y))
    (hm : ∀ t ∈ J, ⇑(U (M t)) =ᵐ[ν] fun y => Graph.factor (1/4) (ω y) (v t y))
    (t : ℝ) (ht : t ∈ J) :
    Tendsto (fun s => ∫ y, ‖p s y - p t y‖ ^ 2 +
        density (ω y) (p s y - p t y) (v s y - v t y) ∂ν) (𝓝[J] t) (𝓝 0) := by
  have term {F : ℝ → H} (hF : ContinuousOn F J) :
      Tendsto (fun s => ‖F s - F t‖^2) (𝓝[J] t) (𝓝 0) := by
    simpa using (((hF t ht).tendsto.sub_const (F t)).norm.pow 2)
  have hbound := ((((term hP).add (term hQ)).add (term hL)).add (term hM)).const_mul (2 : ℝ)
  simp only [add_zero, mul_zero] at hbound
  refine squeeze_zero' (Eventually.of_forall fun s => integral_nonneg
    fun y => graph_size_nonneg (hω y) _ _) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact graph_bound_coordinates hω (coe_difference (hp s hs) (hp t ht))
    (coe_difference (hv s hs) (hv t ht)) (factor_difference (hl s hs) (hl t ht))
    (factor_difference (hm s hs) (hm t ht))

end Damping.Spectral
