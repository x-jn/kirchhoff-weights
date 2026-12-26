module

public import Unified.JoinOperator
public import Weights.BoundaryRegularModelDomainGevrey
public import Weights.DomainHalfApplications
public import Weights.DomainManifoldStrong

@[expose] public section

/-!
# Euclidean open sets with the Dirichlet and variational Neumann forms

The relative density is obtained inside an interior ball. Boundedness and
boundary regularity enter only when extending the same representatives
to the closure and identifying their classical boundary conditions.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains

open Damping Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω S : Set (Space d)} {γ φ : ℝ → ℝ} {δ σ ε : ℝ}

/-- Spectral coordinates, the dissipation law and the spatial
representatives all use the same time interval and the same curves.
Here L is the half-power of P and D is the damping image of Q. -/
def EuclideanCommonOutcome (ho : IsOpen Ω) (b : Boundary) (γ φ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ (T : ℝ) (P Q L D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
    Spectral.CommonOutcome (laplacian_selfAdjoint ho b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b)) γ φ ε T P Q L D ∧
    (∀ t ∈ Ico 0 T, (∫ x in Ω, gradSquare (fun z => F (t,z)) x) = ‖L t‖ ^ 2) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
    PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
    (Bornology.IsBounded Ω → SmoothBoundary Ω →
      ClassicalKirchhoff Ω b (Ico 0 T) P Q Z D F V A W)

theorem EuclideanCommonOutcome.outcome {ho : IsOpen Ω} {b : Boundary}
    (h : EuclideanCommonOutcome ho b γ φ ε) : EuclideanOutcome ho b γ φ ε := by
  obtain ⟨T,P,Q,_,D,Z,F,V,A,W,hc,_,h'⟩ := h
  exact ⟨T,P,Q,D,Z,F,V,A,W,hc.intrinsic,h'⟩

theorem EuclideanCommonOutcome.criterion_lt_top {ho : IsOpen Ω} {b : Boundary}
    (h : EuclideanCommonOutcome ho b γ φ ε) (hγ : RegularDamping γ) (hφ : Weight φ) :
    Waits.criterion γ φ < ⊤ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc,_⟩ := h
  exact hc.criterion_lt_top hγ hφ

/-- Choose a single spectral solution first. Its graph tower provides
the smooth representatives and its strain is the gradient integral. -/
theorem euclidean_common_example {b : Boundary} (ho : IsOpen Ω) (hγ : RegularDamping γ)
    (hop : Spectral.OperatorExample (laplacian_selfAdjoint ho b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b)) γ φ ε) :
    EuclideanCommonOutcome ho b γ φ ε := by
  obtain ⟨T,P,Q,L,D,hc⟩ := hop.common hγ
  obtain ⟨_,_,_,_,he,_⟩ := hc.model
  obtain ⟨X,Z,rfl,hg,hs,hv,ha,heq⟩ :=
    he.physical_graph (D := D) (fun _ ht => (hc.multipliers he.representation ht).2)
  obtain ⟨F,V,A,W,h,hclose⟩ :=
    kirchhoff_open_or_closure ho (convex_Ico 0 T) (uniqueDiffOn_Ico 0 T) hg hs hv ha heq
  refine ⟨T,X 0,Q,L,D,Z,F,V,A,W,hc,?_,hv,ha,h,hclose⟩
  intro t ht
  exact (gradient_integral_half ho (hg 0 t ht) (hc.strain t ht)
    (h.2.2.2.2 t ht).1 (smooth_slice h.1 ht)).2

/-- The sharp criterion in the class with an explicit spectral witness. -/
theorem euclidean_common_iff (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hε : 0 < ε) :
    EuclideanCommonOutcome ho b γ φ ε ↔ Waits.criterion γ φ < ⊤ :=
  ⟨fun h => h.criterion_lt_top hγ hφ, fun hfin => euclidean_common_example ho hγ
    (Spectral.operator_blowup (laplacian_selfAdjoint ho b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b))
      (laplacian_relativelyDense hd ho hne b) hγ hφ hfin ε hε)⟩

/-- The solution, its initial high-frequency moments, the full left limits
and the absence of a strong trace all concern the same two initial vectors. -/
theorem euclidean_blowup (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (hε : 0 < ε) : EuclideanOutcome ho b γ φ ε :=
  ((euclidean_common_iff hd ho hne b hγ hφ hε).mpr hfin).outcome

/-- The undamped criterion, with energy conservation and zero loss. -/
theorem euclidean_common_zero_iff (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) (hφ : IsWeight φ) :
    EuclideanCommonOutcome ho b (fun _ => 0) φ 0 ↔ FiniteWeight φ := by
  constructor
  · intro h
    have hi := h.criterion_lt_top Threshold.zero_regular (Threshold.weight_iff.mpr hφ)
    simpa only [Threshold.profile_zero] using
      (Threshold.finite_iff Threshold.zero_regular hφ).mp hi
  intro hfin
  exact euclidean_common_example ho Threshold.zero_regular
    ((Spectral.operator_undamped (laplacian_selfAdjoint ho b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b))
      (laplacian_relativelyDense hd ho hne b) hφ).mpr hfin)

/-- For zero friction the energy loss is exactly zero. -/
theorem euclidean_blowup_zero (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) (hφ : IsWeight φ) (hfin : FiniteWeight φ) :
    EuclideanOutcome ho b (fun _ => 0) φ 0 :=
  ((euclidean_common_zero_iff hd ho hne b hφ).mpr hfin).outcome

/-- The common spectral witness in the fractional damping case. -/
theorem euclidean_common_power (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hε : 0 < ε) :
    EuclideanCommonOutcome ho b (Powers.power δ σ)
      (LogWeights.weight (effectiveExponent δ σ)) ε := by
  obtain ⟨hγ,hφ,hfin⟩ := power_log_parameters hδ hσ hlt
  have hi := (Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mp hfin
  exact (euclidean_common_iff hd ho hne b hγ hφ hε).mpr hi

/-- The quantifiers over Gevrey orders and radii occur inside the
conclusion about the single pair. The bound improves to one at δ = 0. -/
theorem euclidean_power_blowup (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hε : 0 < ε) :
    EuclideanGevreyOutcome ho b (Powers.power δ σ)
      (LogWeights.weight (effectiveExponent δ σ)) ε
      (if δ = 0 then 1 else 1 / (1 - 2 * σ)) := by
  obtain ⟨T,P,Q,D,Z,F,V,A,W,h,h'⟩ :=
    (euclidean_common_power hd ho hne b hδ hσ hlt hε).outcome
  exact ⟨T,P,Q,D,Z,F,V,A,W,h,h.power_gevrey hlt,h'⟩

/-- One spectral witness yielding all undamped Gevrey orders. -/
theorem euclidean_common_gevrey_zero (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) :
    EuclideanCommonOutcome ho b (fun _ => 0) (LogWeights.weight 0) 0 := by
  obtain ⟨_,hw,hf⟩ := power_log_parameters (δ := 0) (σ := 0) le_rfl le_rfl (by norm_num)
  have hz : Powers.power 0 0 = fun _ => 0 := funext (Powers.power_zero 0)
  rw [effectiveExponent_zero] at hw hf
  rw [hz,Threshold.converges_iff_profile,Threshold.profile_zero] at hf
  exact (euclidean_common_zero_iff hd ho hne b (Threshold.weight_iff.mp hw)).mpr hf

/-- The undamped Gevrey assertion with no positive loss tolerance. -/
theorem euclidean_gevrey_zero (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) :
    EuclideanGevreyOutcome ho b (fun _ => 0) (LogWeights.weight 0) 0 1 :=
  (euclidean_common_gevrey_zero hd ho hne b).outcome.gevrey_undamped

/-- Constant damping preserves the finite side for every Dini weight.
The extra term on a dyadic grid is a geometric series. -/
theorem euclidean_common_friction_iff (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) (hδ : 0 ≤ δ) (hφ : IsWeight φ) (hε : 0 < ε) :
    EuclideanCommonOutcome ho b (fun _ => δ) φ ε ↔ FiniteWeight φ := by
  have hc : RegularDamping (fun _ => δ) := by
    refine ⟨fun _ _ _ _ _ => le_rfl,fun _ _ => hδ,0,zero_lt_one,?_⟩
    intro x hx y hy h
    simp
  have ha : (1 : ℝ) < 2 := by norm_num
  have hg : Summable (fun j : ℕ => δ / (1 * 2^j)) := by
    simpa only [one_mul,inv_pow,div_eq_mul_inv] using
      (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
        (show (2 : ℝ)⁻¹ < 1 by norm_num)).mul_left δ
  rw [euclidean_common_iff hd ho hne b hc (Threshold.weight_iff.mpr hφ) hε]
  refine (Threshold.sampling_iff hc hφ le_rfl ha).trans ?_
  rw [finiteWeight_iff_sampling hφ le_rfl ha]
  change _ ↔ Summable (fun j : ℕ => φ (1 * 2^j) / (1 * 2^j))
  constructor
  · intro hp
    have hs : Summable (fun j : ℕ => (φ (1 * 2^j) + δ) / (1 * 2^j)) := by
      simpa only [← mul_div_assoc,inv_mul_cancel_left₀ (show 1 + δ ≠ 0 by positivity)]
        using hp.mul_left (1 + δ)⁻¹
    simpa only [← sub_div,add_sub_cancel_right] using hs.sub hg
  intro hp
  simpa only [← add_div,mul_div_assoc] using (hp.add hg).mul_left (1 + δ)

theorem euclidean_friction (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) (hδ : 0 ≤ δ) (hφ : IsWeight φ) (hfin : FiniteWeight φ)
    (hε : 0 < ε) :
    EuclideanOutcome ho b (fun _ => δ) φ ε :=
  ((euclidean_common_friction_iff hd ho hne b hδ hφ hε).mpr hfin).outcome

/-- A constant spectral symbol acts on the physical velocity at every
point, including boundary points of the smooth representatives. -/
theorem PointwiseKirchhoff.friction {b : Boundary} {T : ℝ}
    {P Q Z D : ℝ → H Ω} {F V A W : ℝ × Space d → ℝ}
    (h : PointwiseKirchhoff Ω S (Ico 0 T) P Q Z D F V A W)
    (ho : IsOpen Ω)
    (hi : IntrinsicOutcome (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      (fun _ => δ) φ ε T P Q D)
    (hs : Ω ⊆ S) (hc : S ⊆ closure Ω) {t : ℝ} (ht : t ∈ Ico 0 T)
    {x : Space d} (hx : x ∈ S) :
    W (t,x) = δ * V (t,x) := by
  obtain ⟨_,hv,_,hw,_,_⟩ := h.2.2.2.2 t ht
  have hd : D t = δ • Q t := by
    obtain ⟨_,_,_,U,hU⟩ := Spectral.representation_grid (laplacian_selfAdjoint ho b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b))
    have hm := (hi.2.2.2.2.2.2.2.1 t ht).multiplies hU
    apply hm.unique
    unfold Spectral.Multiplies
    rw [map_smul]
    exact Lp.coeFn_smul δ (U (Q t))
  rw [hd] at hw
  have he : (fun y => W (t,y)) =ᵐ[μ Ω] (fun y => δ * V (t,y)) := by
    filter_upwards [hw,Lp.coeFn_smul δ (Q t),hv] with y hw' hv' he'
    rw [hw',hv',Pi.smul_apply,smul_eq_mul,he']
  have hwc := (smooth_slice h.2.2.2.1 ht).continuousOn
  have hvc : ContinuousOn (fun y => δ * V (t,y)) S :=
    continuousOn_const.mul (smooth_slice h.2.1 ht).continuousOn
  have hwv := Measure.eqOn_open_of_ae_eq he ho (hwc.mono hs) (hvc.mono hs)
  exact hwv.of_subset_closure hwc hvc hs hc hx

/-- A vanishing spectral symbol removes the damping term at every
interior point and throughout the closure whenever the fields extend. -/
theorem PointwiseKirchhoff.undamped {b : Boundary} {T : ℝ}
    {P Q Z D : ℝ → H Ω} {F V A W : ℝ × Space d → ℝ}
    (h : PointwiseKirchhoff Ω S (Ico 0 T) P Q Z D F V A W)
    (ho : IsOpen Ω)
    (hi : IntrinsicOutcome (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      (fun _ => 0) φ ε T P Q D)
    (hs : Ω ⊆ S) (hc : S ⊆ closure Ω) {t : ℝ} (ht : t ∈ Ico 0 T)
    {x : Space d} (hx : x ∈ S) :
    W (t,x) = 0 ∧ A (t,x) + (1 + ∫ y in Ω, gradSquare (fun z => F (t,z)) y) *
      negLapWithin S (fun z => F (t,z)) x = 0 := by
  have hz := h.friction ho hi hs hc ht hx
  rw [zero_mul] at hz
  have hp := ((h.2.2.2.2 t ht).2.2.2.2.2 x hx).2.2
  rw [hz,mul_zero,add_zero] at hp
  exact ⟨hz,hp⟩

/-- The physical strain is the squared norm of the actual half-power
curve, and this curve is part of the energy pair without a limit. -/
theorem PointwiseKirchhoff.strain_curve {b : Boundary} {T : ℝ}
    {P Q Z D : ℝ → H Ω} {F V A W : ℝ × Space d → ℝ}
    (h : PointwiseKirchhoff Ω S (Ico 0 T) P Q Z D F V A W)
    (ho : IsOpen Ω)
    (hi : IntrinsicOutcome (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      γ φ ε T P Q D)
    (hs : Ω ⊆ S) :
    ∃ X : ℝ → H Ω, ContDiffOn ℝ ∞ X (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T,
        HasSpectralPower (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
          (1/2) (P t) (X t) ∧
        (∫ x in Ω, gradSquare (fun z => F (t,z)) x) = ‖X t‖ ^ 2) ∧
      ∀ x y v, ¬ Tendsto (fun t => ((P t,X t),Q t)) (𝓝[<] T) (𝓝 ((x,y),v)) := by
  obtain ⟨X,hX,hv,hlim⟩ := hi.no_graph_trace
  obtain ⟨Y,_,hg⟩ := hi.2.2.2.2.1.2 1 zero_le_one
  refine ⟨X,hX,?_,hlim⟩
  intro t ht
  have hgraph := (hasSpectralPower_one _ _ _ _).mp (hg t ht)
  exact ⟨hv t ht,(gradient_integral_half ho hgraph (hv t ht)
    (h.2.2.2.2 t ht).1 ((smooth_slice h.1 ht).mono hs)).2⟩


/-- The ordinary negative Laplacian of the smooth field represents the
graph value in L². In particular the pointwise equation holds there too. -/
theorem PointwiseKirchhoff.strong {b : Boundary} {T : ℝ}
    {P Q Z D : ℝ → H Ω} {F V A W : ℝ × Space d → ℝ}
    (h : PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W)
    (ho : IsOpen Ω)
    (hs : SmoothSpectralCurve (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      (Ico 0 T) P) :
    ∃ Y : ℝ → H Ω, ContDiffOn ℝ ∞ Y (Ico 0 T) ∧ ∀ t ∈ Ico 0 T,
      (P t,Y t) ∈ (laplacian Ω b).graph ∧
      negLap (fun z => F (t,z)) =ᵐ[μ Ω] Y t ∧
      Z t + (2:ℝ) • D t + (1 + ⟪Y t,P t⟫) • Y t = 0 := by
  obtain ⟨X,rfl,hX⟩ := hs.graph_tower
  obtain ⟨G,hG,hg,_⟩ := smooth_interior ho X hX.1 hX.2
  refine ⟨X 1,hX.2 1,fun t ht => ?_⟩
  obtain ⟨hf,_,hz,hd,_,_⟩ := h.2.2.2.2 t ht
  have hF := smooth_slice h.1 ht
  have hy : (X 0 t,X 1 t) ∈ (laplacian Ω b).graph := hX.1 0 t ht
  have hl : negLap (fun z => F (t,z)) =ᵐ[μ Ω] X 1 t := by
    refine EventuallyEq.trans ?_ (hg 1 t ht)
    filter_upwards [ae_restrict_mem ho.measurableSet] with p hp
    exact pointwise_laplacian ho hy hf (hg 1 t ht) hF (smooth_slice (hG 1) ht).continuousOn hp
  refine ⟨hy,hl,?_⟩
  have he := (gradient_integral ho hy hf hF).2
  let c := 1 + ⟪X 1 t,X 0 t⟫
  apply Lp.ext
  filter_upwards [ae_restrict_mem ho.measurableSet,hz,hd,hl,
    Lp.coeFn_add (Z t + (2:ℝ) • D t) (c • X 1 t),Lp.coeFn_add (Z t) ((2:ℝ) • D t),
    Lp.coeFn_smul (2:ℝ) (D t),Lp.coeFn_smul c (X 1 t),Lp.coeFn_zero ℝ 2 (μ Ω)]
    with p hp h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have heq := h.interior ho Subset.rfl ht hp
  rw [he] at heq
  change (Z t + (2:ℝ) • D t + c • X 1 t : H Ω) p = (0 : H Ω) p
  rw [h₄,h₈,Pi.add_apply,h₅,h₇,Pi.add_apply,h₆,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,← h₁,← h₂,← h₃]
  exact heq

/-- The boundary values are limits from the interior. The assertion
holds for all four fields, including the damping image. -/
theorem ClassicalKirchhoff.boundary_limits {b : Boundary} {J : Set ℝ}
    {P Q Z D : ℝ → H Ω} {F V A W : ℝ × Space d → ℝ}
    (h : ClassicalKirchhoff Ω b J P Q Z D F V A W)
    (ho : IsOpen Ω) (hs : SmoothBoundary Ω)
    {t : ℝ} (ht : t ∈ J) {x : Space d} (hx : x ∈ frontier Ω) :
    (∃ n, IsInwardUnitNormal Ω x n) ∧
      ∀ G ∈ ({F,V,A,W} : Set (ℝ × Space d → ℝ)),
        (b = .dirichlet → G (t,x) = 0 ∧ Tendsto (fun y => G (t,y)) (𝓝[Ω] x) (𝓝 0)) ∧
        (b = .neumann → ∀ n, IsInwardUnitNormal Ω x n →
          fderivWithin ℝ (fun y => G (t,y)) (closure Ω) x n = 0 ∧
          Tendsto (fun z => fderiv ℝ (fun y => G (t,y)) z n) (𝓝[Ω] x) (𝓝 0)) := by
  refine ⟨hs.exists_unitNormal hx,?_⟩
  intro G hG
  have hg : ContDiffOn ℝ ∞ (fun y => G (t,y)) (closure Ω) ∧
      ClassicalBoundary Ω b (fun y => G (t,y)) := by
    obtain ⟨hf,hv,ha,hw⟩ := h.2 t ht
    simp only [mem_insert_iff,mem_singleton_iff] at hG
    rcases hG with rfl | rfl | rfl | rfl
    · exact ⟨smooth_slice h.1.1 ht,hf⟩
    · exact ⟨smooth_slice h.1.2.1 ht,hv⟩
    · exact ⟨smooth_slice h.1.2.2.1 ht,ha⟩
    · exact ⟨smooth_slice h.1.2.2.2.1 ht,hw⟩
  constructor
  · rintro rfl
    exact ⟨hg.2 x hx,hg.2.dirichlet_limit hg.1.continuousOn hx⟩
  · rintro rfl n hn
    exact ⟨hg.2 x hx n hn,hg.2.neumann_limit ho hs hg.1 hx hn⟩

end Kirchhoff.Weights.Domains
