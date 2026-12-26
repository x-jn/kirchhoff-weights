module

public import Kirchhoff.Cascade.MarkedFrames
public import Kirchhoff.Cascade.GeometricTail

@[expose] public section

/-!
# Uniform spectral and angular margins before frequency selection

A positive trace margin on a compact family gives both a lower bound on
the expanding modulus and a lower bound on the angle between the unit
eigenvectors. The argument uses no continuity of the chosen signs of the
eigenvectors. One exponent, and then a strictly smaller weight, work for
all the points of all the parameter sets.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkedFrames

open Filter Set Directions Module
open scoped Topology

local instance : Fact (finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩

variable {U : PairOp}

/-- Project onto the expanding axis by subtracting the contracting
multiplier. Applying the result to a unit normal to the contracting
axis relates the eigenvalue separation to the determinant of the frame. -/
private theorem separation_le {A : Op} {u s : Plane} {r b : ℝ}
    (hu : ‖u‖ = 1) (hs : ‖s‖ = 1) (he : A u = b • u) (hf : A s = r • s)
    (hw : wedge u s ≠ 0) :
    |b-r| ≤ (‖A‖ + |r|) * |wedge u s| := by
  let x := J s
  let p := (frame u s hw).symm x
  have hx : ‖x‖ = 1 := (J.norm_map s).trans hs
  have hp : frame u s hw p = x := (frame u s hw).apply_symm_apply x
  have hw' : |p.1| * |wedge u s| = 1 := by
    have heq : p.1 * wedge u s = wedge x s := by
      rw [← hp]
      exact (wedge_synth_left u s p).symm
    rw [← abs_mul, heq, wedge, show x = orient.rightAngleRotation s from rfl,
      orient.areaForm_rightAngleRotation_left, abs_neg, real_inner_self_eq_norm_sq, hs]
    norm_num

  have hA : A x - r • x = ((b-r)*p.1) • u := by
    rw [← hp, frame_apply, map_add, map_smul, map_smul, he, hf]
    module
  have hn : |b-r| * |p.1| ≤ ‖A‖ + |r| := by
    have h := (norm_sub_le (A x) (r • x)).trans
      (add_le_add (A.le_opNorm x) le_rfl)
    rwa [hA, norm_smul, norm_smul, hx, hu, mul_one, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at h
  calc
    _ = (|b-r| * |p.1|) * |wedge u s| := by rw [mul_assoc, hw', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (abs_nonneg _)

/-- The trace margin controls the gap even without a choice of an
oriented eigenbasis that varies continuously. -/
theorem Block.trace_margin (h : Block U) :
    |Hyperbolic.tr U| - 2 ≤ |(axes U).b| - 1 ∧
    |Hyperbolic.tr U| - 2 ≤ (‖ofPairOp U‖ + 1) * |wedge (axes U).u (axes U).s| := by
  obtain ⟨hb, ht, hu, hs, he, hf⟩ := h.fits
  rw [trace_pair] at ht
  have hi : |(axes U).b⁻¹| ≤ 1 := by
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ hb.le
  have h1 : |Hyperbolic.tr U| - 2 ≤ |(axes U).b| - 1 := by
    rw [← ht]
    linarith [abs_add_le (axes U).b (axes U).b⁻¹]
  refine ⟨h1, h1.trans ?_⟩
  calc
    _ ≤ |(axes U).b - (axes U).b⁻¹| := by
      linarith [abs_sub_abs_le_abs_sub (axes U).b (axes U).b⁻¹]
    _ ≤ _ := (separation_le hu hs he hf (axes U).independent).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hi) (abs_nonneg _))


/-- Both geometric quantities are bounded below with a common positive
number for a compact family of blocks. -/
theorem compact_block {X : Type*} [TopologicalSpace X] {K : Set X} {T : X → PairOp}
    (hK : IsCompact K) (hc : ContinuousOn T K) (hB : ∀ x ∈ K, Block (T x)) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ x ∈ K, Real.exp μ ≤ |(axes (T x)).b| ∧
      μ ≤ |wedge (axes (T x)).u (axes (T x)).s| := by
  rcases K.eq_empty_or_nonempty with he | hne
  · subst K
    simp
  have ht : ContinuousOn (fun x => |Hyperbolic.tr (T x)|) K :=
    ((hc.clm_apply (continuousOn_const (c := Hyperbolic.e₁))).fst.add
      (hc.clm_apply (continuousOn_const (c := Hyperbolic.e₂))).snd).abs
  have hn : ContinuousOn (fun x => ‖ofPairOp (T x)‖) K :=
    (ofPairOp.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn hc).norm
  obtain ⟨x₀,hx₀,hmin⟩ := hK.exists_isMinOn hne ht
  obtain ⟨x₁,_,hmax⟩ := hK.exists_isMaxOn hne hn
  let M := ‖ofPairOp (T x₁)‖ + 1
  let R := |Hyperbolic.tr (T x₀)| - 2
  have hR : 0 < R := sub_pos.mpr (hB x₀ hx₀).2
  have h₁ : ∀ᶠ μ : ℝ in 𝓝 0, Real.exp μ < R + 1 :=
    (Real.continuous_exp.tendsto 0).eventually_lt_const (by rw [Real.exp_zero]; linarith)
  have h₂ : ∀ᶠ μ : ℝ in 𝓝 0, μ * M < R :=
    ((continuous_id.mul continuous_const).tendsto 0).eventually_lt_const
      (by simpa using hR)
  filter_upwards [(h₁.and h₂).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with μ hμ hμpos x hx
  have hμ' : 0 < μ := hμpos
  have hR' : R ≤ |Hyperbolic.tr (T x)| - 2 := sub_le_sub (hmin hx) le_rfl
  obtain ⟨hgap,hw⟩ := (hB x hx).trace_margin
  constructor
  · linarith [hμ.1]
  · have hM : ‖ofPairOp (T x)‖ + 1 ≤ M := add_le_add (hmax hx) le_rfl
    apply le_of_mul_le_mul_right _ (show 0 < ‖ofPairOp (T x)‖ + 1 by positivity)
    rw [mul_comm |wedge _ _|]
    exact (mul_le_mul_of_nonneg_left hM hμ'.le).trans (hμ.2.le.trans (hR'.trans hw))

/-- A single pair of margins valid throughout a compact parameter set
and for all modes of the marked section. -/
theorem compact_margin {X I : Type*} [TopologicalSpace X] [Fintype I]
    {K : Set X} {T : X → I → PairOp}
    (hK : IsCompact K) (hc : ∀ i, ContinuousOn (fun x => T x i) K)
    (hB : ∀ x ∈ K, ∀ i, Block (T x i)) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ x ∈ K, Margin (T x) μ μ := by
  have hall := eventually_all.mpr fun i => compact_block hK (hc i) (fun x hx => hB x hx i)
  filter_upwards [hall] with μ hμ x hx
  constructor
  · intro i
    refine ⟨(hμ i x hx).1, ?_⟩
    rw [abs_inv, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (hμ i x hx).1
  · intro i d
    rw [wedge_along]
    exact (hμ i x hx).2


section Families

variable {K : Type*} [Finite K] {I X : K → Type*}
  [∀ k, Fintype (I k)] [∀ k, TopologicalSpace (X k)]
  {S : ∀ k, Set (X k)} {T : ∀ k, X k → I k → PairOp}

/-- Parameter sets and section dimensions may depend on the endpoint.
All choices of the parameters are still free at this stage. -/
theorem compact_margins (hS : ∀ k, IsCompact (S k))
    (hc : ∀ k i, ContinuousOn (fun x => T k x i) (S k))
    (hB : ∀ k, ∀ x ∈ S k, ∀ i, Block (T k x i)) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ k, ∀ x ∈ S k, Margin (T k x) ν ν :=
  eventually_all.mpr fun k => compact_margin (hS k) (hc k) (hB k)

/-- Choose the two margins first, then an orbit decay rate below the
spectral margin and a weight below a quarter of that rate. Any already
known upper bound on the orbit rate can be imposed at the same time. -/
theorem choose_before_factors (hS : ∀ k, IsCompact (S k))
    (hc : ∀ k i, ContinuousOn (fun x => T k x i) (S k))
    (hB : ∀ k, ∀ x ∈ S k, ∀ i, Block (T k x i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν μ α : ℝ, 0 < ν ∧ 0 < μ ∧ μ < ν ∧ μ < ε ∧ 0 < α ∧ α < μ / 4 ∧
      ∀ k, ∀ x ∈ S k, Margin (T k x) ν ν := by
  have hpos : ∀ᶠ ν : ℝ in 𝓝[>] 0, 0 < ν := self_mem_nhdsWithin
  obtain ⟨ν, hν, h⟩ := (hpos.and (compact_margins hS hc hB)).exists
  obtain ⟨μ, hμ, hμ'⟩ := exists_between (lt_min hν hε)
  obtain ⟨α, hα, hα'⟩ := exists_between (show 0 < μ / 4 by positivity)
  exact ⟨ν,μ,α,hν,hμ,(lt_min_iff.mp hμ').1,(lt_min_iff.mp hμ').2,hα,hα',h⟩

end Families

end Kirchhoff.Cascade.MarkedFrames
