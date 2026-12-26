module

public import Kirchhoff.Slow.TraceConnection
public import Kirchhoff.Slow.EndpointLimits
public import Kirchhoff.Slow.EndpointSplit
public import Kirchhoff.Slow.PairedMatching

@[expose] public section

/-!
# Trace manifolds on the two matched replacements

The two limits are taken at complete groups. Their ranks descend to
every elementary hit, then pass through the directed frames to the actual
signed returns in fast-pair and real angular coordinates. The nonlinear
branches use only open sets on which the original flight lands.
-/

noncomputable section

open Filter Set Module BoundedContinuousFunction
open scoped Topology ContDiff

namespace Kirchhoff.Dichotomy

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
  [NormedSpace ℝ V] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {A : ℤ → V →L[ℝ] V} {B : ℤ → W →L[ℝ] W} {C : ℝ}

/-- A bounded change of coordinates sends every bounded half-orbit to a
bounded half-orbit. No bound for its inverse is used for this direction. -/
theorem transport_rank (J : ℤ → V ≃L[ℝ] W) (hC : ∀ i, ‖(J i).toContinuousLinearMap‖ ≤ C)
    (hJ : ∀ i v, B i (J i v) = J (i+1) (A i v)) (k : ℤ) (s : Set ℤ) :
    finrank ℝ (traces A k s) ≤ finrank ℝ (traces B k s) := by
  have hs : ∀ x : traces A k s, J k x ∈ traces B k s := by
    rintro ⟨_,z,L,rfl,hb,he⟩
    refine ⟨fun n => J n (z n),C * L,rfl,?_,?_⟩
    · exact fun n => (J n).toContinuousLinearMap.le_of_opNorm_le_of_le (hC n) (hb n)
    · intro n hn
      change J (n+1) (z (n+1)) = B n (J n (z n))
      rw [he n hn, hJ]
  let F := (((J k).toLinearEquiv.toLinearMap.comp (traces A k s).subtype).codRestrict
    (traces B k s) hs)
  apply LinearMap.finrank_le_finrank_of_injective (f := F)
  exact fun _ _ h => Subtype.ext ((J k).injective (congrArg Subtype.val h))

end Kirchhoff.Dichotomy

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Itinerary Cascade Certificate.Symbolic Estimate Endpoint Dichotomy WordSolvers
open Schedule (hits past future)
open Estimate.Route

set_option maxRecDepth 4096

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)

/-- Open part of the uncut landing set in the lifted section. -/
def landingRegion (j : Letter) (ε : ℝ) (i : Node) : Set Phase :=
  interior {z | Flight.Landing (ArcWord.side j) (offset j) i (ε,z)}

theorem mem_landingRegion (r : Route) (i : ℤ) :
    D.value j r i ∈ landingRegion j ε (nodes w ε j r i) :=
  mem_interior_iff_mem_nhds.mpr (D.regular j r i)

theorem smooth_physicalMap {i : Node} {z : Phase} (h : z ∈ landingRegion j ε i) :
    ContDiffAt ℝ ∞ (physicalMap j ε i) z := by
  have hL : Flight.Landing (ArcWord.side j) (offset j) i (ε,z) := interior_subset h
  have hg := hL.toGood
  have he : ContDiffAt ℝ ∞ (fun y : Phase => (ε,y)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ((hg.fast_smooth i).comp z he).prodMk
    (contDiffAt_snd.add ((hg.incrementSmooth.comp z he).const_smul ε))

/-- The exact physical linearization, before conjugating to a section
whose mark is a zero of position. -/
def physicalLinear (r : Route) (n : ℤ) : Matrix₄ :=
  fderiv ℝ (physicalMap j ε (nodes w ε j r n)) (D.value j r n)

/-- A bounded path whose coordinates are the selected matching solution. -/
def path : ℤ →ᵇ Phase :=
  let hb := (D.solution j).physical_bound rfl rfl (Planar.nominal w.raw_bounds)
  .ofNormedAddCommGroupDiscrete (D.value j connecting) hb.choose hb.choose_spec.2

theorem path_apply (i : ℤ) : D.path j i = D.value j connecting i := rfl

variable
  (hl : Split (product ((D.solution j).jac issuer) (Schedule.hits (input w j).W ε past)))
  (hr : Split (product ((D.solution j).jac receiver)
    (Schedule.hits (input w j).W ε (future (input w j).α (input w j).L (input w j).β (input w j).H))))

include hl hr

theorem grouped_ranks (k : ℤ) :
    finrank ℝ (forward ((D.solution j).jac connecting) k) = 2 ∧
    finrank ℝ (backward ((D.solution j).jac connecting) k) = 2 := by
  have hd (r : Route) (i : ℤ) : ContDiffAt ℝ 1 (((D.solution j).system r).hit ε i)
      (((D.solution j).system r).point ε ((D.solution j).solution r) i) :=
    (D.solution j).hit_smooth rfl (G := fun _ => Flight.increment (ArcWord.side j) (offset j))
      (fun _ _ _ => rfl) r i
      ((smooth_physicalMap j (D.mem_landingRegion j r i)).of_le (by simp))
  obtain ⟨_,hi⟩ := (D.solution j).jac_inverse connecting
  exact group_dimensions
    ((D.solution j).issuer_group_limit rfl rfl (Planar.nominal w.raw_bounds) (hd issuer)) hl
    ((D.solution j).receiver_group_limit rfl rfl (Planar.nominal w.raw_bounds) (hd receiver)) hr hi k

theorem physical_ranks (k : ℤ) :
    finrank ℝ (forward (D.physicalLinear j connecting) k) = 2 ∧
    finrank ℝ (backward (D.physicalLinear j connecting) k) = 2 := by
  let J := fun i => RawOrbit.transport (nodes w ε j connecting i)
  obtain ⟨C,_,hf,_⟩ := Bilateral.finite_frame_bound RawOrbit.transport
  have hJ (i : ℤ) (v : Phase) : D.physicalLinear j connecting i (J i v) =
      J (i+1) ((D.solution j).jac connecting i v) :=
    (D.solution j).raw_derivative rfl (G := fun _ => Flight.increment (ArcWord.side j) (offset j))
      (fun _ _ _ => rfl) connecting i v
  have hC (i : ℤ) : ‖(J i).toContinuousLinearMap‖ ≤ C := hf _
  have h₁ : 2 ≤ finrank ℝ (forward (D.physicalLinear j connecting) k) :=
    (D.grouped_ranks j hl hr k).1.ge.trans (transport_rank J hC hJ k (Ici k))
  have h₂ : 2 ≤ finrank ℝ (backward (D.physicalLinear j connecting) k) :=
    (D.grouped_ranks j hl hr k).2.ge.trans (transport_rank J hC hJ k (Iio k))
  obtain ⟨K,hi⟩ := D.inverse j connecting
  have hB : Bilateral.HasInverse (D.physicalLinear j connecting) (fun _ => 1) K := hi
  have h₃ := Submodule.finrank_add_eq_of_isCompl (isCompl_of_inverse hB k)
  have hQ : finrank ℝ Phase = 4 := by simp [Phase, Hyperbolic.Plane, finrank_prod]
  rw [hQ] at h₃
  omega

/-- The two tangent planes arise from actual nonlinear orbits on the
physical landing branches. The rate works at every elementary hit. -/
theorem transverse_of_splits :
    ∃ r > (0 : ℝ), ∀ k,
      TransverseTraces (fun n => physicalMap j ε (nodes w ε j connecting n))
        (fun n => landingRegion j ε (nodes w ε j connecting n)) (D.path j) k
        (forward (D.physicalLinear j connecting) k)
        (backward (D.physicalLinear j connecting) k) r ∧
      finrank ℝ (forward (D.physicalLinear j connecting) k) = 2 ∧
      finrank ℝ (backward (D.physicalLinear j connecting) k) = 2 := by
  let M := fun i : Node => physicalMap j ε i ∘ (Prod.snd : ℝ × Phase → Phase)
  let U := fun i : Node => (Prod.snd : ℝ × Phase → Phase) ⁻¹' landingRegion j ε i
  have hM (i : Node) : ContDiffOn ℝ ∞ (M i) (U i) := by
    intro y hy
    exact ((smooth_physicalMap j (i := i) (z := y.2) hy).comp y contDiffAt_snd).contDiffWithinAt
  have hU (i : Node) : IsOpen (U i) := isOpen_interior.preimage continuous_snd
  have hsub (i : Node) : closure ((fun n => ((0:ℝ),D.path j n)) ''
      {n | nodes w ε j connecting n = i}) ⊆ U i :=
    (D.solution j).physical_closure_subset rfl rfl (Planar.nominal w.raw_bounds)
      (g := fun z => ((0:ℝ),z)) (U := U) (continuous_const.prodMk continuous_id)
      (fun r n => D.mem_landingRegion j r n) i
  have hd (n : ℤ) (v : Phase) :
      fderiv ℝ (M (nodes w ε j connecting n)) (0,D.path j n) (0,v) =
        D.physicalLinear j connecting n v := by
    have d := (smooth_physicalMap j (D.mem_landingRegion j connecting n)).differentiableAt
      (by simp)
    unfold M physicalLinear
    rw [path_apply, fderiv_comp (f := Prod.snd) ((0:ℝ),D.value j connecting n) d differentiableAt_snd,
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),D.value j connecting n))).fderiv]
    rfl
  obtain ⟨_,hi⟩ := D.inverse j connecting
  obtain ⟨r,hr',ht⟩ := transverse_local (M := M) (D := U) (x := D.path j)
    (p := (0:ℝ)) (c := nodes w ε j connecting) (A := D.physicalLinear j connecting)
    hM hU hsub (D.advances j connecting) hd hi
  exact ⟨r,hr',fun k => ⟨ht k,D.physical_ranks j hl hr k⟩⟩

omit hl hr

/-- The two real trace manifolds in the actual section have complementary
tangent planes of dimension two at every elementary hit. -/
def Transverse : Prop :=
  ∃ r > (0 : ℝ), ∀ k,
    TransverseTraces (fun n => physicalMap j ε (nodes w ε j connecting n))
      (fun n => landingRegion j ε (nodes w ε j connecting n)) (D.path j) k
      (forward (D.physicalLinear j connecting) k)
      (backward (D.physicalLinear j connecting) k) r ∧
    finrank ℝ (forward (D.physicalLinear j connecting) k) = 2 ∧
    finrank ℝ (backward (D.physicalLinear j connecting) k) = 2

theorem transverse : D.Transverse j :=
  D.transverse_of_splits j
    ((D.cutoff j).issuer_split (D.solution j) (D.regular j issuer)).2
    ((D.cutoff j).receiver_split (D.solution j) (D.regular j receiver)).2

/-- The detuning is chosen once for both replacements. -/
theorem both_transverse (w : AllRows) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ D : Paired w ε, ∀ j, D.Transverse j := by
  filter_upwards [paired w] with ε h
  obtain ⟨D⟩ := h
  exact ⟨D, D.transverse⟩

end Kirchhoff.Slow.Chain.Pattern.Paired
