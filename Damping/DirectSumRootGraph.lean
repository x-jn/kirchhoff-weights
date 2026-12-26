module

public import Damping.SpectralModel
public import Weights.DomainResolvent

@[expose] public section

/-!
# The square-root frequency as a partially defined operator

The graph is taken on the maximal multiplication domain in the original
real Hilbert space. No countability or finiteness hypothesis on the
spectral measure enters the definition or the self-adjointness argument.
-/
noncomputable section
open MeasureTheory Filter Kirchhoff.Weights
open scoped InnerProductSpace
namespace Damping.Spectral

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Y] {ν : Measure Y}

variable (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ)

def rootGraph : Submodule ℝ (H × H) where
  carrier := {p | Multiplies U ω p.1 p.2}
  zero_mem' := by
    change ∀ᵐ y ∂ν, U 0 y = ω y • U 0 y
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with y hy
    rw [hy, Pi.zero_apply, smul_zero]
  add_mem' := by
    rintro ⟨x, z⟩ ⟨u, v⟩ (hx : Multiplies U ω x z) (hu : Multiplies U ω u v)
    change ∀ᵐ y ∂ν, U (z + v) y = ω y • U (x + u) y
    rw [map_add, map_add]
    filter_upwards [hx, hu, Lp.coeFn_add (U z) (U v), Lp.coeFn_add (U x) (U u)]
      with y hy hy' hz' hx'
    rw [hz', hx', Pi.add_apply, Pi.add_apply, hy, hy', smul_add]
  smul_mem' := by
    rintro a ⟨x, z⟩ (hx : Multiplies U ω x z)
    change ∀ᵐ y ∂ν, U (a • z) y = ω y • U (a • x) y
    rw [map_smul, map_smul]
    filter_upwards [hx, Lp.coeFn_smul a (U z), Lp.coeFn_smul a (U x)] with y hy hz' hx'
    rw [hz', hx', Pi.smul_apply, Pi.smul_apply, hy, smul_comm]

/-- Multiplication by the square-root frequency on its full domain. -/
def root : H →ₗ.[ℝ] H := (rootGraph U ω).toLinearPMap

theorem root_graph_iff (x z : H) : (x,z) ∈ (root U ω).graph ↔ Multiplies U ω x z := by
  have hg : (root U ω).graph = rootGraph U ω := by
    apply Submodule.toLinearPMap_graph_eq
    rintro ⟨u, v⟩ (h : Multiplies U ω u v) (hu : u = 0)
    change v = 0
    apply U.injective
    rw [map_zero]
    apply Lp.ext
    unfold Multiplies at h
    rw [hu, map_zero] at h
    filter_upwards [h, Lp.coeFn_zero ℝ 2 ν] with y hy hz
    rw [hy, hz, Pi.zero_apply, smul_zero]
  rw [hg]
  rfl

theorem root_domain_iff (x : H) : x ∈ (root U ω).domain ↔ InPower U ω (1/2) x := by
  rw [LinearPMap.mem_domain_iff]
  simp only [root_graph_iff, InPower, InDom, show 2 * (1/2 : ℝ) = 1 by norm_num, Real.rpow_one]

theorem root_nonnegative (hn : ∀ y, 0 ≤ ω y) : OperatorNonnegative (root U ω) := by
  intro x z hx
  rw [← U.inner_map_map z x, L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(root_graph_iff U ω _ _).mp hx] with y hy
  rw [hy, Pi.zero_apply, Real.inner_apply, smul_eq_mul, mul_assoc, ← sq]
  exact mul_nonneg (hn y) (sq_nonneg _)

/-- Every measurable symbol bounded in magnitude by one yields a
contraction, with no restriction on the underlying measure. -/
private theorem contraction (hm : Measurable ω) (hb : ∀ y, |ω y| ≤ 1) :
    ∃ R : H →L[ℝ] H, ∀ x : H, Multiplies U ω x (R x) := by
  have hle (x : H) (y : Y) : ‖ω y • U x y‖ ≤ ‖U x y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb y)
  have htop : (root U ω).domain = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    have h : MemLp (fun y => ω y * U x y) 2 ν :=
      (Lp.memLp (U x)).of_le (hm.aestronglyMeasurable.mul (Lp.memLp (U x)).aestronglyMeasurable)
        (Eventually.of_forall (hle x))
    refine LinearPMap.mem_domain_iff.mpr ⟨U.symm (h.toLp _), ?_⟩
    rw [root_graph_iff]
    unfold Multiplies
    rw [U.apply_symm_apply]
    exact h.coeFn_toLp
  let T := (root U ω).toLinearMap htop
  have ht (x : H) : Multiplies U ω x (T x) := by
    apply (root_graph_iff U ω _ _).mp
    exact (root U ω).mem_graph ⟨x, by rw [htop]; trivial⟩
  have ht' (x : H) : ‖T x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, ← U.norm_map (T x), ← U.norm_map x]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ht x] with y hy
    rw [hy]
    exact hle x y
  exact ⟨T.mkContinuous 1 ht', ht⟩

theorem root_selfAdjoint [CompleteSpace H] (hm : Measurable ω) (hn : ∀ y, 0 ≤ ω y) :
    IsSelfAdjoint (root U ω) := by
  let f := fun y => (1 + ω y)⁻¹
  have hp (y : Y) : 0 < 1 + ω y := by linarith [hn y]
  have hm' : Measurable f := (measurable_const.add hm).inv
  have hb (y : Y) : |f y| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (hp y))]
    exact inv_le_one_of_one_le₀ (by linarith [hn y])
  obtain ⟨R, hR⟩ := contraction U f hm' hb
  have hr : IsRealResolvent (root U ω) (-1) R := by
    constructor
    · intro x
      rw [neg_one_smul, ← sub_eq_add_neg, root_graph_iff]
      unfold Multiplies
      rw [map_sub]
      filter_upwards [hR x, Lp.coeFn_sub (U x) (U (R x))] with y hy hy'
      simp only [hy', Pi.sub_apply, hy, f, smul_eq_mul]
      field_simp [(hp y).ne']
      ring
    · intro x z hx
      rw [neg_one_smul, sub_neg_eq_add]
      apply U.injective
      apply Lp.ext
      have h := hR (z + x)
      unfold Multiplies at h
      rw [map_add U] at h
      filter_upwards [h, (root_graph_iff U ω _ _).mp hx, Lp.coeFn_add (U z) (U x)]
        with y hy hy' ha
      simp only [hy, ha, Pi.add_apply, hy', f, smul_eq_mul]
      field_simp [(hp y).ne']
      ring
  apply hr.selfAdjoint
  intro x z
  rw [← U.inner_map_map (R x) z, ← U.inner_map_map x (R z), L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hR x, hR z] with y hx hz
  rw [hx, hz, Real.inner_apply, Real.inner_apply, smul_eq_mul, smul_eq_mul]
  ring

end Damping.Spectral
