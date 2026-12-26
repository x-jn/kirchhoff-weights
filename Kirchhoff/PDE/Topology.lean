module

public import Kirchhoff.PDE.Parts
public import Kirchhoff.PDE.Parseval
public import Kirchhoff.PDE.Power

@[expose] public section

/-!
# The Dirichlet operator and the strong topology

A positive real diagonal determines a closed self-adjoint operator by its graph.
All diagonal calculations below use actual square-summable coefficients. The
weight `freq n ^ (2 * s)` is the power of the positive eigenvalue `freq n ^ 2`.
-/

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Kirchhoff.Dirichlet

section Diagonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : HilbertBasis ℕ ℝ E} {s r : ℝ} {x y z w : E}

/-- Graph of the power with respect to the specified real orthonormal basis. -/
def Diagonal (e : HilbertBasis ℕ ℝ E) (s : ℝ) (x y : E) : Prop :=
  ∀ n : ℕ, e.repr y n = freq n ^ (2 * s) * e.repr x n

theorem hasSum_repr_sq (e : HilbertBasis ℕ ℝ E) (x : E) :
    HasSum (fun n => e.repr x n ^ 2) (‖x‖ ^ 2) := by
  simpa only [e.repr_apply_apply, Real.norm_eq_abs, sq_abs] using e.hasSum_norm_inner_sq x

theorem repr_onto (e : HilbertBasis ℕ ℝ E) {a : ℕ → ℝ}
    (ha : Summable (fun n => a n ^ 2)) : ∃ x : E, ∀ n, e.repr x n = a n := by
  have h : Memℓp a 2 := by
    apply memℓp_gen
    simpa using ha
  refine ⟨e.repr.symm ⟨a, h⟩, ?_⟩
  rw [e.repr.apply_symm_apply]
  exact fun _ => rfl

theorem Diagonal.singleValued (h : Diagonal e s x y) (g : Diagonal e s x z) : y = z :=
  e.repr.injective <| lp.ext <| funext fun n => (h n).trans (g n).symm

theorem Diagonal.injective (h : Diagonal e s x y) (g : Diagonal e s z y) : x = z := by
  apply e.repr.injective
  refine lp.ext (funext fun n => ?_)
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos (freq_pos n) (2 * s)).ne'
    ((h n).symm.trans (g n))

theorem Diagonal.sub (h : Diagonal e s x y) (g : Diagonal e s z w) :
    Diagonal e s (x - z) (y - w) := by
  intro n
  rw [map_sub, map_sub, FunLike.coe_sub, FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply,
    h n, g n, mul_sub]

theorem Diagonal.add (h : Diagonal e s x y) (g : Diagonal e s z w) :
    Diagonal e s (x + z) (y + w) := by
  intro n
  rw [map_add, map_add, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    h n, g n, mul_add]

theorem Diagonal.smul (h : Diagonal e s x y) (c : ℝ) :
    Diagonal e s (c • x) (c • y) := by
  intro n
  rw [map_smul, map_smul, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, h n, mul_left_comm]

theorem diagonal_basis (e : HilbertBasis ℕ ℝ E) (s : ℝ) (n : ℕ) :
    Diagonal e s (e n) ((freq n ^ (2 * s)) • e n) := by
  intro i
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, e.repr_self]
  by_cases hi : i = n
  · subst i
    rfl
  · rw [lp.single_apply_ne _ _ _ hi, mul_zero, mul_zero]

theorem diagonal_zero (e : HilbertBasis ℕ ℝ E) (x : E) : Diagonal e 0 x x := by
  intro n
  simp

theorem diagonal_closed (e : HilbertBasis ℕ ℝ E) (s : ℝ) :
    IsClosed {p : E × E | Diagonal e s p.1 p.2} := by
  have h : {p : E × E | Diagonal e s p.1 p.2} =
      ⋂ n : ℕ, {p : E × E | ⟪e n, p.2⟫ = freq n ^ (2 * s) * ⟪e n, p.1⟫} := by
    ext p
    simp only [Set.mem_ofPred_eq, Diagonal, e.repr_apply_apply, Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_const.inner continuous_snd)
    (continuous_const.mul (continuous_const.inner continuous_fst))

theorem Diagonal.symmetric (h : Diagonal e s x y) (g : Diagonal e s z w) :
    ⟪y, z⟫ = ⟪x, w⟫ := by
  refine (e.hasSum_inner_mul_inner y z).unique
    ((e.hasSum_inner_mul_inner x w).congr_fun ?_)
  intro n
  rw [real_inner_comm (e n) y, real_inner_comm (e n) x,
    ← e.repr_apply_apply, ← e.repr_apply_apply, ← e.repr_apply_apply, ← e.repr_apply_apply,
    h n, g n, mul_assoc, mul_left_comm]

/-- The adjoint graph is exactly the original graph. -/
theorem diagonal_selfAdjoint :
    Diagonal e s x y ↔ ∀ z w, Diagonal e s z w → ⟪w, x⟫ = ⟪z, y⟫ := by
  refine ⟨fun h _ _ g => g.symmetric h, ?_⟩
  intro h n
  have h' := h _ _ (diagonal_basis e s n)
  rw [real_inner_smul_left] at h'
  rw [e.repr_apply_apply, e.repr_apply_apply]
  exact h'.symm

private theorem one_le_weight (hs : 0 ≤ s) (n : ℕ) : 1 ≤ freq n ^ (2 * s) :=
  Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)

theorem Diagonal.norm_le (h : Diagonal e s x y) (hs : 0 ≤ s) : ‖x‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine hasSum_le ?_ (hasSum_repr_sq e x) (hasSum_repr_sq e y)
  intro n
  rw [h n, sq_le_sq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (freq_pos n) _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hs n)

theorem Diagonal.positive (h : Diagonal e s x y) (hs : 0 ≤ s) : ‖x‖ ^ 2 ≤ ⟪x, y⟫ := by
  refine hasSum_le ?_ (hasSum_repr_sq e x) (e.hasSum_inner_mul_inner x y)
  intro n
  rw [real_inner_comm (e n) x, ← e.repr_apply_apply, ← e.repr_apply_apply,
    h n, mul_left_comm, ← sq]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_weight hs n)

theorem diagonal_onto (e : HilbertBasis ℕ ℝ E) (hs : 0 ≤ s) (y : E) :
    ∃! x, Diagonal e s x y := by
  have ha : Summable (fun n => (e.repr y n / freq n ^ (2 * s)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hasSum_repr_sq e y).summable
    intro n
    rw [sq_le_sq, abs_div, abs_of_pos (Real.rpow_pos_of_pos (freq_pos n) _)]
    exact div_le_self (abs_nonneg _) (one_le_weight hs n)
  obtain ⟨x, hx⟩ := repr_onto e ha
  have h : Diagonal e s x y := by
    intro n
    rw [hx n, mul_div_cancel₀ _ (Real.rpow_pos_of_pos (freq_pos n) (2 * s)).ne']
  exact ⟨x, h, fun _ g => g.injective h⟩

theorem Diagonal.comp (g : Diagonal e s y z) (h : Diagonal e r x y) :
    Diagonal e (s + r) x z := by
  intro n
  rw [g n, h n, mul_add, Real.rpow_add (freq_pos n), mul_assoc]

/-- Square summability at the higher power supplies the intermediate domain. -/
theorem diagonal_add_iff (hs : 0 ≤ s) :
    Diagonal e (s + r) x z ↔ ∃ y, Diagonal e r x y ∧ Diagonal e s y z := by
  refine ⟨fun h => ?_, fun ⟨_, g, h⟩ => h.comp g⟩
  obtain ⟨y, g, _⟩ := diagonal_onto e hs z
  refine ⟨y, ?_, g⟩
  intro n
  have h' := (g n).symm.trans (h n)
  rw [mul_add, Real.rpow_add (freq_pos n), mul_assoc] at h'
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos (freq_pos n) _).ne' h'

end Diagonal


section Realization

/-- The real Hilbert space of the string, with Lebesgue measure. -/
abbrev H := Lp ℝ 2 stringMeasure

/-- The graph of a Dirichlet power in the real space, including its domain. -/
abbrev Power (s : ℝ) (x y : H) := Diagonal sineBasis s x y

variable {s : ℝ} {f : ℝ → ℝ} {x y : H}

theorem power_iff_eigenvalues :
    Power s x y ↔ ∀ n, sineBasis.repr y n = (freq n ^ 2) ^ s * sineBasis.repr x n := by
  simp only [Power, Diagonal, Real.rpow_mul (freq_pos _).le, Real.rpow_two]

theorem power_iff_repr (hf : MemLp f 2 stringMeasure) :
    Power s (hf.toLp f) y ↔ ∀ n, sineBasis.repr y n = mode s f n := by
  simp only [Power, Diagonal, sineBasis_repr_toLp, mode]

theorem inDomain_iff_power (hf : MemLp f 2 stringMeasure) :
    InDomain s f ↔ ∃! y, Power s (hf.toLp f) y := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := repr_onto sineBasis h.2
    have g := (power_iff_repr hf).mpr hz
    exact ⟨z, g, fun _ g' => g'.singleValued g⟩
  · rintro ⟨z, hz, _⟩
    exact ⟨hf, ((hasSum_repr_sq sineBasis z).congr_fun fun n =>
      congrArg (fun r : ℝ => r ^ 2) ((power_iff_repr hf).mp hz n).symm).summable⟩

/-- The representative-independent output, defined only on the power domain. -/
def applyPower (s : ℝ) (f : ℝ → ℝ) (h : InDomain s f) : H :=
  ((inDomain_iff_power h.1).mp h).exists.choose

theorem applyPower_spec (h : InDomain s f) :
    Power s (h.1.toLp f) (applyPower s f h) :=
  ((inDomain_iff_power h.1).mp h).exists.choose_spec

theorem normSq_eq_norm_sq (h : InDomain s f) : normSq s f = ‖applyPower s f h‖ ^ 2 :=
  ((hasSum_repr_sq sineBasis (applyPower s f h)).congr_fun fun n =>
    congrArg (fun r : ℝ => r ^ 2)
      ((power_iff_repr h.1).mp (applyPower_spec h) n).symm).tsum_eq

theorem applyPower_ae_eq {g : ℝ → ℝ} (hf : InDomain s f) (hg : InDomain s g)
    (he : f =ᵐ[stringMeasure] g) : applyPower s f hf = applyPower s g hg := by
  have h := applyPower_spec hf
  rw [MemLp.toLp_congr hf.1 hg.1 he] at h
  exact h.singleValued (applyPower_spec hg)

theorem memLp_of_continuousOn (h : ContinuousOn f (Icc 0 Real.pi)) :
    MemLp f 2 stringMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  apply MemLp.of_bound ((h.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

theorem power_laplacian (hf : ContDiffOn ℝ 2 f (Icc 0 Real.pi))
    (h₀ : f 0 = 0) (hπ : f Real.pi = 0) :
    Power 1 ((memLp_of_continuousOn hf.continuousOn).toLp f)
      ((memLp_laplacian hf).toLp (laplacian f)) := by
  intro n
  rw [sineBasis_repr_toLp, sineBasis_repr_toLp, coeff_laplacian hf h₀ hπ,
    mul_one, Real.rpow_two]


/-- Classical graph prior to closure. Only representatives with both endpoint
values zero occur here. -/
def classicalGraph : Set (H × H) :=
  {p | ∃ (f : ℝ → ℝ) (h : ContDiffOn ℝ 2 f (Icc 0 Real.pi)),
    f 0 = 0 ∧ f Real.pi = 0 ∧
    p.1 = (memLp_of_continuousOn h.continuousOn).toLp f ∧
    p.2 = (memLp_laplacian h).toLp (laplacian f)}

private theorem sine_sum_classical (c : ℕ → ℝ) (t : Finset ℕ) :
    ∃ (f : ℝ → ℝ) (h : ContDiffOn ℝ 2 f (Icc 0 Real.pi)),
    f 0 = 0 ∧ f Real.pi = 0 ∧
    (∑ n ∈ t, c n • sineBasis n) = (memLp_of_continuousOn h.continuousOn).toLp f := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, contDiffOn_const, rfl, rfl, ?_⟩
    rw [Finset.sum_empty, MemLp.toLp_zero]
  | @insert n t hn ih =>
    obtain ⟨f, h, h₀, hπ, he⟩ := ih
    refine ⟨c n • sine n + f, ((contDiff_sine n).contDiffOn.const_smul (c n)).add h,
      by simp [h₀], by simp [hπ], ?_⟩
    rw [Finset.sum_insert hn, he, coe_sineBasis, sineLp,
      ← MemLp.toLp_const_smul (c n) (memLp_sine n),
      ← MemLp.toLp_add ((memLp_sine n).const_smul (c n)) (memLp_of_continuousOn h.continuousOn)]

theorem Power.project (h : Power s x y) (t : Finset ℕ) :
    Power s (∑ n ∈ t, sineBasis.repr x n • sineBasis n)
      (∑ n ∈ t, sineBasis.repr y n • sineBasis n) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    intro i
    simp
  | @insert n t hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn, h n]
    apply Diagonal.add _ ih
    rw [mul_comm, mul_smul]
    exact (diagonal_basis sineBasis s n).smul _

/-- The positive self-adjoint realization is exactly the graph closure of the
homogeneous Dirichlet differential operator. The same finite projections
approximate the function and its Laplacian simultaneously. -/
theorem closure_classicalGraph :
    closure classicalGraph = {p : H × H | Power 1 p.1 p.2} := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (diagonal_closed sineBasis 1)
    rintro ⟨a, b⟩ ⟨f, hf, h₀, hπ, ha, hb⟩
    change Power 1 a b
    change a = _ at ha
    change b = _ at hb
    rw [ha, hb]
    exact power_laplacian hf h₀ hπ
  · rintro ⟨a, b⟩ (h : Power 1 a b)
    refine mem_closure_of_tendsto
      ((sineBasis.hasSum_repr a).prodMk (sineBasis.hasSum_repr b)) ?_
    refine Eventually.of_forall fun t => ?_
    obtain ⟨f, hf, h₀, hπ, he⟩ := sine_sum_classical (sineBasis.repr a) t
    refine ⟨f, hf, h₀, hπ, ?_, ?_⟩
    · rw [Prod.fst_sum]
      exact he
    · rw [Prod.snd_sum]
      have hsum := Power.project h t
      rw [he] at hsum
      exact hsum.singleValued (power_laplacian hf h₀ hπ)

theorem strain_eq_normSq (hf : ContDiffOn ℝ 2 f (Icc 0 Real.pi))
    (h₀ : f 0 = 0) (hπ : f Real.pi = 0) : strain f = normSq (1 / 2) f := by
  rw [strain_eq_integral_mul_laplacian hf h₀ hπ, normSq,
    ← (hasSum_coeff_mul_coeff (memLp_of_continuousOn hf.continuousOn) (memLp_laplacian hf)).tsum_eq]
  apply tsum_congr
  intro n
  rw [coeff_laplacian hf h₀ hπ n, mode_half]
  ring

end Realization


section EnergyTopology

/-- The domain with its graph topology as a subspace of `L² × L²`. -/
abbrev Domain (s : ℝ) := {p : H × H // Power s p.1 p.2}

theorem power_isometry {s : ℝ} (hs : 0 ≤ s) :
    Isometry (fun z : Domain s => z.val.2) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Subtype.dist_eq, Prod.dist_eq, max_eq_right]
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  exact (x.property.sub y.property).norm_le hs

/-- The inverse is defined on all of `L²`, because every eigenvalue is at least one. -/
def powerEquiv {s : ℝ} (hs : 0 ≤ s) : Domain s ≃ᵢ H where
  toEquiv := Equiv.ofBijective (fun z : Domain s => z.val.2) (by
    refine ⟨(power_isometry hs).injective, fun y => ?_⟩
    obtain ⟨x, h, _⟩ := diagonal_onto sineBasis hs y
    exact ⟨⟨(x, y), h⟩, rfl⟩)
  isometry_toFun := power_isometry hs

/-- The actual product space of the displacement and the velocity. -/
abbrev EnergySpace := Domain (1 / 2) × H

/-- The real sequence representation of the full energy space. -/
def coordinates : EnergySpace ≃ₜ EnergySeq × EnergySeq :=
  ((powerEquiv (by norm_num : (0 : ℝ) ≤ 1 / 2)).toHomeomorph.trans
    sineBasis.repr.toHomeomorph).prodCongr sineBasis.repr.toHomeomorph

theorem coordinates_apply (z : EnergySpace) :
    coordinates z = (sineBasis.repr z.1.val.2, sineBasis.repr z.2) := rfl

variable {u : ℝ → ℝ → ℝ} {T : ℝ}
  (h : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t))

/-- The path in the graph domain times `L²`, with an immaterial extension
outside the half-open physical interval. -/
def physicalPath (u : ℝ → ℝ → ℝ) (T : ℝ)
    (h : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t))
    (t : ℝ) : EnergySpace :=
  if ht : t ∈ Ico 0 T then
    (⟨((h t ht).1.1.toLp (u t), applyPower _ _ (h t ht).1), applyPower_spec (h t ht).1⟩,
      (h t ht).2.1.toLp (velocity u t))
  else coordinates.symm 0

theorem physicalPath_apply {t : ℝ} (ht : t ∈ Ico 0 T) :
    (physicalPath u T h t).1.val.1 = (h t ht).1.1.toLp (u t) ∧
    (physicalPath u T h t).1.val.2 = applyPower (1 / 2) (u t) (h t ht).1 ∧
    (physicalPath u T h t).2 = (h t ht).2.1.toLp (velocity u t) := by
  rw [physicalPath, dite_eq_left ht]
  exact ⟨rfl, rfl, rfl⟩

theorem coordinates_physicalPath :
    coordinates ∘ physicalPath u T h = energyPath u T h := by
  funext t
  by_cases ht : t ∈ Ico 0 T
  · obtain ⟨_, hx, hv⟩ := physicalPath_apply h ht
    rw [Function.comp_apply, coordinates_apply, hx, hv]
    refine Prod.ext (lp.ext <| funext fun n => ?_) (lp.ext <| funext fun n => ?_)
    · exact ((power_iff_repr (h t ht).1.1).mp (applyPower_spec (h t ht).1) n).trans
        ((mode_half _ _).trans (energyPath_fst h ht _).symm)
    · exact (sineBasis_repr_toLp (h t ht).2.1 n).trans (energyPath_snd h ht n).symm
  · rw [Function.comp_apply, physicalPath, dite_eq_right ht,
      coordinates.apply_symm_apply, energyPath, dite_eq_right ht]

theorem physicalPath_tendsto_iff {l : Filter ℝ} (hl : Ico 0 T ∈ l) (z : EnergySpace) :
    Tendsto (physicalPath u T h) l (𝓝 z) ↔
      Tendsto (fun t => ∑' n, energyDiff u t (coordinates z).1 (coordinates z).2 n) l (𝓝 0) := by
  rw [coordinates.isInducing.tendsto_nhds_iff, coordinates_physicalPath, energyPath_tendsto_iff h hl]

/-- The predicate in the independent statement is exactly the absence of a
strong left limit in the graph domain of the half power times real `L²`. -/
theorem noStrongTrace_iff (hT : 0 < T)
    (h : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t)) :
    NoStrongTrace u T ↔
      ∀ z : EnergySpace, ¬ Tendsto (physicalPath u T h) (𝓝[<] T) (𝓝 z) := by
  rw [noStrongTrace_iff_lp hT h, coordinates.surjective.forall]
  apply forall_congr'
  intro z
  rw [coordinates.isInducing.tendsto_nhds_iff (f := physicalPath u T h), coordinates_physicalPath]

end EnergyTopology


section PhysicalStatement

/-- `P s` is the actual `L²` vector obtained by applying the nonnegative power
`A^s` to a representative. Its value at zero is the original `L²` class. -/
def PowerFamily (f : ℝ → ℝ) (P : ℝ → H) : Prop :=
  P 0 =ᵐ[stringMeasure] f ∧ ∀ s : ℝ, 0 ≤ s → Power s (P 0) (P s)

variable {f : ℝ → ℝ} {P Q : ℝ → H} {s : ℝ}

theorem PowerFamily.toLp_eq (h : PowerFamily f P) (hf : MemLp f 2 stringMeasure) :
    hf.toLp f = P 0 :=
  Lp.ext (hf.coeFn_toLp.trans h.1.symm)

theorem PowerFamily.inDomain (h : PowerFamily f P) (hs : 0 ≤ s) : InDomain s f := by
  have hf : MemLp f 2 stringMeasure := (Lp.memLp (P 0)).ae_eq h.1
  rw [inDomain_iff_power hf, h.toLp_eq hf]
  exact ⟨P s, h.2 s hs, fun _ g => g.singleValued (h.2 s hs)⟩

theorem PowerFamily.applyPower_eq (h : PowerFamily f P) (hs : 0 ≤ s) (hf : InDomain s f) :
    applyPower s f hf = P s := by
  have h' := applyPower_spec hf
  rw [h.toLp_eq hf.1] at h'
  exact h'.singleValued (h.2 s hs)

theorem PowerFamily.normSq_eq (h : PowerFamily f P) (hs : 0 ≤ s) :
    normSq s f = ‖P s‖ ^ 2 := by
  rw [normSq_eq_norm_sq (h.inDomain hs), h.applyPower_eq hs]

theorem PowerFamily.integral_sq (h : PowerFamily f P) :
    (∫ x in Ioo 0 Real.pi, f x ^ 2) = ‖P 0‖ ^ 2 := by
  rw [← h.normSq_eq le_rfl, normSq]
  simp only [mode_zero]
  exact (parseval (h.inDomain (s := 0) le_rfl).1).symm

/-- Exactly the intersection of the domains of the nonnegative integer powers. -/
theorem exists_powerFamily_iff :
    (∃ P, PowerFamily f P) ↔ ∀ k : ℕ, InDomain (k : ℝ) f := by
  rw [inDomain_all_nat_iff]
  refine ⟨fun ⟨_, h⟩ _ hs => h.inDomain hs, fun h => ?_⟩
  let P : ℝ → H := fun s => if hs : 0 ≤ s then applyPower s f (h s hs) else 0
  have hp : P 0 = (h 0 le_rfl).1.toLp f := by
    dsimp [P]
    rw [dite_eq_left le_rfl]
    exact (applyPower_spec (h 0 le_rfl)).singleValued (diagonal_zero sineBasis _)
  refine ⟨P, ?_, ?_⟩
  · rw [hp]
    exact (h 0 le_rfl).1.coeFn_toLp
  · intro s hs
    rw [hp]
    dsimp [P]
    rw [dite_eq_left hs]
    exact applyPower_spec (h s hs)

/-- Physical doubled energy of a displacement and a velocity at a given time. -/
def energy (P Q : ℝ → H) : ℝ :=
  ‖Q 0‖ ^ 2 + ‖P (1 / 2)‖ ^ 2 + (‖P (1 / 2)‖ ^ 2) ^ 2 / 2

variable {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {T t : ℝ}

theorem doubledEnergy_eq (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T)
    (hP : PowerFamily (u t) P) (hQ : PowerFamily (velocity u t) Q) :
    doubledEnergy u t = energy P Q := by
  have hc : ContDiffOn ℝ 2 (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 Real.pi) :=
    hu.smooth.of_le (by norm_num)
  have hf : ContDiffOn ℝ 2 (u t) (Icc 0 Real.pi) :=
    hc.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht, hx⟩
  obtain ⟨h₀, hπ⟩ := hu.boundary t ht
  rw [doubledEnergy, hQ.integral_sq, strain_eq_normSq hf h₀ hπ,
    hP.normSq_eq (by norm_num : (0 : ℝ) ≤ 1 / 2), energy]


/-- A strong trace means convergence jointly in the graph of the half power
and in the velocity space, with all three coordinates in the real `L²` space. -/
def HasGraphTrace (T : ℝ) (U V : ℝ → ℝ → H) : Prop :=
  ∃ x y v : H, Power (1 / 2) x y ∧
    Tendsto (fun t => ((U t 0, U t (1 / 2)), V t 0)) (𝓝[<] T) (𝓝 ((x, y), v))

variable {U V : ℝ → ℝ → H}

theorem noStrongTrace_iff_noGraphTrace (hT : 0 < T)
    (h : ∀ t ∈ Ico 0 T, PowerFamily (u t) (U t) ∧ PowerFamily (velocity u t) (V t)) :
    NoStrongTrace u T ↔ ¬ HasGraphTrace T U V := by
  have hd : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t) :=
    fun t ht => ⟨(h t ht).1.inDomain (by norm_num), (h t ht).2.inDomain le_rfl⟩
  let inc : EnergySpace → (H × H) × H := Prod.map Subtype.val id
  have hi (z : EnergySpace) :
      Tendsto (physicalPath u T hd) (𝓝[<] T) (𝓝 z) ↔
      Tendsto (inc ∘ physicalPath u T hd) (𝓝[<] T) (𝓝 (inc z)) := by
    rw [Prod.tendsto_iff, Prod.tendsto_iff, tendsto_subtype_rng]
    rfl
  have he : (inc ∘ physicalPath u T hd) =ᶠ[𝓝[<] T]
      (fun t => ((U t 0, U t (1 / 2)), V t 0)) := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    obtain ⟨hx, hy, hv⟩ := physicalPath_apply hd ht
    obtain ⟨hP, hQ⟩ := h t ht
    exact Prod.ext
      (Prod.ext (hx.trans (hP.toLp_eq _))
        (hy.trans (hP.applyPower_eq (by norm_num) _))) (hv.trans (hQ.toLp_eq _))
  rw [noStrongTrace_iff hT hd]
  constructor
  · rintro hno ⟨x, y, v, hp, hlim⟩
    apply hno (⟨(x, y), hp⟩, v)
    rw [hi]
    exact hlim.congr' he.symm
  · intro hno z hz
    exact hno ⟨z.1.val.1, z.1.val.2, z.2, z.1.property,
      ((hi z).mp hz).congr' he⟩

theorem divergence_iff (hT : 0 < T)
    (h : ∀ t ∈ Ico 0 T, PowerFamily (u t) (U t) ∧ PowerFamily (velocity u t) (V t))
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop ↔
      Tendsto (fun t => ‖U t (1 / 2 + σ)‖ ^ 2 + ‖V t σ‖ ^ 2) (𝓝[<] T) atTop := by
  apply tendsto_congr'
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  rw [(h t ht).1.normSq_eq (show 0 ≤ 1 / 2 + σ by positivity), (h t ht).2.normSq_eq hσ.le]

/-- The same claim formulated with actual graph domains and actual `L²` norms.
No coefficient sequence or infinite sum appears in the limit tests. -/
def PhysicalBlowup : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (U V : ℝ → ℝ → H),
    0 < T ∧
    (∃ P Q, PowerFamily u₀ P ∧ PowerFamily u₁ Q) ∧
    SmoothSolution u T u₀ u₁ ∧
    (∀ t ∈ Ico 0 T, PowerFamily (u t) (U t) ∧ PowerFamily (velocity u t) (V t)) ∧
    (∀ t ∈ Ico 0 T, energy (U t) (V t) = energy (U 0) (V 0)) ∧
    ¬ HasGraphTrace T U V ∧
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => ‖U t (1 / 2 + σ)‖ ^ 2 + ‖V t σ‖ ^ 2) (𝓝[<] T) atTop

private theorem exists_powerPath {v : ℝ → ℝ → ℝ}
    (hv : ∀ t ∈ Ico 0 T, ∀ s : ℝ, 0 ≤ s → InDomain s (v t)) :
    ∃ W : ℝ → ℝ → H, ∀ t ∈ Ico 0 T, PowerFamily (v t) (W t) := by
  apply (Classical.skolem (p := fun t W => t ∈ Ico 0 T → PowerFamily (v t) W)).mp
  intro t
  by_cases ht : t ∈ Ico 0 T
  · obtain ⟨p, hp⟩ := (exists_powerFamily_iff (f := v t)).mpr
      (inDomain_all_nat_iff.mpr (hv t ht))
    exact ⟨p, fun _ => hp⟩
  · exact ⟨0, fun ht' => (ht ht').elim⟩


/-- Equivalence of the frozen target with the physical-space formulation.
The chosen terminal time, solution and initial values do not change. -/
theorem classicalBlowup_iff_physical : ClassicalBlowup ↔ PhysicalBlowup := by
  constructor
  · rintro ⟨T, u₀, u₁, u, hT, hdata, hu, hd, he, hn, hb⟩
    obtain ⟨U, hU⟩ := exists_powerPath (v := u) fun t ht s hs => (hd t ht s hs).1
    obtain ⟨V, hV⟩ := exists_powerPath (v := velocity u) fun t ht s hs => (hd t ht s hs).2
    have h : ∀ t ∈ Ico 0 T, PowerFamily (u t) (U t) ∧ PowerFamily (velocity u t) (V t) :=
      fun t ht => ⟨hU t ht, hV t ht⟩
    have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    refine ⟨T, u₀, u₁, u, U, V, hT, ?_, hu, h, ?_,
      (noStrongTrace_iff_noGraphTrace hT h).mp hn, fun σ hσ => (divergence_iff hT h hσ).mp (hb σ hσ)⟩
    · obtain ⟨P, hp⟩ := (exists_powerFamily_iff (f := u₀)).mpr fun k => (hdata k).1
      obtain ⟨Q, hq⟩ := (exists_powerFamily_iff (f := u₁)).mpr fun k => (hdata k).2
      exact ⟨P, Q, hp, hq⟩
    · intro t ht
      rw [← doubledEnergy_eq hu ht (hU t ht) (hV t ht),
        ← doubledEnergy_eq hu hz (hU 0 hz) (hV 0 hz), he t ht]
  · rintro ⟨T, u₀, u₁, u, U, V, hT, ⟨P, Q, hp, hq⟩, hu, h, he, hn, hb⟩
    have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    refine ⟨T, u₀, u₁, u, hT, fun k =>
      ⟨hp.inDomain (Nat.cast_nonneg k), hq.inDomain (Nat.cast_nonneg k)⟩, hu,
      fun t ht _ hs => ⟨(h t ht).1.inDomain hs, (h t ht).2.inDomain hs⟩, ?_,
      (noStrongTrace_iff_noGraphTrace hT h).mpr hn, fun σ hσ => (divergence_iff hT h hσ).mpr (hb σ hσ)⟩
    intro t ht
    rw [doubledEnergy_eq hu ht (h t ht).1 (h t ht).2,
      doubledEnergy_eq hu hz (h 0 hz).1 (h 0 hz).2, he t ht]

end PhysicalStatement

end Kirchhoff.Dirichlet
