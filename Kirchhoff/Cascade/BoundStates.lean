module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Passive oscillators decaying on both ends of a connection

A Wronskian calculation gives orthogonality for distinct positive frequencies
in the weighted real space with density `c`. Multiplication by `√c` realizes
this orthogonality in ordinary separable real L².

For joint measurability, use bounded sets of Lipschitz paths and compact
projection of the integral equations. This proof requires no choice of
orientations for the two asymptotic lines.
-/

noncomputable section

namespace Kirchhoff.Cascade.BoundStates

open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal RealInnerProductSpace

/-- The physical passive equation. -/
def Solves (c : ℝ → ℝ) (ρ : ℝ) (x v : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (ρ * v t) t ∧ HasDerivAt v (-ρ * c t * x t) t

/-- A common polynomial envelope on the two ends. Exponential tails imply it. -/
def Decays (x : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |x t| ≤ M * (1 + t ^ 2)⁻¹

/-- All positive frequencies admitting a nontrivial solution with this envelope. -/
def exceptional (c : ℝ → ℝ) : Set ℝ :=
  {ρ | 0 < ρ ∧ ∃ x v, Solves c ρ x v ∧ Decays x ∧ Decays v ∧ ∃ t, x t ≠ 0}

variable {c x v y w : ℝ → ℝ} {ρ σ : ℝ}

theorem Solves.continuous_x (h : Solves c ρ x v) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt

theorem Solves.continuous_v (h : Solves c ρ x v) : Continuous v :=
  continuous_iff_continuousAt.mpr fun t => (h t).2.continuousAt

theorem Decays.of_exponential {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hx : ∀ t, |x t| ≤ M * Real.exp (-μ * |t|)) : Decays x := by
  refine ⟨M * (1 + 2 / μ ^ 2), by positivity, fun t => (hx t).trans ?_⟩
  rw [neg_mul, Real.exp_neg, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  have hu : 0 ≤ μ * |t| := by positivity
  have he : 1 ≤ Real.exp (μ * |t|) := Real.one_le_exp hu
  have hs : t ^ 2 ≤ 2 / μ ^ 2 * Real.exp (μ * |t|) := by
    have h := Real.quadratic_le_exp_of_nonneg hu
    rw [mul_pow, sq_abs] at h
    field_simp
    nlinarith
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  field_simp at hs ⊢
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg μ)]

theorem mem_exceptional_of_exponential (hρ : 0 < ρ) (hs : Solves c ρ x v)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hx : ∀ t, |x t| ≤ M * Real.exp (-μ * |t|))
    (hv : ∀ t, |v t| ≤ M * Real.exp (-μ * |t|))
    (hn : ∃ t, x t ≠ 0 ∨ v t ≠ 0) : ρ ∈ exceptional c := by
  refine ⟨hρ, x, v, hs, .of_exponential hM hμ hx, .of_exponential hM hμ hv, ?_⟩
  by_contra! h
  obtain ⟨t, ht⟩ := hn
  have he : x = fun _ => 0 := funext h
  have hz : ρ * v t = 0 := (hs t).1.unique (by rw [he]; exact hasDerivAt_const _ _)
  exact (ht.resolve_left (not_not.mpr (h t))) ((mul_eq_zero.mp hz).resolve_left hρ.ne')

theorem Decays.bounded (h : Decays x) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |x t| ≤ M := by
  obtain ⟨M, hM, hb⟩ := h
  exact ⟨M, hM, fun t => (hb t).trans (mul_le_of_le_one_right hM
    (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])))⟩

theorem Decays.tendsto_zero (h : Decays x) {l : Filter ℝ} (hl : Tendsto abs l atTop) :
    Tendsto x l (𝓝 0) := by
  obtain ⟨M, _, hb⟩ := h
  have hu : Tendsto (fun t : ℝ => 1 + t ^ 2) l atTop := by
    refine tendsto_atTop_mono ?_ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hl)
    intro t
    simp [Function.comp_apply]
  exact squeeze_zero_norm (fun t => by simpa using hb t)
    (by simpa using hu.inv_tendsto_atTop.const_mul M)

theorem Decays.integrable_weighted_mul (hx : Decays x) (hy : Decays y)
    (hc : Continuous c) (hcx : Continuous x) (hcy : Continuous y)
    (hb : ∃ C, ∀ t, |c t| ≤ C) :
    Integrable (fun t => c t * x t * y t) := by
  obtain ⟨C, hC⟩ := hb
  have hC0 := le_trans (abs_nonneg _) (hC 0)
  obtain ⟨X, hX, hx⟩ := hx.bounded
  obtain ⟨Y, hY, hy⟩ := hy
  refine (integrable_inv_one_add_sq.const_mul (C * X * Y)).mono'
    ((hc.mul hcx).mul hcy).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  rw [mul_assoc (C * X) Y]
  gcongr
  · exact hC t
  · exact hx t
  · exact hy t

/-- Integration by parts on the full line, with the boundary term written as
the Wronskian of the two positions. -/
theorem orthogonal (hc : Continuous c) (hb : ∃ C, ∀ t, |c t| ≤ C)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hne : ρ ≠ σ)
    (hs : Solves c ρ x v) (ht : Solves c σ y w)
    (hx : Decays x) (hv : Decays v) (hy : Decays y) (hw : Decays w) :
    (∫ t, c t * x t * y t) = 0 := by
  let W := fun t => σ * x t * w t - ρ * v t * y t
  have hW (t : ℝ) : HasDerivAt W ((ρ ^ 2 - σ ^ 2) * (c t * x t * y t)) t := by
    convert ((((hs t).1.const_mul σ).mul (ht t).2).sub
      (((hs t).2.const_mul ρ).mul (ht t).1)) using 1
    ring
  have hlim {l : Filter ℝ} (hl : Tendsto abs l atTop) : Tendsto W l (𝓝 0) := by
    simpa [W] using (((hx.tendsto_zero hl).const_mul σ).mul (hw.tendsto_zero hl)).sub
      (((hv.tendsto_zero hl).const_mul ρ).mul (hy.tendsto_zero hl))
  have hint := hx.integrable_weighted_mul hy hc hs.continuous_x ht.continuous_x hb
  have hi := integral_of_hasDerivAt_of_tendsto hW (hint.const_mul _)
    (hlim tendsto_abs_atBot_atTop) (hlim tendsto_abs_atTop_atTop)
  rw [integral_const_mul, sub_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hne))

/-- The weighted realization of a position as a real function on the line. -/
def weighted (c x : ℝ → ℝ) (t : ℝ) := Real.sqrt (c t) * x t

private theorem weighted_mul (hp : ∀ t, 0 < c t) (x y : ℝ → ℝ) (t : ℝ) :
    weighted c x t * weighted c y t = c t * x t * y t := by
  unfold weighted
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp t).le, mul_assoc]

theorem Decays.memLp_weighted (hx : Decays x) (hc : Continuous c) (hcx : Continuous x)
    (hp : ∀ t, 0 < c t) (hb : ∃ C, ∀ t, |c t| ≤ C) :
    MemLp (weighted c x) 2 volume := by
  have hw : Continuous (weighted c x) := hc.sqrt.mul hcx
  apply (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr
  simp only [sq, weighted_mul hp]
  exact hx.integrable_weighted_mul hx hc hcx hcx hb

private theorem weighted_inner (hp : ∀ t, 0 < c t)
    (hx : MemLp (weighted c x) 2 volume) (hy : MemLp (weighted c y) 2 volume) :
    ⟪hx.toLp _, hy.toLp _⟫ = ∫ t, c t * x t * y t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with t htx hty
  rw [Real.inner_apply, htx, hty, weighted_mul hp]

private theorem countable_of_orthogonal {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SecondCountableTopology H] (F : ι → H)
    (hp : ∀ i, 0 < ⟪F i, F i⟫) (ho : ∀ i j, i ≠ j → ⟪F i, F j⟫ = 0) :
    Countable ι := by
  have hi : Function.Injective F := by
    intro i j he
    by_contra h
    have hh := ho i j h
    rw [he] at hh
    exact (hp j).ne' hh
  have hd : IsDiscrete (range F) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro _ ⟨i, rfl⟩
    refine ⟨{z | 0 < ⟪F i, z⟫}, isOpen_lt continuous_const
      (continuous_const.inner continuous_id), ?_⟩
    ext z
    constructor
    · rintro ⟨hz, j, rfl⟩
      by_cases h : i = j
      · exact h ▸ rfl
      · exact False.elim ((show 0 < ⟪F i, F j⟫ from hz).ne' (ho i j h))
    · rintro rfl
      exact ⟨hp i, mem_range_self i⟩
  have : Countable (range F) :=
    countable_coe_iff.mpr (IsLindelof.of_coe.countable_of_isDiscrete hd)
  exact (rangeFactorization_injective.mpr hi).countable

/-- With the active trajectory fixed, only countably many spectator
frequencies can have a nonzero solution decaying at both ends. -/
theorem exceptional_countable (hc : Continuous c) (hp : ∀ t, 0 < c t)
    (hb : ∃ C, ∀ t, |c t| ≤ C) : (exceptional c).Countable := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let I := exceptional c
  have hw (i : I) := i.property.2
  choose X V h using hw
  have hm (i : I) := (h i).2.1.memLp_weighted hc (h i).1.continuous_x hp hb
  let F : I → Lp ℝ 2 (volume : Measure ℝ) := fun i => (hm i).toLp _
  apply countable_coe_iff.mp
  apply countable_of_orthogonal F
  · intro i
    rw [show F i = (hm i).toLp _ from rfl, weighted_inner hp]
    have hcx := (h i).1.continuous_x
    have hx := (h i).2.1
    obtain ⟨t, ht⟩ := (h i).2.2.2
    refine integral_pos_of_integrable_nonneg_ne_zero ((hc.mul hcx).mul hcx)
      (hx.integrable_weighted_mul hx hc hcx hcx hb) ?_ (x := t)
      (mul_ne_zero (mul_ne_zero (hp t).ne' ht) ht)
    intro u
    change 0 ≤ c u * X i u * X i u
    rw [mul_assoc]
    exact mul_nonneg (hp u).le (mul_self_nonneg _)
  · intro i j hne
    change ⟪(hm i).toLp _, (hm j).toLp _⟫ = 0
    rw [weighted_inner hp]
    exact orthogonal hc hb i.property.1 j.property.1 (fun e => hne (Subtype.ext e))
      (h i).1 (h j).1 (h i).2.1 (h i).2.2.1 (h j).2.1 (h j).2.2.1

/-! ## Compact path sets and the Borel graph of the exceptional set -/

/-- Bounds on both height and modulus of continuity. The compact-open
topology gives continuous evaluation on the product with physical time. -/
private def paths (n : ℕ) : Set C(ℝ, ℝ) :=
  {f | (∀ t, |f t| ≤ (n : ℝ) * (1 + t ^ 2)⁻¹) ∧ LipschitzWith n f}

private theorem paths_compact (n : ℕ) : IsCompact (paths n) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' paths n =
        {f : ℝ → ℝ | (∀ t, |f t| ≤ (n : ℝ) * (1 + t ^ 2)⁻¹) ∧ LipschitzWith n f} := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · rintro ⟨hb, hl⟩
        exact ⟨⟨f, hl.continuous⟩, ⟨hb, hl⟩, rfl⟩
    rw [he]
    refine (isCompact_univ_pi fun _ : ℝ =>
        (isCompact_Icc (a := -(n : ℝ)) (b := n))).of_isClosed_subset ?_ ?_
    · rw [ofPred_and, ofPred_forall]
      apply IsClosed.inter
      · exact isClosed_iInter fun t => isClosed_le (continuous_apply t).abs continuous_const
      · simp only [lipschitzWith_iff_dist_le_mul, ofPred_forall]
        exact isClosed_iInter fun a => isClosed_iInter fun b =>
          isClosed_le ((continuous_apply a).dist (continuous_apply b)) continuous_const
    · rintro f ⟨hf, -⟩ t _
      exact abs_le.mp ((hf t).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]))))
  · exact (LipschitzWith.uniformEquicontinuous (fun p : ↥(paths n) => ⇑p.1) n
      (fun p => p.2.2)).equicontinuous

private theorem Decays.exists_path (hx : Decays x) {g : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt x (g t) t) (hb : ∃ C, ∀ t, |g t| ≤ C) :
    ∃ n : ℕ, ∃ p : ↥(paths n), ⇑p.1 = x := by
  obtain ⟨M, _, hM⟩ := hx
  obtain ⟨C, hC⟩ := hb
  obtain ⟨n, hn⟩ := exists_nat_gt (max M C)
  have hl : LipschitzWith n x := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t => (hg t).differentiableAt) ?_
    intro t
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast, coe_nnNorm, Real.norm_eq_abs, (hg t).deriv]
    exact (hC t).trans ((le_max_right M C).trans hn.le)
  refine ⟨n, ⟨⟨x, hl.continuous⟩, fun t => (hM t).trans ?_, hl⟩, rfl⟩
  exact mul_le_mul_of_nonneg_right ((le_max_left M C).trans hn.le) (by positivity)

private theorem equations_iff_integral (hc : Continuous c)
    (hx : Continuous x) (hv : Continuous v) :
    Solves c ρ x v ↔ ∀ t : ℝ,
      (∫ u in (0 : ℝ)..t, ρ * v u) = x t - x 0 ∧
      (∫ u in (0 : ℝ)..t, -ρ * c u * x u) = v t - v 0 := by
  have h₁ : Continuous (fun u => ρ * v u) := continuous_const.mul hv
  have h₂ : Continuous (fun u => -ρ * c u * x u) := (continuous_const.mul hc).mul hx
  constructor
  · intro h t
    exact ⟨intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (h u).1)
        (h₁.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (h u).2)
        (h₂.intervalIntegrable _ _)⟩
  · intro h t
    constructor
    · apply (hasDerivAt_sub_const_iff (x 0)).mp
      exact (intervalIntegral.integral_hasDerivAt_right (h₁.intervalIntegrable 0 t)
        (h₁.stronglyMeasurableAtFilter _ _) h₁.continuousAt).congr_of_eventuallyEq
          (.of_forall fun s => (h s).1.symm)
    · apply (hasDerivAt_sub_const_iff (v 0)).mp
      exact (intervalIntegral.integral_hasDerivAt_right (h₂.intervalIntegrable 0 t)
        (h₂.stronglyMeasurableAtFilter _ _) h₂.continuousAt).congr_of_eventuallyEq
          (.of_forall fun s => (h s).2.symm)

variable {A : Type*} [TopologicalSpace A]

/-- ODE constraints on continuous paths define a closed set. -/
theorem isClosed_solves {C : A → ℝ → ℝ} {r : A → ℝ}
    {X V : A → C(ℝ, ℝ)} (hc : Continuous (Function.uncurry C)) (hr : Continuous r)
    (hx : Continuous X) (hv : Continuous V) :
    IsClosed {a | Solves (C a) (r a) (X a) (V a)} := by
  have h₁ : Continuous (Function.uncurry (fun a u => r a * V a u)) :=
    (hr.comp continuous_fst).mul ((hv.comp continuous_fst).eval continuous_snd)
  have h₂ : Continuous (Function.uncurry (fun a u => -r a * C a u * X a u)) :=
    ((hr.comp continuous_fst).neg.mul hc).mul ((hx.comp continuous_fst).eval continuous_snd)
  simp only [fun a => equations_iff_integral (hc.uncurry_left a) (X a).continuous
    (V a).continuous (ρ := r a), ofPred_forall, ofPred_and]
  apply isClosed_iInter
  intro t
  apply IsClosed.inter
  · exact isClosed_eq (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h₁ 0 t) ((hx.eval continuous_const).sub (hx.eval continuous_const))
  · exact isClosed_eq (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h₂ 0 t) ((hv.eval continuous_const).sub (hv.eval continuous_const))

/-- The candidate paths are compact at any fixed envelope and Lipschitz
constants. A nonzero position is detected at a rational time. -/
private def locus (C : A → ℝ → ℝ) (r : A → ℝ) (n m k : ℕ) (q : ℚ) : Set A :=
  Prod.fst '' {z : A × ↥(paths n) × ↥(paths m) |
    Solves (C z.1) (r z.1) z.2.1.1 z.2.2.1 ∧ 1 / ((k : ℝ) + 1) ≤ |z.2.1.1 q|}

private theorem isClosed_locus {C : A → ℝ → ℝ} {r : A → ℝ}
    (hc : Continuous (Function.uncurry C)) (hr : Continuous r)
    (n m k : ℕ) (q : ℚ) : IsClosed (locus C r n m k q) := by
  have : CompactSpace ↥(paths n) := isCompact_iff_compactSpace.mp (paths_compact n)
  have : CompactSpace ↥(paths m) := isCompact_iff_compactSpace.mp (paths_compact m)
  apply isClosedMap_fst_of_compactSpace
  rw [ofPred_and]
  apply IsClosed.inter
  · apply isClosed_solves (A := A × ↥(paths n) × ↥(paths m)) (C := C ∘ Prod.fst) (r := r ∘ Prod.fst)
      (X := fun z => z.2.1.1) (V := fun z => z.2.2.1)
    · exact hc.comp (continuous_fst.fst.prodMk continuous_snd)
    · exact hr.comp continuous_fst
    · exact continuous_subtypeVal.comp continuous_snd.fst
    · exact continuous_subtypeVal.comp continuous_snd.snd
  · exact isClosed_le continuous_const
      (((continuous_subtypeVal.comp continuous_snd.fst).eval continuous_const).abs)

private theorem exceptional_iff (hb : ∃ C, ∀ t, |c t| ≤ C) :
    ρ ∈ exceptional c ↔ 0 < ρ ∧ ∃ (n m k : ℕ) (q : ℚ) (p : ↥(paths n)) (z : ↥(paths m)),
      Solves c ρ p.1 z.1 ∧ 1 / ((k : ℝ) + 1) ≤ |p.1 q| := by
  constructor
  · rintro ⟨hρ, x, v, hs, hx, hv, t, ht⟩
    obtain ⟨C, hC⟩ := hb
    have hC0 := (abs_nonneg _).trans (hC 0)
    obtain ⟨X, hX, hxB⟩ := hx.bounded
    obtain ⟨V, hV, hvB⟩ := hv.bounded
    have hxb : ∃ K, ∀ t, |ρ * v t| ≤ K := by
      refine ⟨|ρ| * V, fun u => ?_⟩
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvB u) (abs_nonneg _)
    have hvb : ∃ K, ∀ t, |-ρ * c t * x t| ≤ K := by
      refine ⟨|ρ| * C * X, fun u => ?_⟩
      rw [abs_mul, abs_mul, abs_neg]
      gcongr
      · exact hC u
      · exact hxB u
    obtain ⟨n, p, hp⟩ := hx.exists_path (fun u => (hs u).1) hxb
    obtain ⟨m, z, hz⟩ := hv.exists_path (fun u => (hs u).2) hvb
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hs.continuous_x.abs) ⟨t, abs_pos.mpr ht⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < |x q| from hq)
    refine ⟨hρ, n, m, k, q, p, z, ?_⟩
    rw [hp, hz]
    exact ⟨hs, hk.le⟩
  · rintro ⟨hρ, n, m, k, q, p, z, hs, hk⟩
    exact ⟨hρ, p.1, z.1, hs, ⟨n, Nat.cast_nonneg _, p.2.1⟩,
      ⟨m, Nat.cast_nonneg _, z.2.1⟩, q, abs_pos.mp (lt_of_lt_of_le (by positivity) hk)⟩

/-- For continuous finite-time coefficients and continuously varying frequency,
the exceptional relation is Borel. No uniform bound over the parameter space
is required. -/
theorem measurableSet_exceptional [MeasurableSpace A] [OpensMeasurableSpace A]
    {c : A → ℝ → ℝ} {ρ : A → ℝ} (hc : Continuous (Function.uncurry c))
    (hb : ∀ a, ∃ C, ∀ t, |c a t| ≤ C) (hρ : Continuous ρ) :
    MeasurableSet {a | ρ a ∈ exceptional (c a)} := by
  have he : {a | ρ a ∈ exceptional (c a)} = {a | 0 < ρ a} ∩
      ⋃ n, ⋃ m, ⋃ k, ⋃ q, locus c ρ n m k q := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, exceptional_iff (hb a)]
    constructor
    · rintro ⟨ha, n, m, k, q, p, z, h⟩
      exact ⟨ha, n, m, k, q, (a, p, z), h, rfl⟩
    · rintro ⟨ha, n, m, k, q, ⟨b, p, z⟩, h, hba⟩
      change b = a at hba
      subst b
      exact ⟨ha, n, m, k, q, p, z, h⟩
  rw [he]
  exact (isOpen_lt continuous_const hρ).measurableSet.inter
    (.iUnion fun n => .iUnion fun m => .iUnion fun k => .iUnion fun q =>
      (isClosed_locus hc hρ n m k q).measurableSet)

/-! ## From return samples to physical time -/

/-- The passive propagator obeys the same upper estimate for either
time orientation, with no derivative of the coefficient required. -/
theorem Solves.arc_bound (h : Solves c ρ x v) {C : ℝ} (hc : ∀ t, |c t| ≤ C)
    (s t : ℝ) : ‖(x t, v t)‖ ≤
      ‖(x s, v s)‖ * Real.exp (|t - s| * (|ρ| * max 1 C)) := by
  let p (u : ℝ) := s + (t - s) * u
  let y (u : ℝ) := (x u, v u)
  let w (u : ℝ) := (ρ * v u, -ρ * c u * x u)
  have hd (u : ℝ) : HasDerivAt (y ∘ p) ((t - s) • w (p u)) u := by
    have hp : HasDerivAt p (t - s) u := by
      simpa [p] using (((hasDerivAt_id' u).const_mul (t - s)).const_add s)
    exact ((h (p u)).1.prodMk (h (p u)).2).scomp u hp
  have hw (u : ℝ) : ‖w u‖ ≤ (|ρ| * max 1 C) * ‖y u‖ := by
    simp only [w, y, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_neg]
    apply max_le
    · have hρ : |ρ| ≤ |ρ| * max 1 C :=
        le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _)
      exact mul_le_mul hρ (le_max_right _ _) (abs_nonneg _) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left ((hc u).trans (le_max_right _ _))
        (abs_nonneg _)) (le_max_left _ _) (abs_nonneg _) (by positivity)
  have hh : Continuous (y ∘ p) :=
    continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hb (u : ℝ) (_ : u ∈ Ico (0 : ℝ) 1) :
      ‖(t - s) • w (p u)‖ ≤ |t - s| * (|ρ| * max 1 C) * ‖(y ∘ p) u‖ + 0 := by
    rw [add_zero, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw (p u)) (abs_nonneg _)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hh.continuousOn
    (fun u _ => (hd u).hasDerivWithinAt) (le_refl _) hb 1 (by simp)
  simpa [gronwallBound_ε0, p, y] using hgr

/-- A geometric estimate in the number of marked returns, in the physical
two coordinates. The constants on opposite ends may be different. -/
def ReturnDecay (x v : ℝ → ℝ) (τ : ℕ → ℝ) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, ‖(x (τ n), v (τ n))‖ ≤ C * q ^ n

private theorem crossing {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    {t : ℝ} (ht : u 0 ≤ t) : ∃ n, u n ≤ t ∧ t ≤ u (n + 1) := by
  have h : ∃ n, t < u n := (hu.eventually (eventually_gt_atTop t)).exists
  have hn : Nat.find h ≠ 0 := by
    intro he
    have := Nat.find_spec h
    rw [he] at this
    exact ht.not_gt this
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h₁ := Nat.find_min h (m := n) (by rw [he]; exact Nat.lt_succ_self _)
  have h₂ := Nat.find_spec h
  rw [he] at h₂
  exact ⟨n, le_of_not_gt h₁, h₂.le⟩

private theorem time_size {τ : ℕ → ℝ} {D H : ℝ} (h₀ : |τ 0| ≤ H)
    (hD : ∀ n, |τ (n + 1) - τ n| ≤ D) (n : ℕ) :
    |τ n| ≤ H + D * (n : ℝ) := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    simp only [Nat.cast_succ]
    have h := abs_add_le (τ (n + 1) - τ n) (τ n)
    rw [sub_add_cancel] at h
    linarith [hD n]

private theorem sample {L R : ℕ → ℝ} {D H M q : ℝ}
    (hL : Tendsto L atTop atBot) (hR : Tendsto R atTop atTop)
    (hL₀ : |L 0| ≤ H) (hR₀ : |R 0| ≤ H)
    (hD₀ : |R 0 - L 0| ≤ D)
    (hDL : ∀ n, |L (n + 1) - L n| ≤ D) (hDR : ∀ n, |R (n + 1) - R n| ≤ D)
    (hxl : ∀ n, ‖(x (L n), v (L n))‖ ≤ M * q ^ n)
    (hxr : ∀ n, ‖(x (R n), v (R n))‖ ≤ M * q ^ n) (t : ℝ) :
    ∃ (s : ℝ) (n : ℕ), |t - s| ≤ D ∧ |s| ≤ H + D * n ∧
        ‖(x s, v s)‖ ≤ M * q ^ n := by
  rcases le_total t (L 0) with ht | ht
  · obtain ⟨n, hn, ht'⟩ := crossing (tendsto_neg_atBot_atTop.comp hL) (neg_le_neg ht)
    have hn' := neg_le_neg_iff.mp hn
    have ht'' := neg_le_neg_iff.mp ht'
    refine ⟨L n, n, ?_, time_size hL₀ hDL n, hxl n⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hn')]
    linarith [(abs_le.mp (hDL n)).1]
  rcases le_total t (R 0) with hr | hr
  · refine ⟨L 0, 0, ?_, by simpa using hL₀, hxl 0⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith [(abs_le.mp hD₀).2]
  · obtain ⟨n, hn, ht'⟩ := crossing hR hr
    refine ⟨R n, n, ?_, time_size hR₀ hDR n, hxr n⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hn)]
    linarith [(abs_le.mp (hDR n)).2]

/-- Bounded flight lengths convert geometric decay at marked cuts to
exponential decay on the full real orbit, including the central flight. -/
theorem Solves.exponential_of_return_decay (hs : Solves c ρ x v)
    (hb : ∃ C, ∀ t, |c t| ≤ C) {L R : ℕ → ℝ}
    (hL : Tendsto L atTop atBot) (hR : Tendsto R atTop atTop)
    (bL : ∃ B, ∀ n, |L (n + 1) - L n| ≤ B) (bR : ∃ B, ∀ n, |R (n + 1) - R n| ≤ B)
    (dL : ReturnDecay x v L) (dR : ReturnDecay x v R) :
    ∃ A μ : ℝ, 0 ≤ A ∧ 0 < μ ∧ ∀ t, ‖(x t, v t)‖ ≤ A * Real.exp (-μ * |t|) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨BL, hBL⟩ := bL
  obtain ⟨BR, hBR⟩ := bR
  obtain ⟨ML, qL, hML, hqL, hqL', hxl⟩ := dL
  obtain ⟨MR, qR, hMR, hqR, hqR', hxr⟩ := dR
  let D := max 1 (max |R 0 - L 0| (max BL BR))
  let H := max |L 0| |R 0|
  let M := max ML MR
  let K := |ρ| * max 1 C
  obtain ⟨q, hq, hq'⟩ := exists_between (max_lt hqL' hqR')
  have hq₀ := hqL.trans_lt ((le_max_left _ _).trans_lt hq)
  have hM : 0 ≤ M := hML.trans (le_max_left _ _)
  have hK : 0 ≤ K := by unfold K; positivity
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hD₀ : |R 0 - L 0| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDL (n) : |L (n + 1) - L n| ≤ D :=
    (hBL n).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDR (n) : |R (n + 1) - R n| ≤ D :=
    (hBR n).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hxl' (n) : ‖(x (L n), v (L n))‖ ≤ M * q ^ n :=
    (hxl n).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ hqL ((le_max_left _ _).trans hq.le) _) (by positivity) hM)
  have hxr' (n) : ‖(x (R n), v (R n))‖ ≤ M * q ^ n :=
    (hxr n).trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ hqR ((le_max_right _ _).trans hq.le) _) (by positivity) hM)
  let μ := -Real.log q / D
  have hμ : 0 < μ := div_pos (neg_pos.mpr (Real.log_neg hq₀ hq')) hD
  have hlog : Real.log q = -μ * D := by
    unfold μ
    field_simp
  refine ⟨M * Real.exp (D * K + μ * (D + H)), μ, by positivity, hμ, fun t => ?_⟩
  obtain ⟨s, n, hts, hsn, hxs⟩ := sample hL hR (le_max_left _ _)
    (le_max_right _ _) hD₀ hDL hDR hxl' hxr' t
  have ht : |t| ≤ D + H + D * n := by
    have hu := abs_add_le (t - s) s
    rw [sub_add_cancel] at hu
    unfold H
    linarith
  calc
    ‖(x t, v t)‖ ≤ ‖(x s, v s)‖ * Real.exp (|t - s| * K) := hs.arc_bound hC s t
    _ ≤ M * q ^ n * Real.exp (D * K) := by gcongr
    _ = M * Real.exp (↑n * Real.log q + D * K) := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hq₀, mul_assoc]
    _ ≤ M * Real.exp (D * K + μ * (D + H)) * Real.exp (-μ * |t|) := by
      rw [mul_assoc, ← Real.exp_add, hlog]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left ht hμ.le])) hM

/-- This is the obstruction at a pair of consecutive hyperbolic stays
separated by a flight. A common decaying solution forces an excluded frequency. -/
theorem mem_exceptional_of_return_decay (hρ : 0 < ρ) (hs : Solves c ρ x v)
    (hb : ∃ C, ∀ t, |c t| ≤ C) {L R : ℕ → ℝ}
    (hL : Tendsto L atTop atBot) (hR : Tendsto R atTop atTop)
    (bL : ∃ B, ∀ n, |L (n + 1) - L n| ≤ B) (bR : ∃ B, ∀ n, |R (n + 1) - R n| ≤ B)
    (dL : ReturnDecay x v L) (dR : ReturnDecay x v R)
    (hn : ∃ t, x t ≠ 0 ∨ v t ≠ 0) : ρ ∈ exceptional c := by
  obtain ⟨A, μ, hA, hμ, h⟩ := hs.exponential_of_return_decay hb hL hR bL bR dL dR
  exact mem_exceptional_of_exponential hρ hs hA hμ
    (fun t => by simpa using (norm_fst_le _).trans (h t))
    (fun t => by simpa using (norm_snd_le _).trans (h t)) hn

end Kirchhoff.Cascade.BoundStates
