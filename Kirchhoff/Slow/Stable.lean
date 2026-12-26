module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

open Filter Topology Asymptotics Metric BoundedContinuousFunction
open scoped ContDiff
namespace Kirchhoff.Slow.Stable

/-!
# Stable curve for the limiting period map

The expanding coordinate is solved backwards one step, leaving an operator of
norm strictly less than one on bounded paths at the origin. The implicit
function theorem therefore gives a smooth branch in the stable coordinate.
-/

section Superposition

variable {ι E V : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
  [NormedAddCommGroup E] [ProperSpace E]
  [NormedAddCommGroup V]

/-- Pointwise composition on bounded sequences with finite-dimensional input. -/
def lift {F : E → V} (hF : Continuous F) (z : ι →ᵇ E) : ι →ᵇ V :=
  let h := (isCompact_closedBall (0 : E) ‖z‖).exists_bound_of_continuousOn hF.continuousOn
  ofNormedAddCommGroupDiscrete (fun i => F (z i)) h.choose fun i =>
    h.choose_spec (z i) (by simpa [mem_closedBall] using z.norm_coe_le_norm i)

@[simp] theorem lift_apply {F : E → V} (hF : Continuous F) (z : ι →ᵇ E) (i : ι) :
    lift hF z i = F (z i) := rfl

theorem uniform_radius {F : E → V} (hF : Continuous F)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : E), ‖x‖ ≤ R → ∀ y ∈ ball x δ, ‖F y - F x‖ ≤ ε := by
  have h := (isCompact_closedBall (0 : E) (R+1)).uniformContinuousOn_of_continuous
    hF.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp h ε hε
  refine ⟨min 1 δ, lt_min one_pos hδ, ?_⟩
  intro x hx y hy
  rw [mem_ball, lt_min_iff] at hy
  have hy' : y ∈ closedBall (0:E) (R + 1) := by
    rw [mem_closedBall, dist_zero_right]
    have hh := norm_le_norm_add_norm_sub x y
    rw [norm_sub_rev, ← dist_eq_norm] at hh
    linarith [hy.1]
  rw [← dist_eq_norm]
  exact (hd y hy' x (by simp [mem_closedBall]; linarith) hy.2).le

theorem continuous_lift {F : E → V} (hF : Continuous F) :
    Continuous (lift (ι := ι) hF) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := uniform_radius hF ‖z‖ (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro w hw
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro i
  exact hd (z i) (z.norm_coe_le_norm i) (w i) ((dist_coe_le_dist i).trans_lt hw)

variable [NormedSpace ℝ E] [NormedSpace ℝ V]

/-- Multiplication by a bounded field of linear maps. -/
def diagonal (A : ι →ᵇ (E →L[ℝ] V)) : (ι →ᵇ E) →L[ℝ] (ι →ᵇ V) :=
  LinearMap.mkContinuous {
    toFun := fun z => ofNormedAddCommGroupDiscrete (fun i => A i (z i)) (‖A‖ * ‖z‖)
      fun i => (A i).le_opNorm_of_le (z.norm_coe_le_norm i) |>.trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm i) (norm_nonneg _))
    map_add' := by
      intro x y
      ext i
      exact map_add (A i) (x i) (y i)
    map_smul' := by
      intro c x
      ext i
      exact map_smul (A i) c (x i)
  } ‖A‖ (by
      intro z
      apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg z))).mpr
      intro i
      exact (A i).le_opNorm_of_le (z.norm_coe_le_norm i) |>.trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm i) (norm_nonneg _)))

omit [ProperSpace E] in
@[simp] theorem diagonal_apply (A : ι →ᵇ (E →L[ℝ] V)) (z : ι →ᵇ E) (i : ι) :
    diagonal A z i = A i (z i) := rfl

omit [ProperSpace E] in
theorem continuous_diagonal :
    Continuous (diagonal (ι := ι) (E := E) (V := V)) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro B hB
  erw [dist_eq_norm B A] at hB
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (B - A)) ?_) hB
  intro z
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  exact ((B - A) i).le_opNorm_of_le (z.norm_coe_le_norm i) |>.trans
    (mul_le_mul_of_nonneg_right ((B - A).norm_coe_le_norm i) (norm_nonneg _))

theorem hasFDerivAt_lift {F : E → V} (hF : ContDiff ℝ 1 F) (z : ι →ᵇ E) :
    HasFDerivAt (lift hF.continuous)
      (diagonal (lift (hF.continuous_fderiv one_ne_zero) z)) z := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := uniform_radius (hF.continuous_fderiv one_ne_zero) ‖z‖ hε
  filter_upwards [ball_mem_nhds z hδ] with w hw
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro i
  have hh : w i ∈ ball (z i) δ := (dist_coe_le_dist i).trans_lt hw
  exact ((convex_ball (z i) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun p _ => hF.differentiable one_ne_zero p) (hd (z i) (z.norm_coe_le_norm i))
    (mem_ball_self hδ) hh).trans (mul_le_mul_of_nonneg_left ((w - z).norm_coe_le_norm i) hε.le)

theorem contDiff_lift {F : E → V} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (lift (ι := ι) hF.continuous) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨_, continuous_diagonal.comp (continuous_lift (hF.continuous_fderiv one_ne_zero)),
      hasFDerivAt_lift hF⟩

end Superposition


abbrev Plane := ℝ × ℝ
abbrev Path := ℕ →ᵇ Plane

section Branch

/-- Mixed forward and backward equations. The second coordinate at zero is prescribed.
The first coordinate at each step uses its successor. -/
private def row (u : ℝ) (p : (ℝ × Path) × Path) (n : ℕ) : Plane :=
  ((p.1.2 n).1 + u⁻¹ * ((p.1.2 (n+1)).1 - (p.2 n).1),
   match n with
   | 0 => p.1.1
   | k+1 => (p.2 k).2)

private theorem row_bound (u : ℝ) (p : (ℝ × Path) × Path) (n : ℕ) :
    ‖row u p n‖ ≤ (1 + 2 * |u⁻¹|) * ‖p‖ := by
  have hx : ∀ k, ‖(p.1.2 k).1‖ ≤ ‖p‖ := fun k =>
    (norm_fst_le _).trans ((p.1.2.norm_coe_le_norm _).trans
      ((norm_snd_le _).trans (norm_fst_le _)))
  have hy : ∀ k, ‖p.2 k‖ ≤ ‖p‖ := fun k =>
    (p.2.norm_coe_le_norm _).trans (norm_snd_le _)
  rw [Prod.norm_def (row u p n), max_le_iff]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_eq_abs]
    have hsub : ‖(p.1.2 (n+1)).1 - (p.2 n).1‖ ≤ ‖p‖ + ‖p‖ :=
      (norm_sub_le _ _).trans (add_le_add (hx _) ((norm_fst_le _).trans (hy _)))
    refine (add_le_add (hx n) (mul_le_mul_of_nonneg_left hsub (abs_nonneg _))).trans ?_
    exact le_of_eq (by ring)
  · have h : ‖p‖ ≤ (1 + 2 * |u⁻¹|) * ‖p‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
    cases n with
    | zero => exact (norm_fst_le _).trans ((norm_fst_le _).trans h)
    | succ n => exact (norm_snd_le (p.2 n)).trans ((hy n).trans h)

private def assemble (u : ℝ) : ((ℝ × Path) × Path) →L[ℝ] Path :=
  LinearMap.mkContinuous {
    toFun := fun p => ofNormedAddCommGroupDiscrete (row u p) ((1 + 2 * |u⁻¹|) * ‖p‖)
      (row_bound u p)
    map_add' := by
      intro p q
      ext n
      · change (row u (p+q) n).1 = (row u p n).1 + (row u q n).1
        simp [row]
        ring
      · change (row u (p+q) n).2 = (row u p n).2 + (row u q n).2
        cases n <;> rfl
    map_smul' := by
      intro c p
      ext n
      · change (row u (c • p) n).1 = c * (row u p n).1
        simp [row]
        ring
      · change (row u (c • p) n).2 = c * (row u p n).2
        cases n <;> rfl
  } (1 + 2 * |u⁻¹|) (by
      intro p
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      exact row_bound u p)

variable {F : Plane → Plane} {u s : ℝ}

private def update (u : ℝ) (hF : ContDiff ℝ 1 F) (p : ℝ × Path) : Path :=
  assemble u (p, lift hF.continuous p.2)

private def equation (u : ℝ) (hF : ContDiff ℝ 1 F) (p : ℝ × Path) : Path :=
  p.2 - update u hF p

private theorem update_deriv (u : ℝ) (hF : ContDiff ℝ 1 F) (p q : ℝ × Path) :
    fderiv ℝ (update u hF) p q =
    assemble u (q,diagonal (lift (hF.continuous_fderiv one_ne_zero) p.2) q.2) := by
  have h := (assemble u).hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk
      ((hasFDerivAt_lift hF p.2).comp p hasFDerivAt_snd))
  exact DFunLike.congr_fun h.fderiv q

private theorem update_contDiff (u : ℝ) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (update u hF) :=
  (assemble u).contDiff.comp
    (contDiff_id.prodMk ((contDiff_lift hF).comp contDiff_snd))

private theorem equation_contDiff (u : ℝ) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (equation u hF) :=
  contDiff_snd.sub (update_contDiff u hF)

private theorem equation_zero (u : ℝ) (hF : ContDiff ℝ 1 F) (h0 : F 0 = 0) :
    equation u hF 0 = 0 := by
  have hz : lift (ι := ℕ) hF.continuous 0 = 0 := by ext n <;> simp [h0]
  simp [equation, update, hz]
  exact map_zero (assemble u)

private theorem equation_iff (hu : u ≠ 0) (hF : ContDiff ℝ 1 F) (r : ℝ) (z : Path) :
    equation u hF (r,z) = 0 ↔ (z 0).2 = r ∧ ∀ n, z (n+1) = F (z n) := by
  rw [equation, sub_eq_zero]
  change z = update u hF (r,z) ↔ _
  constructor
  · intro h
    refine ⟨congrArg (fun p : Path => (p 0).2) h, ?_⟩
    intro n
    refine Prod.ext ?_ (congrArg (fun p : Path => (p (n+1)).2) h)
    have hn := congrArg (fun p : Path => (p n).1) h
    change (z n).1 = (z n).1 + u⁻¹ * ((z (n+1)).1 - (F (z n)).1) at hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show u⁻¹ * ((z (n+1)).1 - (F (z n)).1) = 0 by linarith)).resolve_left
      (inv_ne_zero hu))
  · rintro ⟨hr, hz⟩
    ext n
    · change (z n).1 = (z n).1 + u⁻¹ * ((z (n+1)).1 - (F (z n)).1)
      rw [hz, sub_self, mul_zero, add_zero]
    · cases n with
      | zero => exact hr
      | succ n =>
        change (z (n+1)).2 = (F (z n)).2
        rw [hz]


/-- The partial derivative in the sequence variable. -/
private def linearUpdate (u : ℝ) (hF : ContDiff ℝ 1 F) (z : Path) : Path →L[ℝ] Path :=
  fderiv ℝ (update u hF) (0,z) ∘L ContinuousLinearMap.inr ℝ ℝ Path

private theorem linearUpdate_apply (u : ℝ) (hF : ContDiff ℝ 1 F) (z w : Path) :
    linearUpdate u hF z w =
    assemble u ((0,w),diagonal (lift (hF.continuous_fderiv one_ne_zero) z) w) :=
  update_deriv u hF (0,z) (0,w)

private theorem linearUpdate_eq (u : ℝ) (hF : ContDiff ℝ 1 F)
    (z w : Path) (hw : ∀ n, w (n+1) = fderiv ℝ F (z n) (w n)) (n : ℕ) :
    linearUpdate u hF z w n = ((w n).1, if n = 0 then 0 else (w n).2) := by
  rw [linearUpdate_apply]
  refine Prod.ext ?_ ?_
  · change (w n).1 + u⁻¹ * ((w (n+1)).1 - (fderiv ℝ F (z n) (w n)).1) = (w n).1
    rw [hw,sub_self,mul_zero,add_zero]
  · cases n with
    | zero => rfl
    | succ n =>
        change (fderiv ℝ F (z n) (w n)).2 = (w (n+1)).2
        rw [hw]

private theorem linearUpdate_zero_bound (hu : 1 < |u|) (hs : |s| < 1)
    (hF : ContDiff ℝ 1 F) (hD : ∀ v, fderiv ℝ F 0 v = (u*v.1, s*v.2)) :
    ‖linearUpdate u hF 0‖ < 1 := by
  have hu' : u ≠ 0 := abs_pos.mp (zero_lt_one.trans hu)
  have hu1 : |u⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hu
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
    (le_sup_of_le_left (abs_nonneg u⁻¹)) ?_) (max_lt hu1 hs)
  intro w
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro n
  rw [linearUpdate_apply, Prod.norm_def, max_le_iff]
  constructor
  · change ‖(w n).1 + u⁻¹ * ((w (n+1)).1 - (fderiv ℝ F 0 (w n)).1)‖ ≤ _
    rw [hD, show (w n).1 + u⁻¹*((w (n+1)).1 - u*(w n).1) = u⁻¹*(w (n+1)).1 by
      field_simp; ring]
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (le_max_left _ _) ((norm_fst_le _).trans (w.norm_coe_le_norm _))
      (norm_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  · cases n with
    | zero =>
        change ‖(0 : ℝ)‖ ≤ _
        rw [norm_zero]
        exact mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (norm_nonneg _)
    | succ n =>
        change ‖(fderiv ℝ F 0 (w n)).2‖ ≤ _
        rw [hD]
        change ‖s * (w n).2‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (le_max_right _ _) ((norm_snd_le _).trans (w.norm_coe_le_norm _))
          (norm_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))

private theorem equation_invertible (u : ℝ) (hF : ContDiff ℝ 1 F)
    (h : ‖linearUpdate u hF 0‖ < 1) :
    (fderiv ℝ (equation u hF) 0 ∘L ContinuousLinearMap.inr ℝ ℝ Path).IsInvertible := by
  obtain ⟨v, hv⟩ := isUnit_one_sub_of_norm_lt_one (x := linearUpdate u hF 0) h
  refine ⟨ContinuousLinearEquiv.ofUnit v, ?_⟩
  change (v : Path →L[ℝ] Path) = _
  rw [hv]
  have hf : fderiv ℝ (equation u hF) 0 =
      ContinuousLinearMap.snd ℝ ℝ Path - fderiv ℝ (update u hF) 0 :=
    (hasFDerivAt_snd.sub (((update_contDiff u hF).differentiable one_ne_zero 0).hasFDerivAt)).fderiv
  rw [hf]
  rfl

private theorem exists_branch (hu : 1 < |u|) (hs : |s| < 1)
    (hF : ContDiff ℝ 1 F) (h0 : F 0 = 0)
    (hD : ∀ v, fderiv ℝ F 0 v = (u*v.1, s*v.2)) :
    ∃ Z : ℝ → Path, Z 0 = 0 ∧ ContDiffAt ℝ 1 Z 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), (Z r 0).2 = r ∧ ∀ n, Z r (n+1) = F (Z r n) := by
  have hu' : u ≠ 0 := abs_pos.mp (zero_lt_one.trans hu)
  have hinv := equation_invertible u hF (linearUpdate_zero_bound hu hs hF hD)
  have hC : ContDiffAt ℝ 1 (equation u hF) 0 := (equation_contDiff u hF).contDiffAt
  refine ⟨hC.implicitFunction one_ne_zero hinv, hC.implicitFunction_apply_self one_ne_zero hinv,
    hC.contDiffAt_implicitFunction one_ne_zero hinv, ?_⟩
  have h := hC.eventually_apply_implicitFunction one_ne_zero hinv
  rw [equation_zero u hF h0] at h
  exact h.mono fun r hr => (equation_iff hu' hF r _).mp hr

end Branch


section Decay

variable {F : Plane → Plane} {u s ρ δ : ℝ}

private def tail (z : Path) (m : ℕ) : Path :=
  ofNormedAddCommGroupDiscrete (fun n => z (m+n)) ‖z‖ (fun _ => z.norm_coe_le_norm _)

private theorem tail_bound (z : Path) (m : ℕ) : ‖tail z m‖ ≤ ‖z‖ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr fun _ => z.norm_coe_le_norm _

private theorem geometric (z : Path) (hρ : 0 ≤ ρ)
    (h : ∀ m, ‖tail z (m+1)‖ ≤ ρ * ‖tail z m‖) (n : ℕ) : ‖z n‖ ≤ ρ ^ n * ‖z‖ := by
  have aux : ∀ m, ‖tail z m‖ ≤ ρ ^ m * ‖z‖ := by
    intro m
    induction m with
    | zero => simpa using tail_bound z 0
    | succ m ih =>
      exact (h m).trans ((mul_le_mul_of_nonneg_left ih hρ).trans
        (le_of_eq (by rw [pow_succ', mul_assoc])))
  exact ((tail z n).norm_coe_le_norm 0).trans (aux n)

private theorem control (u : ℝ) (hF : ContDiff ℝ 1 F) (h0 : F 0 = 0)
    (h : ‖linearUpdate u hF 0‖ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : Path, ‖z‖ < δ →
      ‖linearUpdate u hF z‖ ≤ ρ ∧ ‖update u hF (0,z)‖ ≤ ρ * ‖z‖ := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between h
  have hC : Continuous (linearUpdate u hF) :=
    (((update_contDiff u hF).continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hCn : Continuous fun z => ‖linearUpdate u hF z‖ := Continuous.norm (f := linearUpdate u hF) hC
  have he : ∀ᶠ z in 𝓝 (0 : Path), ‖linearUpdate u hF z‖ < ρ :=
    hCn.continuousAt (Iio_mem_nhds hρ)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  have hb : ∀ z ∈ ball (0:Path) δ, ‖linearUpdate u hF z‖ ≤ ρ :=
    fun _ hz => (hd hz).le
  have hf : ∀ z : Path, HasFDerivAt (fun y => update u hF (0,y)) (linearUpdate u hF z) z :=
    fun z => (((update_contDiff u hF).differentiable one_ne_zero (0,z)).hasFDerivAt).comp
      z (ContinuousLinearMap.inr ℝ ℝ Path).hasFDerivAt
  refine ⟨ρ, (norm_nonneg (linearUpdate u hF 0)).trans_lt hρ, hρ', δ, hδ, ?_⟩
  intro z hz
  have hz' : z ∈ ball (0:Path) δ := by simpa [mem_ball] using hz
  refine ⟨hb z hz', ?_⟩
  have hzero : update u hF (0,0) = 0 := by
    have ha := equation_zero u hF h0
    change (0:Path) - update u hF (0,0) = 0 at ha
    exact (sub_eq_zero.mp ha).symm
  have hh := (convex_ball (0:Path) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t _ => (hf t).hasFDerivWithinAt) hb (mem_ball_self hδ) hz'
  simpa only [hzero, sub_zero] using hh

private theorem orbit_geometric (u : ℝ) (hF : ContDiff ℝ 1 F) (hρ : 0 ≤ ρ)
    (hU : ∀ z : Path, ‖z‖ < δ → ‖update u hF (0,z)‖ ≤ ρ * ‖z‖)
    (z : Path) (hz : ‖z‖ < δ) (horb : ∀ n, z (n+1) = F (z n)) :
    ∀ n, ‖z n‖ ≤ ρ ^ n * ‖z‖ := by
  apply geometric z hρ
  intro m
  refine le_trans ?_ (hU _ ((tail_bound z m).trans_lt hz))
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro n
  have hh : ∀ i, tail z m (i+1) = F (tail z m i) := by
    intro i
    change z (m+(i+1)) = F (z (m+i))
    rw [← Nat.add_assoc, horb]
  have heq : tail z (m+1) n = update u hF (0,tail z m) (n+1) := by
    have hm : tail z (m+1) n = tail z m (n+1) := by
      change z (m+1+n) = z (m+(n+1))
      congr 1; omega
    rw [hm]
    refine Prod.ext ?_ ?_
    · change _ = (tail z m (n+1)).1 +
        u⁻¹ * ((tail z m (n+1+1)).1 - (F (tail z m (n+1))).1)
      rw [hh (n+1), sub_self, mul_zero, add_zero]
    · change _ = (F (tail z m n)).2
      rw [hh]
  rw [heq]
  exact norm_coe_le_norm _ _

private theorem variation_geometric (u : ℝ) (hF : ContDiff ℝ 1 F) (hρ : 0 ≤ ρ)
    (hU : ∀ z : Path, ‖z‖ < δ → ‖linearUpdate u hF z‖ ≤ ρ)
    (z : Path) (hz : ‖z‖ < δ)
    (w : Path) (hw : ∀ n, w (n+1) = fderiv ℝ F (z n) (w n)) :
    ∀ n, ‖w n‖ ≤ ρ ^ n * ‖w‖ := by
  apply geometric w hρ
  intro m
  refine le_trans ?_ ((linearUpdate u hF (tail z m)).le_opNorm (tail w m) |>.trans
    (mul_le_mul_of_nonneg_right (hU _ ((tail_bound z m).trans_lt hz)) (norm_nonneg _)))
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro n
  have hh : ∀ i, tail w m (i+1) = fderiv ℝ F (tail z m i) (tail w m i) := by
    intro i
    change w (m+(i+1)) = fderiv ℝ F (z (m+i)) (w (m+i))
    rw [← Nat.add_assoc, hw]
  have heq : tail w (m+1) n = linearUpdate u hF (tail z m) (tail w m) (n+1) := by
    rw [linearUpdate_eq u hF _ _ hh (n+1), ite_eq_right (Nat.succ_ne_zero _), Prod.mk.eta]
    change w (m+1+n) = w (m+(n+1))
    congr 1; omega
  rw [heq]
  exact norm_coe_le_norm _ _

private theorem variation_unique (u : ℝ) (hF : ContDiff ℝ 1 F)
    (z : Path) (hz : ‖linearUpdate u hF z‖ < 1) (w v : Path)
    (hw : ∀ n, w (n+1) = fderiv ℝ F (z n) (w n))
    (hv : ∀ n, v (n+1) = fderiv ℝ F (z n) (v n))
    (h : (w 0).2 = (v 0).2) : w = v := by
  have hfix : linearUpdate u hF z (w - v) = w - v := by
    rw [map_sub]
    ext n
    · simp [linearUpdate_eq u hF z w hw,linearUpdate_eq u hF z v hv]
    · cases n <;> simp [linearUpdate_eq u hF z w hw,linearUpdate_eq u hF z v hv,h]
  by_contra hne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt := ((linearUpdate u hF z).le_opNorm (w - v)).trans_lt
    (mul_lt_of_lt_one_left hp hz)
  rw [hfix] at hlt
  exact lt_irrefl _ hlt

end Decay


section Tangent

variable {F : Plane → Plane} {Z : ℝ → Path} {r u s : ℝ}

/-- First coordinate of the initial point. -/
private def graph (Z : ℝ → Path) (r : ℝ) : ℝ := (Z r 0).1

private theorem graph_contDiff (hZ : ContDiffAt ℝ 1 Z r) : ContDiffAt ℝ 1 (graph Z) r :=
  ((evalCLM (β := Plane) ℝ (0 : ℕ)).contDiff.contDiffAt.comp r hZ).fst

private theorem path_deriv (hF : ContDiff ℝ 1 F) (hZ : ContDiffAt ℝ 1 Z r)
    (he : ∀ᶠ t in 𝓝 r, (Z t 0).2 = t ∧ ∀ n, Z t (n+1) = F (Z t n)) :
    deriv Z r 0 = (deriv (graph Z) r,1) ∧
    ∀ n, deriv Z r (n+1) = fderiv ℝ F (Z r n) (deriv Z r n) := by
  have hz : ∀ n : ℕ, HasDerivAt (fun t => Z t n) (deriv Z r n) r := fun n =>
    (evalCLM (β := Plane) ℝ n).hasFDerivAt.comp_hasDerivAt r
      (hZ.differentiableAt one_ne_zero).hasDerivAt
  constructor
  · have ha := hasFDerivAt_fst.comp_hasDerivAt r (hz 0)
    have hb := hasFDerivAt_snd.comp_hasDerivAt r (hz 0)
    exact Prod.ext ha.deriv.symm ((hb.congr_of_eventuallyEq
      (f₁ := fun x => x) (he.mono fun _ ht => ht.1.symm)).unique (hasDerivAt_id' r))
  · intro n
    have h := ((hF.differentiable one_ne_zero (Z r n)).hasFDerivAt).comp_hasDerivAt r (hz n)
    exact (hz (n+1)).unique (h.congr_of_eventuallyEq (he.mono fun _ ht => ht.2 n))

private theorem graph_deriv_zero (hu : 1 < |u|) (hs : |s| < 1)
    (hF : ContDiff ℝ 1 F) (hD : ∀ v, fderiv ℝ F 0 v = (u*v.1, s*v.2))
    (hZ : ContDiffAt ℝ 1 Z 0) (hz : Z 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), (Z t 0).2 = t ∧ ∀ n, Z t (n+1) = F (Z t n)) :
    HasDerivAt (graph Z) 0 0 := by
  obtain ⟨hinit, hvar⟩ := path_deriv hF hZ he
  rw [hz] at hvar
  let v : Path := ofNormedAddCommGroupDiscrete (fun n => ((0:ℝ),s^n)) 1 (by
    intro n
    rw [Prod.norm_def]
    exact max_le (by simp) (by
      simp only [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hs.le))
  have hv : ∀ n, v (n+1) = fderiv ℝ F ((0:Path) n) (v n) := by
    intro n
    change ((0:ℝ),s^(n+1)) = fderiv ℝ F 0 ((0:ℝ),s^n)
    rw [hD]
    simp [pow_succ']
  have heq := variation_unique u hF 0 (linearUpdate_zero_bound hu hs hF hD)
    (deriv Z 0) v hvar hv (by rw [hinit]; exact (pow_zero s).symm)
  have hzero : deriv (graph Z) 0 = 0 := by
    have h := congrArg Prod.fst hinit.symm
    rw [heq] at h
    exact h
  simpa only [hzero] using ((graph_contDiff hZ).differentiableAt one_ne_zero).hasDerivAt


private theorem tangent_criterion (u : ℝ) (hF : ContDiff ℝ 1 F)
    (z : Path) (hz : ‖linearUpdate u hF z‖ < 1)
    (v : Path) (hv : ∀ n, v (n+1) = fderiv ℝ F (z n) (v n)) (hv0 : (v 0).2 = 1)
    (w : ℕ → Plane) (hw : ∀ n, w (n+1) = fderiv ℝ F (z n) (w n)) :
    (∃ C, ∀ n, ‖w n‖ ≤ C) ↔ (w 0).1 = (v 0).1 * (w 0).2 := by
  let a := (w 0).2
  have ha : ∀ n, (a • v) (n+1) = fderiv ℝ F (z n) ((a • v) n) := by
    intro n
    simp [hv, map_smul]
  constructor
  · rintro ⟨C, hC⟩
    let W := ofNormedAddCommGroupDiscrete w C hC
    have init : (W 0).2 = ((a • v) 0).2 := by simp [hv0, W, a]
    have heq := variation_unique u hF z hz W (a • v) hw ha init
    change (W 0).1 = _
    rw [heq]
    simp [a, mul_comm]
  · intro h
    have heq : ∀ n, w n = (a • v) n := by
      intro n
      induction n with
      | zero => exact Prod.ext (by simp [a,h,mul_comm]) (by simp [a,hv0])
      | succ n ih => rw [hw, ha, ih]
    exact ⟨‖a • v‖, fun n => (heq n).symm ▸ (a • v).norm_coe_le_norm n⟩

end Tangent

/-- Local stable curve at the point `(G r, r)`. The forward orbit and a nonzero
tangent variation decay geometrically. Every bounded forward variation starts
on that same tangent line. -/
structure OnStable (F : Plane → Plane) (G : ℝ → ℝ) (r : ℝ) : Prop where
  regular : ContDiffAt ℝ 1 G r
  converges : Tendsto (fun n : ℕ => F^[n] (G r,r)) atTop (𝓝 0)
  decay : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    (∃ C : ℝ, ∀ n : ℕ, ‖F^[n] (G r,r)‖ ≤ ρ ^ n * C) ∧
    ∀ w : ℕ → Plane, (∀ n, w (n+1) = fderiv ℝ F (F^[n] (G r,r)) (w n)) →
      (∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) → ∃ C : ℝ, ∀ n, ‖w n‖ ≤ ρ ^ n * C
  tangent : ∃ v : ℕ → Plane, v 0 = (deriv G r, 1) ∧
    (∀ n, v (n+1) = fderiv ℝ F (F^[n] (G r,r)) (v n)) ∧ Tendsto v atTop (𝓝 0)
  bounded_iff : ∀ w : ℕ → Plane, (∀ n, w (n+1) = fderiv ℝ F (F^[n] (G r,r)) (w n)) →
    ((∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) ↔ (w 0).1 = deriv G r * (w 0).2)

private theorem geometric_tendsto {ρ C : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    {z : ℕ → Plane} (h : ∀ n, ‖z n‖ ≤ ρ ^ n * C) :
    Tendsto z atTop (𝓝 0) :=
  squeeze_zero_norm h (by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').mul_const C)

/-- Stable curve for the period map. The basis is ordered by the expanding
axis first, then the contracting axis. -/
theorem exists_graph {u s : ℝ} (F : Plane → Plane)
    (hu : 1 < |u|) (hs : |s| < 1) (hF : ContDiff ℝ 1 F) (h0 : F 0 = 0)
    (hD : ∀ v, fderiv ℝ F 0 v = (u*v.1, s*v.2)) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧ HasDerivAt G 0 0 ∧ ContDiffAt ℝ 1 G 0 ∧
      ∀ᶠ r in 𝓝 (0:ℝ), OnStable F G r := by
  obtain ⟨Z,hz,hC,he⟩ := exists_branch hu hs hF h0 hD
  refine ⟨graph Z, by simp [graph,hz], graph_deriv_zero hu hs hF hD hC hz he,
    graph_contDiff hC, ?_⟩
  obtain ⟨ρ,hρ,hρ',δ,hδ,hb⟩ := control u hF h0 (linearUpdate_zero_bound hu hs hF hD)
  have he' : ∀ᶠ r in 𝓝 (0 : ℝ), ‖Z r‖ < δ :=
    hC.continuousAt.norm.eventually_lt continuousAt_const (by simpa [hz])
  filter_upwards [he.eventually_nhds, hC.eventually (by simp), he'] with r hr hCr hzr
  obtain ⟨hinit, horb⟩ := hr.self_of_nhds
  obtain ⟨hv0,hv⟩ := path_deriv hF hCr hr
  have hitt : ∀ n : ℕ, F^[n] (graph Z r,r) = Z r n := by
    intro n
    induction n with
    | zero => exact Prod.ext rfl hinit.symm
    | succ n ih => rw [Function.iterate_succ_apply',ih,horb]
  have decay := orbit_geometric u hF hρ.le (fun z h => (hb z h).2) (Z r) hzr horb
  have vari := variation_geometric u hF hρ.le (fun z h => (hb z h).1) (Z r) hzr
  refine ⟨graph_contDiff hCr, ?_, ⟨ρ,hρ,hρ',?_,?_⟩, ?_, ?_⟩
  · simp only [hitt]
    exact geometric_tendsto hρ hρ' decay
  · exact ⟨‖Z r‖, fun n => by rw [hitt]; exact decay n⟩
  · intro w hw hbd
    simp only [hitt] at hw
    obtain ⟨C,hCw⟩ := hbd
    let W := ofNormedAddCommGroupDiscrete w C hCw
    exact ⟨‖W‖, vari W hw⟩
  · refine ⟨fun n => (deriv Z r) n, hv0, ?_, geometric_tendsto hρ hρ' (vari _ hv)⟩
    simpa only [hitt] using hv
  · intro w hw
    simp only [hitt] at hw
    have h := tangent_criterion u hF (Z r) ((hb _ hzr).1.trans_lt hρ') (deriv Z r) hv
      (by rw [hv0]) w hw
    rw [hv0] at h
    exact h

end Kirchhoff.Slow.Stable
