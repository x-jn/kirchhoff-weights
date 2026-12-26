module

public import Kirchhoff.Slow.Matching

@[expose] public section

/-!
# Variations of the matched orbit

Differentiate each finite block in a direction of the two input sequences.
This yields a pointwise estimate for both linearized residuals. A bounded
solution of the elementary tangent equations gives exactly such a direction.
The estimates need no derivative of an infinite-time limit.
-/

noncomputable section

open Filter Set BoundedContinuousFunction
open scoped Topology

namespace Kirchhoff.Slow.Matching.System

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (S : System Z V)

/-- The actual elementary section map. -/
def hit (ε : ℝ) (i : ℤ) (p : Z × V) : Z × V :=
  (S.A i p.1 + S.Q i p.1 p.2, S.step ε i p.1 p.2)

/-- The two physical coordinates at an elementary hit. -/
def point (ε : ℝ) (x : Pair Z V) (i : ℤ) : Z × V :=
  (x.1 i, S.slowAt ε x i)

theorem solves_iff_hit (ε : ℝ) (x : Pair Z V) :
    S.Solves ε x ↔ ∀ i, S.point ε x (i + 1) = S.hit ε i (S.point ε x i) := by
  simp only [Solves, point, hit, Prod.mk.injEq, forall_and]

def fastDerivative (ε : ℝ) (x : Pair Z V) (i : ℤ) : Z × V →L[ℝ] Z :=
  fderiv ℝ (fun p : Z × V => S.Q i p.1 p.2) (S.point ε x i)

def slowDerivative (ε : ℝ) (x : Pair Z V) (i : ℤ) : Z × V →L[ℝ] V :=
  fderiv ℝ (fun p : Z × V => S.step ε i p.1 p.2) (S.point ε x i)

def jacobian (ε : ℝ) (x : Pair Z V) (i : ℤ) : Z × V →L[ℝ] Z × V :=
  ((S.A i).comp (ContinuousLinearMap.fst ℝ Z V) + S.fastDerivative ε x i).prod
    (S.slowDerivative ε x i)

theorem jacobian_apply (ε : ℝ) (x : Pair Z V) (i : ℤ) (y : Z × V) :
    S.jacobian ε x i y =
      (S.A i y.1 + S.fastDerivative ε x i y, S.slowDerivative ε x i y) := rfl

variable {S} {ε M C₀ L H T K : ℝ} {x : Pair Z V}

namespace LocalBounds

private def repeatFast : Z →L[ℝ] Path Z :=
  ({ toFun := fun x => BoundedContinuousFunction.const ℤ x
     map_add' := fun _ _ => by ext; rfl
     map_smul' := fun _ _ => by ext; rfl } : Z →ₗ[ℝ] Path Z).mkContinuous
       1 (by intro z; simp)

private def injectHit : Z × V →L[ℝ] Path Z × V :=
  (repeatFast.comp (ContinuousLinearMap.fst ℝ Z V)).prod (ContinuousLinearMap.snd ℝ Z V)

private theorem injectHit_norm (p : Z × V) : ‖injectHit p‖ = ‖p‖ := by
  change ‖(BoundedContinuousFunction.const ℤ p.1, p.2)‖ = ‖p‖
  rw [Prod.norm_def, Prod.norm_def]
  simp only [norm_const_eq]

private theorem recoverB (S : System Z V) (i : ℤ) :
    S.B i = S.pull (S.blocks.block i) (S.blocks.offset i) ∘ injectHit := by
  funext p
  simp only [Function.comp_apply, pull, S.blocks.at_offset]
  rfl

variable (h : S.LocalBounds ε M C₀ L H T)
include h

theorem increment_diff (i : ℤ) : Differentiable ℝ (S.B i) := by
  rw [recoverB S i]
  exact (h.increment _ _ (S.blocks.offset_lt i)).diff.comp (injectHit (Z := Z) (V := V)).differentiable

theorem increment_lip (i : ℤ) (p q : Z × V) :
    ‖S.B i p - S.B i q‖ ≤ L * ‖p - q‖ := by
  rw [recoverB S i]
  simpa only [Function.comp_apply, ← map_sub, injectHit_norm] using
    (h.increment _ _ (S.blocks.offset_lt i)).lip (injectHit p) (injectHit q)

theorem smooth_step (i : ℤ) : Differentiable ℝ (fun p : Z × V => S.step ε i p.1 p.2) :=
  differentiable_snd.add ((h.increment_diff i).const_smul ε)

theorem jacobian_spec (hx : Box ε M x) (i : ℤ) :
    HasFDerivAt (S.hit ε i) (S.jacobian ε x i) (S.point ε x i) := by
  have hA := ((S.A i).comp (ContinuousLinearMap.fst ℝ Z V)).hasFDerivAt
    (x := S.point ε x i)
  have hQ := (h.fast_smooth i _ ((x.1.norm_coe_le_norm i).trans hx.1)
    (S.slowAt ε x i)).hasFDerivAt
  exact (hA.add hQ).prodMk ((h.smooth_step i) _).hasFDerivAt

theorem slow_bound (he : 0 ≤ ε) (x : Pair Z V) (i : ℤ) :
    ‖S.slowDerivative ε x i‖ ≤ 1 + ε * L := by
  have hL := h.first
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  apply Eventually.of_forall
  intro q
  let p := S.point ε x i
  change ‖S.step ε i q.1 q.2 - S.step ε i p.1 p.2‖ ≤ (1 + ε * L) * ‖q - p‖
  rw [step, step, add_sub_add_comm, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he, add_mul, one_mul, mul_assoc]
  exact add_le_add (norm_snd_le (q - p)) (mul_le_mul_of_nonneg_left (h.increment_lip i q p) he)

theorem fast_slow_bound (hx : Box ε M x) (i : ℤ) (v : V) :
    ‖S.fastDerivative ε x i (0,v)‖ ≤ C₀ * ε ^ 2 * ‖v‖ := by
  let z := x.1 i
  let u := S.slowAt ε x i
  have hz := (x.1.norm_coe_le_norm i).trans hx.1
  have h₁ := (h.fast_smooth i _ hz u).hasFDerivAt
  have h₂ : HasFDerivAt (fun t => (z,t)) (ContinuousLinearMap.inr ℝ Z V) u :=
    (hasFDerivAt_const z u).prodMk (hasFDerivAt_id u)
  have h₃ : HasFDerivAt (S.Q i z)
      ((S.fastDerivative ε x i).comp (ContinuousLinearMap.inr ℝ Z V)) u :=
    h₁.comp u h₂
  have hb := (fderiv ℝ (S.Q i z) u).le_opNorm v
  have hu := h.fast_η i z hz u
  have hd := hb.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  rw [h₃.fderiv] at hd
  exact hd

end LocalBounds

/-! ## Variations within a block -/

variable (S)

/-- The same start data are used for the homogeneous and inhomogeneous tangent equations.
In the forced equation the datum at the destination index is added. -/
def run (ε : ℝ) (x y : Pair Z V) (b : Path (Z × V)) (k : ℤ) : ℕ → V
  | 0 => y.2 k
  | n + 1 =>
      let i := S.blocks.start k + n
      S.slowDerivative ε x i (y.1 i, run ε x y b k n) + (b (i + 1)).2

def through (ε : ℝ) (x y : Pair Z V) (b : Path (Z × V)) (i : ℤ) : V :=
  S.run ε x y b (S.blocks.block i) (S.blocks.offset i)

def linearFast (ε : ℝ) (x y : Pair Z V) (b : Path (Z × V)) (i : ℤ) : Z :=
  S.fastDerivative ε x i (y.1 i, S.through ε x y b i) + (b (i + 1)).1

def linearSlow (ε : ℝ) (x y : Pair Z V) (b : Path (Z × V)) (k : ℤ) : V :=
  S.run ε x y b k (S.blocks.length k) - S.D k (y.2 k)

def Tangent (ε : ℝ) (x y : Pair Z V) (b : Path (Z × V)) : Prop :=
  (∀ i, y.1 (i + 1) = S.A i (y.1 i) + S.linearFast ε x y b i) ∧
  (∀ k, y.2 (k + 1) = S.D k (y.2 k) + S.linearSlow ε x y b k)

theorem through_at_start (ε : ℝ) (x y : Pair Z V) (b : Path (Z × V)) (k : ℤ) :
    S.through ε x y b (S.blocks.start k) = y.2 k := by
  obtain ⟨hb, ho⟩ := S.blocks.position k (S.blocks.length_pos k)
  simp only [Nat.cast_zero, add_zero] at hb ho
  rw [through, hb, ho, run]

theorem run_sub (ε : ℝ) (x y z : Pair Z V) (b : Path (Z × V))
    (k : ℤ) (n : ℕ) :
    S.run ε x y b k n - S.run ε x z b k n = S.run ε x (y - z) 0 k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, add_sub_add_right_eq_sub, ← map_sub, Prod.mk_sub_mk, ih,
      Prod.fst_sub, sub_apply, FunLike.coe_zero, Pi.zero_apply, Prod.snd_zero, add_zero]

theorem linearFast_sub (ε : ℝ) (x y z : Pair Z V) (b : Path (Z × V)) (i : ℤ) :
    S.linearFast ε x y b i - S.linearFast ε x z b i = S.linearFast ε x (y - z) 0 i := by
  simp only [linearFast, through, add_sub_add_right_eq_sub, ← map_sub, Prod.mk_sub_mk, run_sub,
    Prod.fst_sub, sub_apply, FunLike.coe_zero, Pi.zero_apply, Prod.fst_zero, add_zero]

theorem linearSlow_sub (ε : ℝ) (x y z : Pair Z V) (b : Path (Z × V)) (k : ℤ) :
    S.linearSlow ε x y b k - S.linearSlow ε x z b k = S.linearSlow ε x (y - z) 0 k := by
  rw [linearSlow, linearSlow, linearSlow, sub_sub_sub_comm, S.run_sub,
    Prod.snd_sub, sub_apply, map_sub]

variable {S} {y : Pair Z V} {b : Path (Z × V)}

/-- A retained solution determines all elementary indices and satisfies the
forced linearized equation, including the last step of each block. -/
theorem Tangent.full (ht : S.Tangent ε x y b) (i : ℤ) :
    (y.1 (i + 1), S.through ε x y b (i + 1)) =
      S.jacobian ε x i (y.1 i, S.through ε x y b i) + b (i + 1) := by
  rw [jacobian_apply]
  apply Prod.ext
  · simpa only [linearFast, Prod.fst_add, add_assoc] using ht.1 i
  · change S.through ε x y b (i + 1) = S.slowDerivative ε x i
      (y.1 i, S.through ε x y b i) + (b (i + 1)).2
    have endpoint (k : ℤ) : y.2 (k + 1) = S.run ε x y b k (S.blocks.length k) := by
      rw [ht.2, linearSlow]
      abel
    have within' (k : ℤ) (n : ℕ) (hn : n ≤ S.blocks.length k) :
        S.through ε x y b (S.blocks.start k + n) = S.run ε x y b k n := by
      rcases lt_or_eq_of_le hn with hl | rfl
      · obtain ⟨hb, ho⟩ := S.blocks.position k hl
        rw [through, hb, ho]
      · rw [S.blocks.at_end, through_at_start, endpoint]
    have ha := within' (S.blocks.block i) (S.blocks.offset i + 1) (S.blocks.offset_lt i)
    rw [run, Nat.cast_add, Nat.cast_one, ← add_assoc, S.blocks.at_offset] at ha
    exact ha

/-- Conversely, every full variation with bounded retained coordinates is
recovered exactly by restricting to block starts and propagating. -/
theorem tangent_of_full {η : ℤ → V}
    (hz : ∀ k, η (S.blocks.start k) = y.2 k)
    (hf : ∀ i, (y.1 (i + 1), η (i + 1)) = S.jacobian ε x i (y.1 i, η i) + b (i + 1)) :
    S.Tangent ε x y b ∧ S.through ε x y b = η := by
  have key (k : ℤ) (n : ℕ) : η (S.blocks.start k + n) = S.run ε x y b k n := by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero, hz, run]
    | succ n ih =>
      have ha := congrArg Prod.snd (hf (S.blocks.start k + n))
      rw [Nat.cast_succ, ← add_assoc, run]
      rw [jacobian_apply, ih] at ha
      exact ha
  have he : S.through ε x y b = η := by
    funext i
    have ha := key (S.blocks.block i) (S.blocks.offset i)
    rw [S.blocks.at_offset] at ha
    exact ha.symm
  refine ⟨⟨?_, ?_⟩, he⟩
  · intro i
    have ha := congrArg Prod.fst (hf i)
    rw [linearFast, he]
    simpa only [jacobian_apply, Prod.fst_add, add_assoc] using ha
  · intro k
    have ha := key k (S.blocks.length k)
    rw [S.blocks.at_end, hz] at ha
    rw [linearSlow, ha]
    abel

/-! ## Derivatives of the finite recursions -/

private theorem deriv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z w : Path E) (i : ℤ) :
    HasDerivAt (fun t : ℝ => (z + t • w) i) (w i) 0 := by
  simpa only [one_smul, add_apply, smul_apply] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const (w i)).const_add (z i))

namespace LocalBounds

variable (h : S.LocalBounds ε M C₀ L H T)
include h

/-- Each block is differentiated with its own prescribed initial variation.
The last value is computed before gluing. -/
theorem visit_derivative (hs : S.Solves ε x) (y : Pair Z V) (k : ℤ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => S.visit ε (x + t • y) k n) (S.run ε x y 0 k n) 0 := by
  induction n with
  | zero =>
    exact (deriv_eval x.2 y.2 k).const_add (S.p k)
  | succ n ih =>
    let i := S.blocks.start k + n
    have hc := (deriv_eval x.1 y.1 i).prodMk ih
    have h₀ : S.point ε x i =
        ((x.1 + (0 : ℝ) • y.1) i, S.visit ε (x + (0 : ℝ) • y) k n) := by
      simp only [zero_smul, add_zero, point]
      exact Prod.ext rfl (along (S.at_start ε x) hs.2 k n)
    have hd := ((h.smooth_step i) (S.point ε x i)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hc h₀
    simp only [run, FunLike.coe_zero, Pi.zero_apply, Prod.snd_zero, add_zero, visit_succ]
    exact hd

theorem slowAt_derivative (hs : S.Solves ε x) (y : Pair Z V) (i : ℤ) :
    HasDerivAt (fun t : ℝ => S.slowAt ε (x + t • y) i) (S.through ε x y 0 i) 0 :=
  h.visit_derivative hs y _ _

theorem fastRHS_derivative (hx : Box ε M x) (hs : S.Solves ε x) (y : Pair Z V) (i : ℤ) :
    HasDerivAt (fun t : ℝ => S.fastRHS ε (x + t • y) i) (S.linearFast ε x y 0 i) 0 := by
  have hz := (x.1.norm_coe_le_norm i).trans hx.1
  have hq := (h.fast_smooth i _ hz (S.slowAt ε x i)).hasFDerivAt
  have hc := (deriv_eval x.1 y.1 i).prodMk (h.slowAt_derivative hs y i)
  have hd := hq.comp_hasDerivAt_of_eq 0 hc (by simp)
  simp only [linearFast, FunLike.coe_zero, Pi.zero_apply, Prod.fst_zero, add_zero]
  exact hd

theorem slowRHS_derivative (hs : S.Solves ε x) (y : Pair Z V) (k : ℤ) :
    HasDerivAt (fun t : ℝ => S.slowRHS ε (x + t • y) k) (S.linearSlow ε x y 0 k) 0 := by
  have h₁ := (h.visit_derivative hs y k (S.blocks.length k)).sub_const (S.p (k + 1))
  have h₂ := (S.D k).hasFDerivAt.comp_hasDerivAt 0 (deriv_eval x.2 y.2 k)
  exact h₁.sub h₂

end LocalBounds

/-- The derivative of a finite-dimensional residual is bounded by the
one-dimensional Lipschitz estimate along the input line. -/
private theorem derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {d : E} {R : ℝ} (hf : HasDerivAt f d 0)
    (hb : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t - f 0‖ ≤ ‖t‖ * R) : ‖d‖ ≤ R := by
  apply le_of_tendsto hf.tendsto_slope_zero.norm
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  rw [norm_smul, norm_inv, zero_add, inv_mul_le_iff₀ (norm_pos_iff.mpr (show t ≠ 0 from ht'))]
  exact ht

private theorem eventually_box (he : 0 < ε)
    (hi : ‖scale ε x‖ < M * ε) (y : Pair Z V) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Box ε M (x + t • y) := by
  have hc : Continuous (scale ε : Pair Z V → Pair Z V) := by
    have h₁ : Continuous (fun z : Pair Z V => ε⁻¹ • z.1) :=
      (continuous_const (y := ε⁻¹)).smul (continuous_fst (X := Path Z) (Y := Path V))
    exact h₁.prodMk (continuous_snd (X := Path Z) (Y := Path V))
  have hc' : Continuous (fun t : ℝ => x + t • y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht := (hc.comp hc').norm.tendsto 0
  simp only [Function.comp_apply, zero_smul, add_zero] at ht
  exact (ht.eventually (gt_mem_nhds hi)).mono fun _ h => (box_iff he _).mpr (le_of_lt h)

/-- The same two pointwise coefficients as in the nonlinear residual estimate.
In particular the fast-to-slow entry carries no factor ε. -/
structure TangentBounds (S : System Z V) (ε C : ℝ) (x : Pair Z V) : Prop where
  fast : ∀ (y : Pair Z V) (i : ℤ), ‖S.linearFast ε x y 0 i‖ ≤
    C * ε ^ 2 * (‖y.1‖ + ‖y.2‖)
  slow : ∀ (y : Pair Z V) (k : ℤ), ‖S.linearSlow ε x y 0 k‖ ≤
    C * (‖y.1‖ + ε * ‖y.2‖)

theorem LocalBounds.tangent (h : S.LocalBounds ε M C₀ L H T)
    (he : 0 < ε) (he' : ε ≤ 1) (hx : Box ε M x) (hsol : S.Solves ε x)
    (hi : ‖scale ε x‖ < M * ε) :
    S.TangentBounds ε (rowConstant M C₀ L H T) x := by
  have hr := h.residuals he.le he'
  constructor
  · intro y i
    apply derivative_bound (h.fastRHS_derivative hx hsol y i)
    filter_upwards [eventually_box he hi y] with t ht
    have hq := hr.fast_diff _ _ ht hx i
    simp only [zero_smul, add_zero]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_sub_cancel_left, norm_smul] at hq
    exact hq.trans_eq (by ring)
  · intro y k
    apply derivative_bound (h.slowRHS_derivative hsol y k)
    filter_upwards [eventually_box he hi y] with t ht
    have hq := hr.slow_diff _ _ ht hx k
    simp only [zero_smul, add_zero]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_sub_cancel_left, norm_smul] at hq
    exact hq.trans_eq (by ring)

variable {C : ℝ}

/-- The homogeneous equation has no nonzero retained variation. The two
coordinates are passed through their respective inverse operators. -/
theorem TangentBounds.retained_zero (h : S.TangentBounds ε C x)
    (U : SolutionOperator S.A) (G : SolutionOperator S.D)
    (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K) (hs : Small ε (K * C))
    (ht : S.Tangent ε x y 0) : y = 0 := by
  let f : Path Z := ofNormedAddCommGroupDiscrete
    (fun i => S.linearFast ε x y 0 (i - 1)) _ (fun i => h.fast y (i - 1))
  let g : Path V := ofNormedAddCommGroupDiscrete
    (fun k => S.linearSlow ε x y 0 (k - 1)) _ (fun k => h.slow y (k - 1))
  have hfg : Rows ε C y (f,g) :=
    ⟨norm_le_of_nonempty.mpr (fun i => h.fast y (i - 1)),
     norm_le_of_nonempty.mpr (fun k => h.slow y (k - 1))⟩
  have h₁ : U.op f = y.1 := by
    apply U.op_eq_iff.mpr
    intro i
    change y.1 (i + 1) = S.A i (y.1 i) + S.linearFast ε x y 0 (i + 1 - 1)
    rw [add_sub_cancel_right]
    exact ht.1 i
  have h₂ : G.op g = y.2 := by
    apply G.op_eq_iff.mpr
    intro k
    change y.2 (k + 1) = S.D k (y.2 k) + S.linearSlow ε x y 0 (k + 1 - 1)
    rw [add_sub_cancel_right]
    exact ht.2 k
  have hr := ResidualBounds.rows_after_inverse U G hfg hU hG
  change Rows ε (K * C) y (U.op f, G.op g) at hr
  rw [h₁, h₂] at hr
  exact hr.zero hs

theorem run_zero (S : System Z V) (ε : ℝ) (x : Pair Z V) (k : ℤ) (n : ℕ) :
    S.run ε x 0 0 k n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [run, ih]
    exact map_zero _

/-- Every bounded variation is zero, including the slow values *between*
the retained starts. The signs and the choice of section may vary with i. -/
theorem TangentBounds.kernel (h : S.TangentBounds ε C x)
    (U : SolutionOperator S.A) (G : SolutionOperator S.D)
    (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K) (hs : Small ε (K * C))
    (w : ℤ → Z × V) (hw : ∃ R, ∀ i, ‖w i‖ ≤ R)
    (he : ∀ i, w (i + 1) = S.jacobian ε x i (w i)) : w = 0 := by
  obtain ⟨R, hR⟩ := hw
  let y : Pair Z V :=
    (ofNormedAddCommGroupDiscrete (fun i => (w i).1) R
      (fun i => (norm_fst_le (w i)).trans (hR _)),
     ofNormedAddCommGroupDiscrete (fun k => (w (S.blocks.start k)).2) R
      (fun k => (norm_snd_le _).trans (hR _)))
  let η : ℤ → V := fun i => (w i).2
  have hz : ∀ k, η (S.blocks.start k) = y.2 k := fun _ => rfl
  have hf (i : ℤ) : (y.1 (i + 1), η (i + 1)) =
      S.jacobian ε x i (y.1 i, η i) + (0 : Path (Z × V)) (i + 1) := by
    change w (i + 1) = S.jacobian ε x i (w i) + 0
    rw [he, add_zero]
  obtain ⟨ht, ht'⟩ := tangent_of_full hz hf
  have hy := h.retained_zero U G hU hG hs ht
  funext i
  change (y.1 i, η i) = (0,0)
  rw [← ht', hy, through, run_zero]
  rfl

theorem LocalBounds.kernel (h : S.LocalBounds ε M C₀ L H T)
    (U : SolutionOperator S.A) (G : SolutionOperator S.D)
    (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K)
    (hs : Small ε (K * rowConstant M C₀ L H T)) (hM : 2 * (K * C₀) < M)
    (hx : Box ε M x) (hsol : S.Solves ε x)
    (w : ℤ → Z × V) (hw : ∃ R, ∀ i, ‖w i‖ ≤ R)
    (he : ∀ i, w (i + 1) = S.jacobian ε x i (w i)) : w = 0 := by
  have hi := (h.residuals hs.pos.le hs.le_one).interior U G hU hG hs hM hx hsol
  exact (h.tangent hs.pos hs.le_one hx hsol hi).kernel U G hU hG hs w hw he

/-- The bounded tangent test, phrased using the derivative of the actual
nonlinear elementary section map along the unique matched orbit. -/
theorem LocalBounds.matched_orbit [CompleteSpace Z] [CompleteSpace V]
    (h : S.LocalBounds ε M C₀ L H T)
    (U : SolutionOperator S.A) (G : SolutionOperator S.D)
    (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K)
    (hs : Small ε (K * rowConstant M C₀ L H T)) (hM : 2 * (K * C₀) < M) :
    ∃ x, Box ε M x ∧ S.Solves ε x ∧
      (∀ i, S.point ε x (i + 1) = S.hit ε i (S.point ε x i)) ∧
      (∀ i, ‖S.slowAt ε x i - S.slowAt ε 0 i‖ ≤ (2 * M * Real.exp (L * T)) * ε) ∧
      ∀ w : ℤ → Z × V, (∃ R, ∀ i, ‖w i‖ ≤ R) →
        (∀ i, w (i + 1) = fderiv ℝ (S.hit ε i) (S.point ε x i) (w i)) → w = 0 := by
  obtain ⟨x, ⟨hx, hsol⟩, _⟩ := h.solve U G hU hG hs hM
  refine ⟨x, hx, hsol, (S.solves_iff_hit ε x).mp hsol,
    h.displacement hs.pos.le hs.le_one hx, fun w hw he => ?_⟩
  apply h.kernel U G hU hG hs hM hx hsol w hw
  intro i
  rw [← (h.jacobian_spec hx i).fderiv]
  exact he i

end Kirchhoff.Slow.Matching.System
