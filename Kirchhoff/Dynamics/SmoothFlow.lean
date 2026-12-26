module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Kirchhoff.Dynamics.Symplectic
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Smooth dependence of complete autonomous differential equations

Use the integral equation on the fixed interval [0,1], scaling the vector
field by the duration. At duration zero the derivative in the path variable
is the identity. This gives smoothness for short times, and the flow law
propagates it to arbitrary times.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Kirchhoff.SmoothFlow

universe u

variable {E F P : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

section Paths

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

/-- A continuous family of candidate derivatives into a space of paths
can be checked pointwise. The continuity hypothesis is in operator norm. -/
theorem hasFDerivAt_of_eval {g : E → C(K, F)} {D : E → E →L[ℝ] C(K, F)}
    (hD : Continuous D)
    (hg : ∀ x t, HasFDerivAt (fun y => g y t) (ContinuousMap.evalCLM ℝ t ∘L D x) x)
    (x : E) : HasFDerivAt g (D x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x := x)) c hc
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr
  intro t
  let ev : C(K, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ t
  have hb (z : E) (hz : z ∈ Metric.ball x δ) : ‖ev ∘L D z - ev ∘L D x‖ ≤ c := by
    rw [← ContinuousLinearMap.comp_sub]
    apply ContinuousLinearMap.opNorm_le_bound _ hc.le
    intro w
    have hzx : ‖D z - D x‖ ≤ c := by
      simpa only [dist_eq_norm] using (h hz).le
    exact (ContinuousMap.norm_coe_le_norm ((D z - D x) w) t).trans
      (((D z - D x).le_opNorm w).trans (mul_le_mul_of_nonneg_right hzx (norm_nonneg w)))
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hg z t).hasFDerivWithinAt) hb (Metric.mem_ball_self hδ) hy

/-- Pointwise application, as a continuous bilinear operation in the sup norm. -/
def applyPath : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  let L : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) := LinearMap.mk₂ ℝ
    (fun (a : C(K, E →L[ℝ] F)) (b : C(K, E)) =>
      (⟨fun t => a t (b t), a.continuous.clm_apply b.continuous⟩ : C(K, F)))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
  by
    refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
      (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F))
      (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) L 1 ?_
    · intro a b
      rw [one_mul]
      refine (ContinuousMap.norm_le (L a b) (mul_nonneg (norm_nonneg a) (norm_nonneg b))).mpr ?_
      intro t
      exact ((a t).le_opNorm (b t)).trans (mul_le_mul
        (a.norm_coe_le_norm t) (b.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

/-- Smooth substitution on a compact parameter space, with no global
boundedness assumptions on the derivatives of the substituted function. -/
theorem contDiff_postcomp_nat {n : ℕ} {f : C(E, F)} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun u : C(K, E) => f.comp u) := by
  induction n generalizing F with
  | zero =>
    simpa using (contDiff_zero.mpr (f.continuous_postcomp (X := K)) :
      ContDiff ℝ 0 (fun u : C(K, E) => f.comp u))
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt] at hf ⊢
    obtain ⟨d, hd, h⟩ := hf
    let d' : C(E, E →L[ℝ] F) := ⟨d, hd.continuous⟩
    let D : C(K, E) → C(K, E) →L[ℝ] C(K, F) := fun u => applyPath (d'.comp u)
    have hA : ContDiff ℝ n (applyPath (K := K) (E := E) (F := F)) :=
      ContinuousLinearMap.contDiff _
    have hD : ContDiff ℝ n D := hA.comp (ih (f := d') hd)
    refine ⟨D, hD, fun u => hasFDerivAt_of_eval (D := D) (g := fun v => f.comp v) hD.continuous ?_ u⟩
    intro v t
    exact (h (v t)).comp v (ContinuousMap.evalCLM ℝ (M := E) t).hasFDerivAt

theorem contDiff_postcomp {f : C(E, F)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u : C(K, E) => f.comp u) :=
  contDiff_infty.mpr fun n => contDiff_postcomp_nat (contDiff_infty.mp hf n)

end Paths

section UnitInterval

local notation "J" => Set.Icc (0 : ℝ) 1

/-- Attach a parameter to every point of a path. -/
def attachParam : (P × C(J, E)) →L[ℝ] C(J, P × E) where
  toFun q := (ContinuousMap.const J q.1).prodMk q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_prodMk.comp
    (((ContinuousLinearMap.const ℝ (M := P) J).continuous.comp continuous_fst).prodMk continuous_snd)

def project : ℝ → J := projIcc 0 1 zero_le_one

omit [NormedSpace ℝ E] in
theorem path_cont (u : C(J, E)) : Continuous (fun s : ℝ => u (project s)) :=
  u.continuous.comp continuous_projIcc

/-- A primitive of a path extended constantly beyond its endpoints. -/
def prim (u : C(J, E)) (t : ℝ) : E := ∫ s in (0 : ℝ)..t, u (project s)

variable [CompleteSpace E]

theorem hasDerivAt_prim (u : C(J, E)) (t : ℝ) :
    HasDerivAt (prim u) (u (projIcc 0 1 zero_le_one t)) t :=
  intervalIntegral.integral_hasDerivAt_right ((path_cont u).intervalIntegrable _ _)
    ((path_cont u).stronglyMeasurableAtFilter _ _) (path_cont u).continuousAt

/-- The Volterra operator on the unit interval. -/
def volterra : C(J, E) →L[ℝ] C(J, E) :=
  let L : C(J, E) →ₗ[ℝ] C(J, E) :=
    { toFun := fun u =>
        ⟨fun t => prim u t, (continuous_iff_continuousAt.mpr
          (fun s => (hasDerivAt_prim u s).continuousAt)).comp continuous_subtypeVal⟩
      map_add' := fun u v => ContinuousMap.ext fun t =>
        intervalIntegral.integral_add ((path_cont u).intervalIntegrable 0 t)
          ((path_cont v).intervalIntegrable 0 t)
      map_smul' := fun c u => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_smul c (fun s => u (project s)) }
  by
    refine L.mkContinuous 1 ?_
    intro u
    rw [one_mul]
    apply (ContinuousMap.norm_le (L u) (norm_nonneg u)).mpr
    intro t
    change ‖∫ s in (0 : ℝ)..(t : ℝ), u (project s)‖ ≤ ‖u‖
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s _ => u.norm_coe_le_norm (project s))).trans ?_
    rw [sub_zero, abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) t.property.2

/-- The integral equation for a path of duration `t`, parametrised on [0,1]. -/
def residual (G : C(P × E, E)) (z : ((P × E) × ℝ) × C(J, E)) : C(J, E) :=
  z.2 - (ContinuousLinearMap.const ℝ J z.1.1.2 +
    z.1.2 • volterra (G.comp (attachParam (z.1.1.1, z.2))))

theorem contDiff_residual {G : C(P × E, E)} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (residual G) := by
  have ha : ContDiff ℝ ∞ (attachParam (P := P) (E := E)) := ContinuousLinearMap.contDiff _
  have hv : ContDiff ℝ ∞ (volterra (E := E)) := ContinuousLinearMap.contDiff _
  have hc : ContDiff ℝ ∞ (ContinuousLinearMap.const ℝ (M := E) J) :=
    ContinuousLinearMap.contDiff _
  exact contDiff_snd.sub ((hc.comp contDiff_fst.fst.snd).add
    (contDiff_fst.snd.smul (hv.comp ((contDiff_postcomp (K := J) hG).comp
      (ha.comp (contDiff_fst.fst.fst.prodMk contDiff_snd))))))

theorem derivative_residual_zero {G : C(P × E, E)} (hG : ContDiff ℝ ∞ G)
    (p : P) (x : E) (v : C(J, E)) :
    fderiv ℝ (residual G) (((p, x), 0), v) ∘L
      ContinuousLinearMap.inr ℝ ((P × E) × ℝ) C(J, E) = ContinuousLinearMap.id ℝ C(J, E) := by
  have hf := ((contDiff_residual hG).differentiable (by simp) (((p, x), 0), v)).hasFDerivAt
  have ht := hf.comp v (hasFDerivAt_prodMk_right ((p, x), (0 : ℝ)) v)
  apply ht.unique
  simp only [Function.comp_def, residual, zero_smul, add_zero]
  exact (hasFDerivAt_id (𝕜 := ℝ) v).sub_const (ContinuousLinearMap.const ℝ J x)

/-- Any solution of the integral equation is the rescaled actual trajectory.
This uses uniqueness on the whole unit interval, including negative scales. -/
theorem residual_identifies {G : C(P × E, E)} (hG : ContDiff ℝ ∞ G)
    {p : P} {x : E} {t : ℝ} {u : C(J, E)} (hr : residual G (((p, x), t), u) = 0)
    {φ : ℝ → E} (h0 : φ 0 = x) (hd : ∀ s, HasDerivAt φ (G (p, φ s)) s) :
    ∀ s : J, u s = φ (s * t) := by
  let v := G.comp (attachParam (p, u))
  let f : ℝ → E := fun s => x + t • prim v s
  let g : ℝ → E := fun s => φ (s * t)
  have he (s : J) : u s = f s := by
    exact DFunLike.congr_fun (sub_eq_zero.mp hr) s
  let A : E → E := fun y => t • G (p, y)
  have hA : ContDiff ℝ 1 A :=
    contDiff_const.smul (((contDiff_infty.mp hG 1).comp (contDiff_const.prodMk contDiff_id)))
  have hf (s : ℝ) (hs : s ∈ J) : HasDerivAt f (A (f s)) s := by
    have h := ((hasDerivAt_prim v s).const_smul t).const_add x
    rw [projIcc_of_mem _ hs] at h
    have h' : v ⟨s, hs⟩ = G (p, f s) := by
      change G (p, u ⟨s, hs⟩) = _
      rw [he]
    rw [h'] at h
    exact h
  have hg (s : ℝ) (_ : s ∈ J) : HasDerivAt g (A (g s)) s := by
    have h : HasDerivAt (fun r : ℝ => r * t) t s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const t
    exact (hd (s * t)).scomp s h
  have hfg : f 0 = g 0 := by simp [f, g, prim, h0]
  have heq := Modal.eqOn_of_locallyLipschitz hA.locallyLipschitz ordConnected_Icc
    hf hg (left_mem_Icc.mpr zero_le_one) hfg
  exact fun s => (he s).trans (heq s.property)

variable [CompleteSpace P]

/-- Joint smoothness at zero duration follows from the implicit function
theorem. Evaluating at the fixed endpoint avoids differentiating evaluation
with respect to the path parameter. -/
theorem contDiffAt_flow_zero {F : P → E → E} {Φ : P → E → ℝ → E}
    (hF : ContDiff ℝ ∞ (fun z : P × E => F z.1 z.2))
    (h0 : ∀ p x, Φ p x 0 = x)
    (hd : ∀ p x t, HasDerivAt (Φ p x) (F p (Φ p x t)) t) (p : P) (x : E) :
    ContDiffAt ℝ ∞ (fun z : (P × E) × ℝ => Φ z.1.1 z.1.2 z.2) ((p, x), 0) := by
  let G : C(P × E, E) := ⟨_, hF.continuous⟩
  have hG : ContDiff ℝ ∞ G := hF
  let w : ((P × E) × ℝ) × C(J, E) := (((p, x), 0), ContinuousLinearMap.const ℝ J x)
  have hw : residual G w = 0 := by simp [residual, w]
  have hc : ContDiffAt ℝ ∞ (residual G) w := (contDiff_residual hG).contDiffAt
  have hi : (fderiv ℝ (residual G) w ∘L
      ContinuousLinearMap.inr ℝ ((P × E) × ℝ) C(J, E)).IsInvertible := by
    rw [derivative_residual_zero hG p x w.2]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let last : J := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let ev : C(J, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ last
  have h := ev.contDiff.contDiffAt.comp w.1 (hc.contDiffAt_implicitFunction ne hi)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually_apply_implicitFunction ne hi] with z hz
  have he := residual_identifies hG (hz.trans hw) (h0 z.1.1 z.1.2) (hd z.1.1 z.1.2) last
  change hc.implicitFunction ne hi z last = Φ z.1.1 z.1.2 (1 * z.2) at he
  rw [one_mul] at he
  exact he.symm

end UnitInterval

variable [CompleteSpace E] [CompleteSpace P]

/-- Joint smoothness of a complete smooth autonomous flow, with parameters.
Completeness here means that trajectories for all times have been supplied.
No regularity in the parameter or initial point is assumed of the flow. -/
theorem contDiff_flow {F : P → E → E} {Φ : P → E → ℝ → E}
    (hF : ContDiff ℝ ∞ (fun z : P × E => F z.1 z.2))
    (h0 : ∀ p x, Φ p x 0 = x)
    (hd : ∀ p x t, HasDerivAt (Φ p x) (F p (Φ p x t)) t)
    (ha : ∀ p x s t, Φ p x (s + t) = Φ p (Φ p x s) t) :
    ContDiff ℝ ∞ (fun z : (P × E) × ℝ => Φ z.1.1 z.1.2 z.2) := by
  apply contDiff_infty.mpr
  intro n
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨⟨p, x⟩, t⟩
  let φ : (P × E) × ℝ → E := fun z => Φ z.1.1 z.1.2 z.2
  let S := {s : ℝ | ContDiffAt ℝ n φ ((p, x), s)}
  have hzero (y : E) : ContDiffAt ℝ n φ ((p, y), 0) :=
    contDiffAt_infty.mp (contDiffAt_flow_zero hF h0 hd p y) n
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    change ContDiffAt ℝ n φ ((p, x), r) at hr
    exact ((continuous_const (y := (p, x))).prodMk continuous_id).continuousAt.tendsto.eventually
      (hr.eventually (by simp))
  have hc : IsClosed S := by
    apply isClosed_iff_frequently.mpr
    intro r hr
    have hu : Continuous (Φ p x) :=
      continuous_iff_continuousAt.mpr fun s => (hd p x s).continuousAt
    have hnear : Tendsto (fun s => ((p, Φ p x s), r - s)) (𝓝 r) (𝓝 ((p, Φ p x r), 0)) :=
      ((continuous_const.prodMk hu).prodMk (continuous_const.sub continuous_id)).tendsto'
        _ _ (by simp)
    obtain ⟨s, hs, hrs⟩ := (hr.and_eventually (hnear.eventually
      ((hzero (Φ p x r)).eventually (by simp)))).exists
    change ContDiffAt ℝ n φ ((p, x), s) at hs
    let H : (P × E) × ℝ → (P × E) × ℝ :=
      fun z => ((z.1.1, Φ z.1.1 z.1.2 s), z.2 - s)
    have hH : ContDiffAt ℝ n H ((p, x), r) := by
      have h : ContDiffAt ℝ n (fun z : (P × E) × ℝ => (z.1, s)) ((p, x), r) :=
        contDiffAt_fst.prodMk contDiffAt_const
      exact (contDiffAt_fst.fst.prodMk (hs.comp (f := fun z : (P × E) × ℝ => (z.1, s)) ((p, x), r) h)).prodMk
        (contDiffAt_snd.sub contDiffAt_const)
    refine (hrs.comp (f := H) ((p, x), r) hH).congr_of_eventuallyEq (Eventually.of_forall ?_)
    intro z
    change Φ z.1.1 z.1.2 z.2 = Φ z.1.1 (Φ z.1.1 z.1.2 s) (z.2 - s)
    rw [← ha, add_sub_cancel]
  have hcl : IsClopen S := ⟨hc, ho⟩
  have hs : S = univ := hcl.eq_univ ⟨0, hzero x⟩
  exact (show t ∈ S by rw [hs]; exact mem_univ t)

omit [CompleteSpace E] [CompleteSpace P] in
/-- Any smooth family of trajectories has smooth initial-data columns. -/
theorem contDiff_variation_of_contDiff {G : P × ℝ → E} (hG : ContDiff ℝ ∞ G)
    (x v : P) : ContDiff ℝ ∞ (fun t => fderiv ℝ (fun y => G (y,t)) x v) := by
  have he : (fun t => fderiv ℝ (fun y => G (y,t)) x v) =
      fun t => fderiv ℝ G (x,t) (v,0) :=
    funext fun _ => fderiv_parameter (hG.differentiable (by simp) _) v
  rw [he]
  exact ((contDiff_infty_iff_fderiv.mp hG).2.comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

/-- Differentiate the actual flow in an arbitrary initial direction. -/
theorem hasDerivAt_variation {F : P → E → E} {Φ : P → E → ℝ → E}
    (hF : ContDiff ℝ ∞ (fun z : P × E => F z.1 z.2))
    (h0 : ∀ p x, Φ p x 0 = x)
    (hd : ∀ p x t, HasDerivAt (Φ p x) (F p (Φ p x t)) t)
    (ha : ∀ p x s t, Φ p x (s + t) = Φ p (Φ p x s) t)
    (p : P) (x v : E) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (fun y => Φ p y s) x v)
      (fderiv ℝ (F p) (Φ p x t) (fderiv ℝ (fun y => Φ p y t) x v)) t := by
  have hG : ContDiff ℝ 2 (fun z : E × ℝ => Φ p z.1 z.2) :=
    ((contDiff_flow hF h0 hd ha).of_le (by simp)).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hFp : ContDiff ℝ 1 (F p) :=
    (hF.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  exact hasDerivAt_variation_of_contDiffAt hG.contDiffAt (hFp.differentiable one_ne_zero _)
    (Eventually.of_forall (fun y => hd p y t)) v

/-- The full sensitivity equation, allowing simultaneous variations of
the parameters and the initial state. Regard the parameters as stationary
components of an enlarged autonomous system. -/
theorem hasDerivAt_joint_variation {F : P → E → E} {Φ : P → E → ℝ → E}
    (hF : ContDiff ℝ ∞ (fun z : P × E => F z.1 z.2))
    (h0 : ∀ p x, Φ p x 0 = x)
    (hd : ∀ p x t, HasDerivAt (Φ p x) (F p (Φ p x t)) t)
    (ha : ∀ p x s t, Φ p x (s + t) = Φ p (Φ p x s) t)
    (z v : P × E) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (fun y : P × E => Φ y.1 y.2 s) z v)
      (fderiv ℝ (fun y : P × E => F y.1 y.2) (z.1, Φ z.1 z.2 t)
        (v.1, fderiv ℝ (fun y : P × E => Φ y.1 y.2 t) z v)) t := by
  let A : P × E → P × E := fun y => (0, F y.1 y.2)
  let G : (P × E) × ℝ → P × E := fun w => (w.1.1, Φ w.1.1 w.1.2 w.2)
  have hA : ContDiff ℝ ∞ A := contDiff_const.prodMk hF
  have hΦ := contDiff_flow hF h0 hd ha
  have hG : ContDiff ℝ 2 G := (contDiff_fst.fst.prodMk hΦ).of_le (by simp)
  have hdG (y : P × E) : HasDerivAt (fun r => G (y, r)) (A (G (y, t))) t :=
    (hasDerivAt_const t y.1).prodMk (hd y.1 y.2 t)
  have h := hasDerivAt_variation_of_contDiffAt
    (x := z) (t := t) hG.contDiffAt (hA.differentiable (by simp) _)
    (Eventually.of_forall hdG) v
  have hv (s : ℝ) :
      fderiv ℝ (fun y => G (y, s)) z v =
        (v.1, fderiv ℝ (fun y : P × E => Φ y.1 y.2 s) z v) := by
    have hs : ContDiff ℝ ∞ (fun y : P × E => Φ y.1 y.2 s) :=
      hΦ.comp (contDiff_id.prodMk contDiff_const)
    have hh := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
      (hs.differentiable (by simp) z).hasFDerivAt
    unfold G
    rw [hh.fderiv]
    rfl
  have hvA (y w : P × E) :
      fderiv ℝ A y w = (0, fderiv ℝ (fun u : P × E => F u.1 u.2) y w) := by
    have hh := (hasFDerivAt_const (𝕜 := ℝ) (0 : P) y).prodMk
      (hF.differentiable (by simp) y).hasFDerivAt
    unfold A
    rw [hh.fderiv]
    rfl
  simp only [hv, hvA] at h
  exact hasFDerivAt_snd.comp_hasDerivAt t h

/-- Every smooth compactly supported family of vector fields on a
finite-dimensional space admits a complete joint smooth flow. Uniqueness
identifies it with any prescribed trajectory on its interval of definition. -/
theorem exists_flow_of_hasCompactSupport [FiniteDimensional ℝ E]
    {F : P × E → E} (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    ∃ Φ : P → E → ℝ → E,
      ContDiff ℝ ∞ (fun z : (P × E) × ℝ => Φ z.1.1 z.1.2 z.2) ∧
      (∀ p x, Φ p x 0 = x) ∧
      (∀ p x t, HasDerivAt (Φ p x) (F (p, Φ p x t)) t) ∧
      (∀ p x s t, Φ p x (s + t) = Φ p (Φ p x s) t) ∧
      (∀ p x (I : Set ℝ) (γ : ℝ → E), I.OrdConnected → 0 ∈ I → γ 0 = x →
        (∀ t ∈ I, HasDerivAt γ (F (p, γ t)) t) → EqOn γ (Φ p x) I) := by
  have ha (p : P) : ContDiff ℝ 1 (fun y => F (p, y)) :=
    (hF.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport F) from hs).exists_bound_of_continuousOn
    (continuous_snd.continuousOn : ContinuousOn (Prod.snd : P × E → E) (tsupport F))
  have hex (p : P) (x : E) : ∃ γ : ℝ → E, γ 0 = x ∧ ∀ s, HasDerivAt γ (F (p, γ s)) s := by
    apply Modal.exists_global_of_bounded (ha p) (le_max_left ‖x‖ R)
    intro I γ _ hc hz hx hd t ht
    by_cases hm : (p, γ t) ∈ tsupport F
    · exact le_max_of_le_right (hR _ hm)
    have hzero : F (p, γ t) = 0 := image_eq_zero_of_notMem_tsupport hm
    have hd' (s : ℝ) (_ : s ∈ I) :
        HasDerivAt (fun _ : ℝ => γ t) (F (p, γ t)) s := by
      rw [hzero]
      exact hasDerivAt_const _ _
    have heq := Modal.eqOn_of_locallyLipschitz (ha p).locallyLipschitz hc.ordConnected
      hd hd' ht rfl hz
    rw [show γ t = x from heq.symm.trans hx]
    exact le_max_left _ _
  choose Φ h0 hd using hex
  have heq (p : P) (x : E) (I : Set ℝ) (γ : ℝ → E) (hc : I.OrdConnected) (hz : 0 ∈ I)
      (hx : γ 0 = x) (hd' : ∀ t ∈ I, HasDerivAt γ (F (p, γ t)) t) : EqOn γ (Φ p x) I :=
    Modal.eqOn_of_locallyLipschitz (ha p).locallyLipschitz hc hd'
      (fun t _ => hd p x t) hz (hx.trans (h0 p x).symm)
  have hadd (p : P) (x : E) (s t : ℝ) : Φ p x (s + t) = Φ p (Φ p x s) t :=
    heq p (Φ p x s) univ (fun r => Φ p x (s + r)) ordConnected_univ (mem_univ 0)
      (by simp) (fun r _ => (hd p x (s + r)).comp_const_add s r) (mem_univ t)
  exact ⟨Φ, contDiff_flow (F := fun p x => F (p, x)) hF h0 hd hadd, h0, hd, hadd, heq⟩

end Kirchhoff.SmoothFlow

namespace Kirchhoff.Modal

variable {ι : Type*} [Fintype ι]

/-- Joint smoothness in the constant coefficient, all frequencies, initial
state and time. The estimate is local in these variables. -/
theorem contDiff_flow_joint :
    ContDiff ℝ ∞ (fun z : ((ℝ × (ι → ℝ)) × State ι) × ℝ =>
      flow z.1.1.1 z.1.1.2 z.1.2 z.2) :=
  SmoothFlow.contDiff_flow
    (F := fun p : ℝ × (ι → ℝ) => field p.1 p.2)
    (Φ := fun p : ℝ × (ι → ℝ) => flow p.1 p.2)
    (contDiff_field_joint ∞) (fun p => flow_zero p.1 p.2)
    (fun p => hasDerivAt_flow p.1 p.2) (fun p => flow_add p.1 p.2)

theorem contDiff_flow_state_time (β : ℝ) (h : ι → ℝ) :
    ContDiff ℝ ∞ (fun z : State ι × ℝ => flow β h z.1 z.2) :=
  contDiff_flow_joint.comp
    (((contDiff_const (c := (β, h))).prodMk contDiff_fst).prodMk contDiff_snd)

theorem contDiff_variation (β : ℝ) (h : ι → ℝ) (x v : State ι) :
    ContDiff ℝ ∞ (fun s => fderiv ℝ (fun y => flow β h y s) x v) :=
  SmoothFlow.contDiff_variation_of_contDiff (contDiff_flow_state_time β h) x v

theorem hasDerivAt_variation (β : ℝ) (h : ι → ℝ) (x v : State ι) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (fun y => flow β h y s) x v)
      (fderiv ℝ (field β h) (flow β h x t)
        (fderiv ℝ (fun y => flow β h y t) x v)) t :=
  SmoothFlow.hasDerivAt_variation_of_contDiffAt
    ((contDiff_flow_state_time β h).of_le (by simp)).contDiffAt
    ((contDiff_field β h 1).differentiable one_ne_zero _)
    (Eventually.of_forall (fun y => hasDerivAt_flow β h y t)) v

/-- Derivative in the initial state at fixed coefficient, frequencies and time. -/
def tangent (β : ℝ) (h : ι → ℝ) (x : State ι) (t : ℝ) : State ι →L[ℝ] State ι :=
  fderiv ℝ (fun y => flow β h y t) x

theorem hasFDerivAt_flow (β : ℝ) (h : ι → ℝ) (x : State ι) (t : ℝ) :
    HasFDerivAt (fun y => flow β h y t) (tangent β h x t) x :=
  (((contDiff_flow_state_time β h).comp (contDiff_id.prodMk
    (contDiff_const (c := t)))).differentiable (by simp) x).hasFDerivAt

@[simp] theorem tangent_zero (β : ℝ) (h : ι → ℝ) (x : State ι) :
    tangent β h x 0 = ContinuousLinearMap.id ℝ _ := by
  unfold tangent
  rw [show (fun y => flow β h y 0) = id from funext fun y => flow_zero β h y, fderiv_id]

theorem hasDerivAt_tangent (β : ℝ) (h : ι → ℝ) (x v : State ι) (t : ℝ) :
    HasDerivAt (fun s => tangent β h x s v)
      (variation β h (flow β h x t) (tangent β h x t v)) t := by
  rw [← fderiv_field_apply]
  exact hasDerivAt_variation β h x v t

/-- Cocycle identity in the actual physical coordinates. -/
theorem tangent_add (β : ℝ) (h : ι → ℝ) (x : State ι) (s t : ℝ) :
    tangent β h x (s + t) = tangent β h (flow β h x s) t ∘L tangent β h x s := by
  have hst := (hasFDerivAt_flow β h (flow β h x s) t).comp x (hasFDerivAt_flow β h x s)
  have eq : (fun y => flow β h y (s + t)) =
      (fun y => flow β h y t) ∘ (fun y => flow β h y s) := funext fun y => flow_add β h y s t
  apply (hasFDerivAt_flow β h x (s + t)).unique
  rw [eq]
  exact hst

theorem tangent_neg_comp (β : ℝ) (h : ι → ℝ) (x : State ι) (t : ℝ) :
    tangent β h (flow β h x t) (-t) ∘L tangent β h x t = ContinuousLinearMap.id ℝ _ := by
  rw [← tangent_add, add_neg_cancel, tangent_zero]

theorem tangent_comp_neg (β : ℝ) (h : ι → ℝ) (x : State ι) (t : ℝ) :
    tangent β h x t ∘L tangent β h (flow β h x t) (-t) = ContinuousLinearMap.id ℝ _ := by
  simpa only [flow_neg, neg_neg] using tangent_neg_comp β h (flow β h x t) (-t)

theorem isInvertible_tangent (β : ℝ) (h : ι → ℝ) (x : State ι) (t : ℝ) :
    (tangent β h x t).IsInvertible :=
  .of_inverse (tangent_comp_neg β h x t) (tangent_neg_comp β h x t)

theorem tangent_inverse (β : ℝ) (h : ι → ℝ) (x : State ι) (t : ℝ) :
    (tangent β h x t).inverse = tangent β h (flow β h x t) (-t) :=
  ContinuousLinearMap.inverse_eq (tangent_comp_neg β h x t) (tangent_neg_comp β h x t)

/-- The flow transports its own velocity. -/
theorem tangent_field (β : ℝ) (h : ι → ℝ) (x : State ι) (t : ℝ) :
    tangent β h x t (field β h x) = field β h (flow β h x t) := by
  have d := (hasDerivAt_flow β h x 0)
  rw [flow_zero] at d
  have h1 := (hasFDerivAt_flow β h (flow β h x 0) t).comp_hasDerivAt 0 d
  have h2 := (hasDerivAt_flow β h x (0 + t)).comp_add_const 0 t
  have he := h1.unique (h2.congr_of_eventuallyEq
    (Eventually.of_forall fun s => (flow_add β h x s t).symm))
  simpa only [flow_zero, zero_add] using he

/-- Invariance of the linearized energy, including zero frequencies. -/
theorem tangent_energy (β : ℝ) (h : ι → ℝ) (x v : State ι) (t : ℝ) :
    fderiv ℝ (energy β) (flow β h x t) (tangent β h x t v) = fderiv ℝ (energy β) x v := by
  have d := (contDiff_energy (ι := ι) β 1).differentiable one_ne_zero
  have he := (d (flow β h x t)).hasFDerivAt.comp x (hasFDerivAt_flow β h x t)
  have heq : energy β ∘ (fun y => flow β h y t) = energy β :=
    funext fun y => energy_flow β h y t
  rw [heq] at he
  exact DFunLike.congr_fun (he.unique (d x).hasFDerivAt) v

/-- Preservation of the weighted symplectic form by the linearized flow. -/
theorem omega_tangent (β : ℝ) {h : ι → ℝ} (hh : ∀ i, h i ≠ 0)
    (x v w : State ι) (t : ℝ) :
    omega h (tangent β h x t v) (tangent β h x t w) = omega h v w := by
  simpa only [tangent_zero, ContinuousLinearMap.id_apply] using
    omega_conserved hh convex_univ
      (fun s _ => hasDerivAt_tangent β h x v s)
      (fun s _ => hasDerivAt_tangent β h x w s)
      (mem_univ t) (mem_univ 0)

/-- A signed Poincaré return preserves the form on the energy tangent
space. This identity is independent of the coordinates on the section. -/
theorem omega_tangent_hit (β : ℝ) {h e : ι → ℝ} (hh : ∀ i, h i ≠ 0)
    (he : ∀ i, e i ^ 2 = 1) (k : ι) (x v w : State ι) (t : ℝ)
    (hv : fderiv ℝ (energy β) x v = 0) (hw : fderiv ℝ (energy β) x w = 0) :
    omega h
      (hitVariation β h e k (flow β h x t) (tangent β h x t v))
      (hitVariation β h e k (flow β h x t) (tangent β h x t w)) = omega h v w := by
  rw [omega_hitVariation hh he k ((tangent_energy β h x v t).trans hv)
      ((tangent_energy β h x w t).trans hw), omega_tangent β hh]

/-- Change of the field from varying the frequencies and the common
constant term while the state is held fixed. -/
def parameterForce (β : ℝ) (h : ι → ℝ) (x : State ι) (b : ℝ) (k : ι → ℝ) : State ι :=
  (fun i => k i * x.2 i, fun i => -(k i * coeff β x + h i * b) * x.1 i)

private theorem parameter_derivative (β : ℝ) (h : ι → ℝ) (x : State ι)
    (b : ℝ) (k : ι → ℝ) :
    HasDerivAt (fun t : ℝ => field (β + t * b) (h + t • k) x)
      (parameterForce β h x b k) 0 := by
  have hd (i : ι) : HasDerivAt (fun t : ℝ => (h + t • k) i) (k i) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0 : ℝ)).mul_const (k i)).const_add (h i)
  have hc : HasDerivAt (fun t : ℝ => coeff (β + t * b) x) b 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add β).add_const
      (∑ i, x.1 i ^ 2)
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr (fun i => (hd i).mul_const (x.2 i)))
    (hasDerivAt_pi.mpr (fun i => ?_))
  convert ((hd i).neg.mul hc).mul_const (x.1 i) using 1
  simp only [Pi.neg_apply, zero_smul, add_zero, zero_mul]
  ring

/-- The full differential splits into the homogeneous state variation and
the parameter contribution. -/
theorem fderiv_field_joint_apply (β : ℝ) (h : ι → ℝ) (x : State ι)
    (b : ℝ) (k : ι → ℝ) (v : State ι) :
    fderiv ℝ (fun y : (ℝ × (ι → ℝ)) × State ι => field y.1.1 y.1.2 y.2)
      ((β, h), x) ((b, k), v) = variation β h x v + parameterForce β h x b k := by
  let A := fun y : (ℝ × (ι → ℝ)) × State ι => field y.1.1 y.1.2 y.2
  have hA : Differentiable ℝ A := (contDiff_field_joint 1).differentiable one_ne_zero
  have hv : fderiv ℝ A ((β, h), x) (0, v) = variation β h x v := by
    have hs := (hA ((β, h), x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (β, h) x)
    rw [← fderiv_field_apply]
    exact DFunLike.congr_fun hs.fderiv.symm v
  have hp : fderiv ℝ A ((β, h), x) ((b, k), 0) = parameterForce β h x b k := by
    have hd : HasDerivAt (fun t : ℝ => ((β + t * b, h + t • k), x)) ((b, k), 0) 0 := by
      simpa only [one_mul, one_smul] using
        ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add β).prodMk
          (((hasDerivAt_id' (0 : ℝ)).smul_const k).const_add h)).prodMk (hasDerivAt_const 0 x)
    have hi := ((hA _).hasFDerivAt.comp_hasDerivAt 0 hd).unique
      (parameter_derivative β h x b k)
    simpa only [zero_mul, zero_smul, add_zero] using hi
  change fderiv ℝ A _ _ = _
  rw [show ((b, k), v) = ((0, v) + ((b, k), 0) : (ℝ × (ι → ℝ)) × State ι) by simp,
    map_add, hv, hp]

/-- Directional derivative with respect to the coefficient, frequencies,
and initial state at a fixed observation time. -/
def sensitivity (β : ℝ) (h : ι → ℝ) (x : State ι)
    (b : ℝ) (k : ι → ℝ) (v : State ι) (t : ℝ) : State ι :=
  fderiv ℝ (fun y : (ℝ × (ι → ℝ)) × State ι => flow y.1.1 y.1.2 y.2 t)
    ((β, h), x) ((b, k), v)

@[simp] theorem sensitivity_zero (β : ℝ) (h : ι → ℝ) (x : State ι)
    (b : ℝ) (k : ι → ℝ) (v : State ι) :
    sensitivity β h x b k v 0 = v := by
  unfold sensitivity
  simp only [flow_zero]
  exact DFunLike.congr_fun hasFDerivAt_snd.fderiv ((b, k), v)

theorem contDiff_sensitivity (β : ℝ) (h : ι → ℝ) (x : State ι)
    (b : ℝ) (k : ι → ℝ) (v : State ι) : ContDiff ℝ ∞ (sensitivity β h x b k v) :=
  SmoothFlow.contDiff_variation_of_contDiff contDiff_flow_joint ((β, h), x) ((b, k), v)

theorem hasDerivAt_sensitivity (β : ℝ) (h : ι → ℝ) (x : State ι)
    (b : ℝ) (k : ι → ℝ) (v : State ι) (t : ℝ) :
    HasDerivAt (sensitivity β h x b k v)
      (variation β h (flow β h x t) (sensitivity β h x b k v t) +
        parameterForce β h (flow β h x t) b k) t := by
  rw [← fderiv_field_joint_apply]
  exact SmoothFlow.hasDerivAt_joint_variation
    (F := fun p : ℝ × (ι → ℝ) => field p.1 p.2)
    (Φ := fun p : ℝ × (ι → ℝ) => flow p.1 p.2)
    (contDiff_field_joint ∞) (fun p => flow_zero p.1 p.2)
    (fun p => hasDerivAt_flow p.1 p.2) (fun p => flow_add p.1 p.2)
    ((β, h), x) ((b, k), v) t

/-- Total differential for a variable flight time. The amplitude and
frequency variation is taken at fixed time before adding the event term. -/
theorem fderiv_flow_joint_apply (β : ℝ) (h : ι → ℝ) (x : State ι)
    (b : ℝ) (k : ι → ℝ) (v : State ι) (t a : ℝ) :
    fderiv ℝ (fun z : ((ℝ × (ι → ℝ)) × State ι) × ℝ =>
      flow z.1.1.1 z.1.1.2 z.1.2 z.2) (((β, h), x), t) (((b, k), v), a) =
        sensitivity β h x b k v t + a • field β h (flow β h x t) := by
  let z := ((β, h), x)
  let w := ((b, k), v)
  let G := fun q : ((ℝ × (ι → ℝ)) × State ι) × ℝ =>
    flow q.1.1.1 q.1.1.2 q.1.2 q.2
  have hG : DifferentiableAt ℝ G (z, t) := contDiff_flow_joint.differentiable (by simp) _
  have hw := SmoothFlow.fderiv_parameter hG w
  have ht := SmoothFlow.fderiv_time hG (hasDerivAt_flow β h x t)
  have he : (w, a) = ((w, 0) + a • (0, 1) : ((ℝ × (ι → ℝ)) × State ι) × ℝ) := by simp
  change fderiv ℝ G (z, t) (w, a) = _
  rw [he, map_add, map_smul, ht, ← hw]
  rfl

theorem hasDerivAt_flow_family {β τ : ℝ → ℝ} {h : ℝ → ι → ℝ}
    {x : ℝ → State ι} {r b a : ℝ} {k : ι → ℝ} {v : State ι}
    (hβ : HasDerivAt β b r) (hh : HasDerivAt h k r)
    (hx : HasDerivAt x v r) (ht : HasDerivAt τ a r) :
    HasDerivAt (fun s => flow (β s) (h s) (x s) (τ s))
      (sensitivity (β r) (h r) (x r) b k v (τ r) +
        a • field (β r) (h r) (flow (β r) (h r) (x r) (τ r))) r := by
  rw [← fderiv_flow_joint_apply]
  exact ((contDiff_flow_joint.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    (((hβ.prodMk hh).prodMk hx).prodMk ht))

end Kirchhoff.Modal
