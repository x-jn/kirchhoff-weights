module

public import Kirchhoff.Slow.ArcSensitivity
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# The quadratic fast remainder

In the planar return the zeroth-order map is independent of the slow
coordinates, and the first detuning derivative vanishes. We turn these two
identities and local smoothness into estimates uniform over a finite table
of returns. The cutoff acts only on the detuning correction. It does not
change the planar return or its linearization.

The key estimate applies Taylor's inequality both to the value and to its
total differential. Symmetry of the Hessian eliminates the nominal linear
term in the latter inequality when evaluated on a spatial direction.
-/

noncomputable section

namespace Kirchhoff.Slow.FastRemainder

open Metric Set Filter
open scoped ContDiff Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section Taylor

variable {L r ε : ℝ}

/-- Taylor's first-order remainder on an arbitrary convex set of controlled
radius around the expansion point. -/
theorem quadratic {f : X → Y} {S : Set X} {x y : X}
    (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S)
    (hr : ∀ z ∈ S, ‖z - x‖ ≤ r) (hL : 0 ≤ L)
    (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hb : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ L * r ^ 2 ∧
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ L * r := by
  have h (z : X) (hz : z ∈ S) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * r :=
    (hS.norm_image_sub_le_of_norm_fderiv_le hd hb hx hz).trans
      (mul_le_mul_of_nonneg_left (hr z hz) hL)
  have hr₀ := (norm_nonneg _).trans (hr x hx)
  refine ⟨(hS.norm_image_sub_le_of_norm_fderiv_le' hf h hx hy).trans ?_, h y hy⟩
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hr y hy) (mul_nonneg hL hr₀)

private theorem spatial_zero {f : ℝ × X → Y} {x : X}
    (hd : DifferentiableAt ℝ f (0, x))
    (hz : (fun y => f (0, y)) =ᶠ[𝓝 x] (fun _ => 0)) (v : X) :
    fderiv ℝ f (0, x) (0, v) = 0 := by
  have h := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (0 : ℝ) x)
  have hd' : fderiv ℝ (fun y => f (0, y)) x = 0 := by
    rw [hz.fderiv_eq, fderiv_const_apply]
  rw [show fderiv ℝ (fun y => f (0, y)) x = _ from h.fderiv] at hd'
  exact DFunLike.congr_fun hd' v

private theorem zero_jet {f : ℝ × X → Y} {x : X}
    (hd : DifferentiableAt ℝ f (0, x))
    (hz : (fun y => f (0, y)) =ᶠ[𝓝 x] (fun _ => 0))
    (he : HasDerivAt (fun t => f (t, x)) 0 0) :
    fderiv ℝ f (0, x) = 0 := by
  have ht : fderiv ℝ f (0, x) (1, 0) = 0 :=
    (hd.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x))).unique he
  apply ContinuousLinearMap.ext
  rintro ⟨a, v⟩
  rw [show (a, v) = (a • (1, 0) + (0, v) : ℝ × X) by simp,
    map_add, map_smul, ht, spatial_zero hd hz, smul_zero, zero_add]
  rfl

/-- The mixed Hessian is zero if both the value and its detuning derivative
vanish identically on an open part of the zero-detuning plane. -/
theorem mixed_zero {f : ℝ × X → Y} {x : X}
    (hd : ContDiffAt ℝ 2 f (0, x))
    (hz : ∀ᶠ y in 𝓝 x, f (0, y) = 0 ∧ HasDerivAt (fun t => f (t, y)) 0 0)
    (a : ℝ) (v : X) :
    fderiv ℝ (fderiv ℝ f) (0, x) (a, 0) (0, v) = 0 := by
  have hloc : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (0, y) :=
    ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousAt.tendsto.eventually
      (hd.eventually (by simp))
  have he : (fun y => f (0, y)) =ᶠ[𝓝 x] (fun _ => 0) := hz.mono fun _ h => h.1
  have hD : (fun y => fderiv ℝ f (0, y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hloc, he.eventuallyEq_nhds, hz] with y hy hy' hy''
    exact zero_jet (hy.differentiableAt two_ne_zero) hy' hy''.2
  have hdiff := (hd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [(hd.isSymmSndFDerivAt (by simp)).eq, spatial_zero hdiff hD v]
  rfl

/-- Operator norm of a bilinear second derivative in curried form. -/
def hessNorm (f : X → Y) (z : X) : ℝ := ‖fderiv ℝ (fderiv ℝ f) z‖

/-- Quadratic detuning error in the value and in every derivative tangent
to the zero-detuning plane. Here the same bound controls derivatives of
orders two and three. -/
theorem detuning_quadratic {f : ℝ × X → Y} {x : X}
    (hs : ∀ t : ℝ, |t| ≤ |ε| → ContDiffAt ℝ 3 f (t, x))
    (hz : ∀ᶠ y in 𝓝 x, f (0, y) = 0 ∧ HasDerivAt (fun t => f (t, y)) 0 0)
    (hL : 0 ≤ L)
    (hb : ∀ t : ℝ, |t| ≤ |ε| →
      ‖fderiv ℝ (fderiv ℝ f) (t, x)‖ ≤ L ∧
      hessNorm (fderiv ℝ f) (t, x) ≤ L) :
    ‖f (ε, x)‖ ≤ L * ε ^ 2 ∧
      ∀ v : X, ‖fderiv ℝ f (ε, x) (0, v)‖ ≤ L * ε ^ 2 * ‖v‖ := by
  let S : Set (ℝ × X) := closedBall (0 : ℝ) |ε| ×ˢ {x}
  have hc : Convex ℝ S := (convex_closedBall _ _).prod (convex_singleton _)
  have hm (t : ℝ) (ht : |t| ≤ |ε|) : (t, x) ∈ S :=
    ⟨by simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht, rfl⟩
  have h₀ := hm 0 (by simp)
  have hε := hm ε le_rfl
  have hS {t : ℝ} {y : X} (h : (t, y) ∈ S) : |t| ≤ |ε| ∧ y = x :=
    ⟨by simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h.1, h.2⟩
  have hdist : ∀ z ∈ S, ‖z - (0, x)‖ ≤ |ε| := by
    rintro ⟨t, y⟩ h
    obtain ⟨ht, rfl⟩ := hS h
    simp [Prod.norm_def, ht]
  have hdiff (z : ℝ × X) (h : z ∈ S) : ContDiffAt ℝ 3 f z := by
    obtain ⟨t, y⟩ := z
    obtain ⟨ht, rfl⟩ := hS h
    exact hs _ ht
  have hbound (z : ℝ × X) (h : z ∈ S) :
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L ∧
      hessNorm (fderiv ℝ f) z ≤ L := by
    obtain ⟨t, y⟩ := z
    obtain ⟨ht, rfl⟩ := hS h
    exact hb _ ht
  have hd (z : ℝ × X) (h : z ∈ S) : ContDiffAt ℝ 2 (fderiv ℝ f) z :=
    (hdiff z h).fderiv_right (by norm_num)
  have h₁ := (quadratic hc h₀ hε hdist hL
    (fun z h => (hdiff z h).differentiableAt (by norm_num))
    (fun z h => (hd z h).differentiableAt two_ne_zero) (fun z h => (hbound z h).1)).1
  have h₂ := (quadratic hc h₀ hε hdist hL
    (fun z h => (hd z h).differentiableAt two_ne_zero)
    (fun z h => ((hd z h).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (fun z h => (hbound z h).2)).1
  have hx := hdiff _ h₀
  have hjet := zero_jet (hx.differentiableAt (by norm_num))
    (hz.mono (fun _ h => h.1)) hz.self_of_nhds.2
  simp [hz.self_of_nhds.1, hjet, sq_abs] at h₁
  refine ⟨h₁, ?_⟩
  intro v
  have hmix := mixed_zero (hx.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) hz ε v
  rw [hjet, sub_zero, Prod.mk_sub_mk, sub_zero, sub_self, sq_abs] at h₂
  have he := (ContinuousLinearMap.le_opNorm
    (fderiv ℝ f (ε, x) - fderiv ℝ (fderiv ℝ f) (0, x) (ε, 0)) (0, v)).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  change ‖fderiv ℝ f (ε, x) (0, v) - fderiv ℝ (fderiv ℝ f) (0, x) (ε, 0) (0, v)‖ ≤
    L * ε ^ 2 * ‖((0 : ℝ), v)‖ at he
  rw [hmix, sub_zero, Prod.norm_def] at he
  simpa only [norm_zero, max_eq_right (norm_nonneg _)] using he

end Taylor

open Increments

abbrev Datum := ℝ × SlowPair × SlowPair

variable {c : ContDiffBump (0 : ℝ)} {T : Datum → SlowPair} {H : SlowPair → SlowPair}
  {R r ρ L ε : ℝ} {a z η : SlowPair}

/-- Local conditions on a lifted return. Only the nominal slice,
its first detuning variation and ordinary smoothness are needed. -/
structure Return (c : ContDiffBump (0 : ℝ)) (T : Datum → SlowPair)
    (H : SlowPair → SlowPair) (R : ℝ) : Prop where
  planar : ∀ a, ‖a‖ ≤ R → ContDiffAt ℝ 3 H a
  smooth : ∀ a, ‖a‖ ≤ R → ∀ η, ‖η‖ ≤ c.rOut → ContDiffAt ℝ 3 T (0, a, η)
  nominal : ∀ a, ‖a‖ ≤ R → ∀ η, ‖η‖ ≤ c.rOut → T (0, a, η) = H a
  first : ∀ a, ‖a‖ ≤ R → ∀ η, ‖η‖ ≤ c.rOut →
    HasDerivAt (fun t => T (t, a, η)) 0 0

/-- The clipped correction to the nominal return. -/
def correction (c : ContDiffBump (0 : ℝ)) (T : Datum → SlowPair)
    (H : SlowPair → SlowPair) (u : Datum) : SlowPair :=
  clip c (fun p : ℝ × SlowPair => fun y => T (p.1, p.2, y) - H p.2) (u.1, u.2.1) u.2.2

/-- The nonlinear remainder with the nominal linear part subtracted. -/
def Q (c : ContDiffBump (0 : ℝ)) (T : Datum → SlowPair) (H : SlowPair → SlowPair)
    (ε : ℝ) (a z η : SlowPair) : SlowPair :=
  H (a + z) - H a - fderiv ℝ H a z + correction c T H (ε, a + z, η)

theorem Q_inner (c : ContDiffBump (0 : ℝ)) (T : Datum → SlowPair)
    (H : SlowPair → SlowPair) (ε : ℝ) (a z : SlowPair) (hη : ‖η‖ ≤ c.rIn) :
    H a + (fderiv ℝ H a z + Q c T H ε a z η) = T (ε, a + z, η) := by
  rw [Q, correction, clip_inner _ _ _ hη]
  dsimp
  abel

theorem correction_outer {u : Datum} (hη : c.rOut < ‖u.2.2‖) :
    correction c T H =ᶠ[𝓝 u] (fun _ => 0) := by
  filter_upwards [(continuousAt_snd.snd.norm.eventually (lt_mem_nhds hη))] with y hy
  exact clip_outer c _ _ (x := y.2.2) (le_of_lt hy)

namespace Return

variable (h : Return c T H R)

include h

theorem correction_zero (ha : ‖a‖ ≤ R) (η : SlowPair) :
    correction c T H (0, a, η) = 0 ∧
      HasDerivAt (fun t => correction c T H (t, a, η)) 0 0 := by
  rcases le_or_gt ‖η‖ c.rOut with hη | hη
  · have hd := ((h.first a ha η hη).sub_const (H a)).const_smul (c η.1 * c η.2)
    rw [smul_zero] at hd
    exact ⟨by simp only [correction, clip, h.nominal a ha η hη, sub_self, smul_zero], hd⟩
  · have he (t : ℝ) : correction c T H (t, a, η) = 0 :=
      (correction_outer (T := T) (H := H) (u := (t, a, η)) hη).eq_of_nhds
    exact ⟨he 0, (hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall he)⟩

theorem correction_smooth (ha : ‖a‖ ≤ R) (η : SlowPair) :
    ContDiffAt ℝ 3 (correction c T H) (0, a, η) := by
  rcases le_or_gt ‖η‖ c.rOut with hη | hη
  · have hb : ContDiff ℝ 3 c := c.contDiff
    have hp : ContDiffAt ℝ 3 (fun u : Datum => H u.2.1) (0, a, η) :=
      (h.planar a ha).comp _ (f := fun u : Datum => u.2.1) contDiffAt_snd.fst
    exact ((hb.contDiffAt.comp _ contDiffAt_snd.snd.fst).mul
      (hb.contDiffAt.comp _ contDiffAt_snd.snd.snd)).smul ((h.smooth a ha η hη).sub hp)
  · exact contDiffAt_const.congr_of_eventuallyEq (correction_outer hη)

theorem smooth_tube :
    ∃ r > 0, ∀ ε : ℝ, |ε| ≤ r → ∀ a, ‖a‖ ≤ R → ∀ η,
      ContDiffAt ℝ 3 (correction c T H) (ε, a, η) := by
  let K := closedBall (0 : SlowPair) R ×ˢ closedBall (0 : SlowPair) c.rOut
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ K, ContDiffAt ℝ 3 (correction c T H) (t, y) := by
    apply hk.eventually_forall_of_forall_eventually
    intro y hy
    exact (h.correction_smooth (a := y.1) (by simpa [mem_closedBall] using hy.1) y.2).eventually
      (by norm_num)
  obtain ⟨r, hr, ht⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hu
  refine ⟨r, hr, fun ε he a ha η => ?_⟩
  rcases le_or_gt ‖η‖ c.rOut with hη | hη
  · exact ht (by simpa [mem_closedBall] using he) (a, η)
      ⟨by simpa [mem_closedBall] using ha, by simpa [mem_closedBall] using hη⟩
  · exact contDiffAt_const.congr_of_eventuallyEq (correction_outer hη)

end Return

private theorem second_bound {f : X → Y} {K : Set X} (hk : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 2 f z) :
    ∃ L ≥ 0, ∀ z ∈ K, hessNorm f z ≤ L := by
  obtain ⟨L, hL⟩ := hk.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ f)) (fun z hz =>
      (((hf z hz).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
        one_ne_zero).continuousWithinAt)
  exact ⟨max 0 L, le_max_left _ _, fun z hz => (hL z hz).trans (le_max_right _ _)⟩

private theorem off_support {f : X → Y} {x : X}
    (he : f =ᶠ[𝓝 x] (fun _ => 0)) :
    fderiv ℝ f =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  rw [hy.fderiv_eq, fderiv_const_apply]

private theorem hess_off_support {f : X → Y} {x : X}
    (he : f =ᶠ[𝓝 x] (fun _ => 0)) :
    hessNorm f x = 0 := by
  rw [hessNorm, (off_support he).fderiv_eq, fderiv_const_apply]
  exact norm_zero (E := X →L[ℝ] X →L[ℝ] Y)

/-- Uniform bounds for the planar and lifted maps. The same constants
work at every planar centre of the prescribed compact set. -/
structure Uniform (c : ContDiffBump (0 : ℝ)) (T : Datum → SlowPair)
    (H : SlowPair → SlowPair) (R r L : ℝ) : Prop extends Return c T H R where
  nonneg : 0 ≤ L
  planar_hess : ∀ a, ‖a‖ ≤ R → hessNorm H a ≤ L
  tube : ∀ ε : ℝ, |ε| ≤ r → ∀ a, ‖a‖ ≤ R → ∀ η,
    ContDiffAt ℝ 3 (correction c T H) (ε, a, η)
  bound : ∀ ε : ℝ, |ε| ≤ r → ∀ a, ‖a‖ ≤ R → ∀ η,
    hessNorm (correction c T H) (ε, a, η) ≤ L ∧
    hessNorm (fderiv ℝ (correction c T H)) (ε, a, η) ≤ L

theorem Return.uniform (h : Return c T H R) : ∃ r > 0, ∃ L, Uniform c T H R r L := by
  obtain ⟨r, hr, hs⟩ := h.smooth_tube
  let K := closedBall (0 : ℝ) r ×ˢ
    closedBall (0 : SlowPair) R ×ˢ closedBall (0 : SlowPair) c.rOut
  have hk : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hd (u : Datum) (hu : u ∈ K) : ContDiffAt ℝ 3 (correction c T H) u :=
    hs u.1 (by simpa [mem_closedBall] using hu.1) u.2.1
      (by simpa [mem_closedBall] using hu.2.1) u.2.2
  obtain ⟨L₀, h₀, hb₀⟩ := second_bound (f := H) (isCompact_closedBall 0 R)
    (fun z hz => (h.planar z (by simpa [mem_closedBall] using hz)).of_le (by norm_num))
  obtain ⟨L₁, _, hb₁⟩ := second_bound (f := correction c T H) hk
    (fun z hz => (hd z hz).of_le (by norm_num))
  obtain ⟨L₂, _, hb₂⟩ := second_bound (f := fderiv ℝ (correction c T H)) hk
    (fun z hz => (hd z hz).fderiv_right (by norm_num))
  let L := max L₀ (max L₁ L₂)
  have hL₀ : L₀ ≤ L := le_max_left _ _
  have hL₁ : L₁ ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL₂ : L₂ ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨r, hr, L, h, h₀.trans hL₀, fun z hz =>
    (hb₀ z (by simpa [mem_closedBall] using hz)).trans hL₀, hs, ?_⟩
  intro ε he a ha η
  rcases le_or_gt ‖η‖ c.rOut with hη | hη
  · have hm : (ε, a, η) ∈ K := ⟨by simpa [mem_closedBall] using he,
      by simpa [mem_closedBall] using ha, by simpa [mem_closedBall] using hη⟩
    exact ⟨(hb₁ _ hm).trans hL₁, (hb₂ _ hm).trans hL₂⟩
  · have hout := correction_outer (u := (ε, a, η)) (T := T) (H := H) hη
    rw [hess_off_support hout, hess_off_support (off_support hout)]
    exact ⟨h₀.trans hL₀, h₀.trans hL₀⟩

namespace Uniform

variable (h : Uniform c T H R r L)

include h

theorem correction_estimate (he : |ε| ≤ r) (ha : ‖a‖ < R) (η : SlowPair) :
    ‖correction c T H (ε, a, η)‖ ≤ L * ε ^ 2 ∧
    ∀ v : SlowPair × SlowPair,
      ‖fderiv ℝ (correction c T H) (ε, a, η) (0, v)‖ ≤ L * ε ^ 2 * ‖v‖ := by
  apply detuning_quadratic (fun t ht => h.tube t (ht.trans he) a ha.le η) _
    h.nonneg (fun t ht => h.bound t (ht.trans he) a ha.le η)
  filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds ha)] with y hy
  exact h.toReturn.correction_zero (a := y.1) (le_of_lt hy) y.2

theorem planar_estimate (haz : ‖a‖ + ‖z‖ ≤ R) :
    ‖H (a + z) - H a - fderiv ℝ H a z‖ ≤ L * ‖z‖ ^ 2 ∧
      ‖fderiv ℝ H (a + z) - fderiv ℝ H a‖ ≤ L * ‖z‖ := by
  let S := closedBall a ‖z‖
  have hdist (y : SlowPair) (hy : y ∈ S) : ‖y - a‖ ≤ ‖z‖ := by
    simpa only [S, mem_closedBall, dist_eq_norm] using hy
  have hY (y : SlowPair) (hy : y ∈ S) : ‖y‖ ≤ R := by
    exact (norm_le_norm_sub_add y a).trans ((add_le_add_left (hdist y hy) _).trans
      (by linarith))
  have hs : a + z ∈ S := by simp [S, mem_closedBall, dist_eq_norm]
  have hd (y : SlowPair) (hy : y ∈ S) : ContDiffAt ℝ 3 H y := h.planar y (hY y hy)
  simpa only [add_sub_cancel_left] using quadratic (f := H) (convex_closedBall a ‖z‖)
    (mem_closedBall_self (norm_nonneg z)) hs hdist h.nonneg
    (fun y hy => (hd y hy).differentiableAt (by norm_num))
    (fun y hy => ((hd y hy).fderiv_right (m := 2) (by norm_num)).differentiableAt two_ne_zero)
    (fun y hy => h.planar_hess y (hY y hy))

theorem estimate (he : |ε| ≤ r) (haz : ‖a‖ + ‖z‖ < R) (η : SlowPair) :
    ‖Q c T H ε a z η‖ ≤ L * (‖z‖ ^ 2 + ε ^ 2) := by
  rw [Q, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h.planar_estimate haz.le).1
    (h.correction_estimate he ((norm_add_le a z).trans_lt haz) η).1)

theorem fast_origin (he : |ε| ≤ r) (ha : ‖a‖ < R) (η : SlowPair) :
    ‖Q c T H ε a 0 η‖ ≤ L * ε ^ 2 := by
  simpa using h.estimate he (z := 0) (by simpa using ha) η

theorem fast_smooth (he : |ε| ≤ r) (haz : ‖a‖ + ‖z‖ < R) (η : SlowPair) :
    ContDiffAt ℝ 3 (fun u : SlowPair × SlowPair => Q c T H ε a u.1 u.2) (z, η) := by
  have ha := ((norm_add_le a z).trans_lt haz).le
  have hz : ContDiffAt ℝ 3 (fun u : SlowPair × SlowPair => a + u.1) (z, η) :=
    contDiffAt_const.add contDiffAt_fst
  have hv := (h.planar _ ha).comp (z, η) (f := fun u => a + u.1) hz
  have hw := (h.tube ε he _ ha η).comp (z, η)
    (f := fun u => (ε, a + u.1, u.2)) (contDiffAt_const.prodMk (hz.prodMk contDiffAt_snd))
  exact ((hv.sub contDiffAt_const).sub
    ((fderiv ℝ H a).contDiff.contDiffAt.comp _ contDiffAt_fst)).add hw

theorem fast_z (he : |ε| ≤ r) (haz : ‖a‖ + ‖z‖ < R) (η : SlowPair) :
    ‖fderiv ℝ (fun w => Q c T H ε a w η) z‖ ≤ L * (‖z‖ + ε ^ 2) := by
  have ha := (norm_add_le a z).trans_lt haz
  have hx : HasFDerivAt (fun w => a + w) (ContinuousLinearMap.id ℝ _) z :=
    (hasFDerivAt_id z).const_add a
  have hv := ((h.planar _ ha.le).differentiableAt (by norm_num)).hasFDerivAt.comp z hx
  have hC := ((h.tube ε he _ ha.le η).differentiableAt (by norm_num)).hasFDerivAt
  have hw := hC.comp z ((hasFDerivAt_const ε z).prodMk
    (hx.prodMk (hasFDerivAt_const η z)))
  have hQ := ((hv.sub_const (H a)).sub (fderiv ℝ H a).hasFDerivAt).add hw
  rw [show fderiv ℝ (fun w => Q c T H ε a w η) z = _ from hQ.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.nonneg
    (add_nonneg (norm_nonneg _) (sq_nonneg _)))
  intro v
  change ‖(fderiv ℝ H (a + z) - fderiv ℝ H a) v +
    fderiv ℝ (correction c T H) (ε, a + z, η) (0, v, 0)‖ ≤ _
  have h1 := ((fderiv ℝ H (a + z) - fderiv ℝ H a).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h.planar_estimate haz.le).2 (norm_nonneg _))
  have h2 := (h.correction_estimate he ha η).2 (v, 0)
  rw [show ‖(v, (0 : SlowPair))‖ = ‖v‖ by simp [Prod.norm_def]] at h2
  rw [mul_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem fast_η (he : |ε| ≤ r) (haz : ‖a‖ + ‖z‖ < R) (η : SlowPair) :
    ‖fderiv ℝ (Q c T H ε a z) η‖ ≤ L * ε ^ 2 := by
  have ha := (norm_add_le a z).trans_lt haz
  have hC := ((h.tube ε he _ ha.le η).differentiableAt (by norm_num)).hasFDerivAt
  have hw := hC.comp η ((hasFDerivAt_const ε η).prodMk
    (hasFDerivAt_prodMk_right (a + z) η))
  have hQ := hw.const_add (H (a + z) - H a - fderiv ℝ H a z)
  rw [show fderiv ℝ (Q c T H ε a z) η = _ from hQ.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.nonneg (sq_nonneg _))
  intro v
  have h2 := (h.correction_estimate he ha η).2 (0, v)
  rw [show ‖((0 : SlowPair), v)‖ = ‖v‖ by simp [Prod.norm_def]] at h2
  exact h2



theorem mono {r' L' : ℝ} (hr : r' ≤ r) (hL : L ≤ L') : Uniform c T H R r' L' :=
  ⟨h.toReturn, h.nonneg.trans hL, fun a ha => (h.planar_hess a ha).trans hL,
    fun t ht => h.tube t (ht.trans hr), fun t ht a ha η =>
      let hb := h.bound t (ht.trans hr) a ha η
      ⟨hb.1.trans hL, hb.2.trans hL⟩⟩

end Uniform

section Table

variable {ι : Type*} [Finite ι] {T : ι → Datum → SlowPair} {H : ι → SlowPair → SlowPair}

/-- The same smallness threshold and constants work on a finite set of charts. -/
theorem uniform_table (h : ∀ i, Return c (T i) (H i) R) :
    ∃ r > 0, ∃ L ≥ 0, ∀ i, Uniform c (T i) (H i) R r L := by
  choose r hr L hL using fun i => (h i).uniform
  obtain ⟨M, hM⟩ := (Set.finite_range L).bddAbove
  have hrall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |t| ≤ r i := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_abs.continuousAt.eventually
      (gt_mem_nhds (by simpa using hr i : |(0 : ℝ)| < r i))).mono fun _ h => le_of_lt h
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hrall
  have he : δ ∈ closedBall (0 : ℝ) δ := by simp [mem_closedBall, abs_of_pos hδ]
  refine ⟨δ, hδ, max 0 M, le_max_left _ _, fun i => (hL i).mono ?_ ?_⟩
  · exact (le_abs_self δ).trans (hb he i)
  · exact (hM (mem_range_self i)).trans (le_max_right _ _)

end Table

/-- The four estimates in the fast row of block matching, at one hit. -/
structure FastBounds (B : SlowPair → SlowPair → SlowPair) (ε M L : ℝ) : Prop where
  origin : ∀ η, ‖B 0 η‖ ≤ L * ε ^ 2
  smooth : ∀ z, ‖z‖ ≤ M * ε ^ 2 → ∀ η,
    DifferentiableAt ℝ (fun u : SlowPair × SlowPair => B u.1 u.2) (z, η)
  dz : ∀ z, ‖z‖ ≤ M * ε ^ 2 → ∀ η,
    ‖fderiv ℝ (fun w => B w η) z‖ ≤ L * (‖z‖ + ε ^ 2)
  dη : ∀ z, ‖z‖ ≤ M * ε ^ 2 → ∀ η,
    ‖fderiv ℝ (B z) η‖ ≤ L * ε ^ 2

theorem FastBounds.weaken {B : SlowPair → SlowPair → SlowPair} {M L' : ℝ}
    (h : FastBounds B ε M L) (hL : L ≤ L') : FastBounds B ε M L' :=
  ⟨fun η => (h.origin η).trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _)),
    h.smooth, fun z hz η => (h.dz z hz η).trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (norm_nonneg _) (sq_nonneg _))),
    fun z hz η => (h.dη z hz η).trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _))⟩

theorem Uniform.fast_bounds {M A : ℝ}
    (h : Uniform c T H R r L) (he : |ε| ≤ r) (ha : ‖a‖ ≤ A)
    (hA : A < R) (hM : A + M * ε ^ 2 < R) :
    FastBounds (Q c T H ε a) ε M L := by
  have hsmall (z : SlowPair) (hz : ‖z‖ ≤ M * ε ^ 2) :
      ‖a‖ + ‖z‖ < R := (add_le_add ha hz).trans_lt hM
  exact ⟨h.fast_origin he (ha.trans_lt hA),
    fun z hz η => (h.fast_smooth he (hsmall z hz) η).differentiableAt (by norm_num),
    fun z hz => h.fast_z he (hsmall z hz), fun z hz => h.fast_η he (hsmall z hz)⟩

/-- The constant is chosen before the radius multiplier of the matching
box. Only the detuning threshold depends on that multiplier. -/
theorem fast_table {ι : Type*} [Finite ι] {T : ι → Datum → SlowPair}
    {H : ι → SlowPair → SlowPair} {A : ℝ} (hA : A < R)
    (h : ∀ i, Return c (T i) (H i) R) :
    ∃ L ≥ 0, ∀ M : ℝ, ∀ᶠ ε : ℝ in 𝓝 0, ∀ i a, ‖a‖ ≤ A →
      FastBounds (Q c (T i) (H i) ε a) ε M L := by
  obtain ⟨r, hr, L, hL, ht⟩ := uniform_table h
  refine ⟨L, hL, fun M => ?_⟩
  have hc : Continuous (fun t : ℝ => A + M * t ^ 2) := by fun_prop
  filter_upwards [continuous_abs.continuousAt.eventually
    (gt_mem_nhds (by simpa using hr : |(0 : ℝ)| < r)),
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hA : A + M * 0 ^ 2 < R))]
    with ε hε hM i a ha
  exact (ht i).fast_bounds (le_of_lt hε) ha hA hM

end Kirchhoff.Slow.FastRemainder
