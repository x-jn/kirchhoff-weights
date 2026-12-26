module

public import Kirchhoff.Certificate.Input
public import Kirchhoff.Certificate.FirstReturn
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiation at the next low-mode return

The event surface is fixed by the low velocity. A local implicit zero agrees
with the first positive zero by transversality at both ends and compactness of
the closed flight interval. This separates finding the *first* return at the
reference orbit from differentiation in a neighbourhood of that orbit.

The derivatives below act on arbitrary input directions. In particular a
column may already include a change of input frame.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Kirchhoff.Certificate.Event

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {z : E} {t : ℝ}

variable {p : E × ℝ → ℝ} {τ : E → ℝ}

/-- The derivative in the time direction, written as the second partial map. -/
theorem time_partial {f : E × ℝ → F} {v : F}
    (hf : DifferentiableAt ℝ f (z, t)) (hv : HasDerivAt (fun s => f (z, s)) v t) :
    fderiv ℝ f (z, t) ∘L .inr ℝ E ℝ = ContinuousLinearMap.toSpanSingleton ℝ v :=
  (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)).unique hv.hasFDerivAt

/-- Transversality is precisely the invertibility needed for the implicit function theorem. -/
theorem time_partial_invertible {a : ℝ}
    (hp : DifferentiableAt ℝ p (z, t)) (ha : HasDerivAt (fun s => p (z, s)) a t)
    (h : a ≠ 0) :
    (fderiv ℝ p (z, t) ∘L .inr ℝ E ℝ).IsInvertible := by
  rw [time_partial hp ha]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ a⁻¹)
  · ext
    simp [h]
  · ext
    simp [h]

/-- A smooth branch of the zero set with its local two-sided uniqueness property. -/
theorem exists_time [CompleteSpace E] {a : ℝ}
    (hp : ContDiffAt ℝ ∞ p (z, t)) (hroot : p (z, t) = 0)
    (ha : HasDerivAt (fun s => p (z, s)) a t) (h : a ≠ 0) :
    ∃ τ : E → ℝ, τ z = t ∧ ContDiffAt ℝ ∞ τ z ∧
      (∀ᶠ x in 𝓝 z, p (x, τ x) = 0) ∧
      (∀ᶠ w in 𝓝 (z, t), p w = 0 ↔ τ w.1 = w.2) := by
  have hd : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi := time_partial_invertible (hp.differentiableAt hd) ha h
  refine ⟨hp.implicitFunction hd hi, hp.implicitFunction_apply_self hd hi,
    hp.contDiffAt_implicitFunction hd hi, ?_, ?_⟩
  · simpa only [hroot] using hp.eventually_apply_implicitFunction hd hi
  · simpa only [hroot] using hp.eventually_apply_eq_iff_implicitFunction hd hi

/-- Chain rule for evaluating a flight at a variable return time. -/
theorem fderiv_at_time {f : E × ℝ → F} {v : F}
    (hf : DifferentiableAt ℝ f (z, t)) (hv : HasDerivAt (fun s => f (z, s)) v t)
    (hτ : DifferentiableAt ℝ τ z) (ht : τ z = t) (d : E) :
    fderiv ℝ (fun x => f (x, τ x)) z d =
      fderiv ℝ (fun x => f (x, t)) z d + fderiv ℝ τ z d • v := by
  subst t
  have hs := hf.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hτ.hasFDerivAt)
  have hc := hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z (τ z))
  have hv' (a : ℝ) : fderiv ℝ f (z, τ z) (0, a) = a • v :=
    DFunLike.congr_fun (time_partial hf hv) a
  rw [show fderiv ℝ (fun x => f (x, τ x)) z = _ from hs.fderiv,
      show fderiv ℝ (fun x => f (x, τ z)) z = _ from hc.fderiv]
  change fderiv ℝ f (z, τ z) (d, fderiv ℝ τ z d) =
    fderiv ℝ f (z, τ z) (d, 0) + fderiv ℝ τ z d • v
  rw [← hv', ← map_add]
  simp

/-- The sign in the time correction is positive since the low acceleration is `-c*x`. -/
theorem time_derivative {x c : ℝ}
    (hp : DifferentiableAt ℝ p (z, t))
    (ha : HasDerivAt (fun s => p (z, s)) (-c * x) t) (hcx : c * x ≠ 0)
    (hτ : DifferentiableAt ℝ τ z) (ht : τ z = t)
    (hzero : ∀ᶠ w in 𝓝 z, p (w, τ w) = 0) (d : E) :
    fderiv ℝ τ z d = fderiv ℝ (fun w => p (w, t)) z d / (c * x) := by
  have heq : (fun w => p (w, τ w)) =ᶠ[𝓝 z] fun _ => 0 := hzero
  have h := fderiv_at_time hp ha hτ ht d
  rw [heq.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv, smul_eq_mul] at h
  change (0 : ℝ) = _ at h
  rw [eq_div_iff hcx]
  linarith

/-- The section uses the least *positive* zero. All uses below first exhibit this minimum. -/
def firstTime (p : E × ℝ → ℝ) (z : E) : ℝ := sInf {s : ℝ | 0 < s ∧ p (z, s) = 0}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem firstTime_eq (ht : 0 < t) (hrt : p (z, t) = 0)
    (hearly : ∀ s ∈ Ioo 0 t, p (z, s) ≠ 0) :
    firstTime p z = t := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ht, hrt⟩, ?_⟩
  rintro s ⟨hs, hp⟩
  exact le_of_not_gt fun h => hearly s ⟨hs, h⟩ hp

/-- At a transverse starting section, the initial zero remains isolated uniformly in the
parameters, since the constant zero is already an implicit solution. -/
theorem isolated_start [CompleteSpace E] {a : ℝ}
    (hp : ContDiffAt ℝ ∞ p (z, 0)) (h0 : ∀ᶠ w in 𝓝 z, p (w, 0) = 0)
    (ha : HasDerivAt (fun s => p (z, s)) a 0) (h : a ≠ 0) :
    ∀ᶠ w in 𝓝 (z, (0 : ℝ)), p w = 0 → w.2 = 0 := by
  obtain ⟨σ, _, _, _, hσ⟩ := exists_time hp h0.self_of_nhds ha h
  have hz : ∀ᶠ u in 𝓝 z, σ u = 0 := by
    have hinc : Tendsto (fun u => (u, (0 : ℝ))) (𝓝 z) (𝓝 (z, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hinc.eventually hσ, h0] with u h1 h2
    exact h1.mp h2
  filter_upwards [hσ, continuousAt_fst.tendsto.eventually hz] with w h1 h2 h3
  exact (h1.mp h3).symm.trans h2

omit [NormedSpace ℝ E] in
/-- Compactness of the whole flight interval excludes additional roots, including arbitrarily
near the two endpoints. The two local zero descriptions alone would not exclude earlier roots. -/
theorem firstTime_eventuallyEq
    (ht : 0 < t) (hτ : ContinuousAt τ z) (hτz : τ z = t)
    (hr : ∀ᶠ w in 𝓝 z, p (w, τ w) = 0)
    (hstart : ∀ᶠ w in 𝓝 (z, (0 : ℝ)), p w = 0 → w.2 = 0)
    (hend : ∀ᶠ w in 𝓝 (z, t), p w = 0 → τ w.1 = w.2)
    (hc : ∀ s ∈ Ioo 0 t, ContinuousAt p (z, s))
    (hearly : ∀ s ∈ Ioo 0 t, p (z, s) ≠ 0) :
    firstTime p =ᶠ[𝓝 z] τ := by
  let S := {w : E × ℝ | p w = 0 → w.2 = 0 ∨ τ w.1 = w.2}
  have hsubset : ({z} : Set E) ×ˢ Icc 0 t ⊆ interior S := by
    rintro ⟨u, s⟩ ⟨hu, hs⟩
    change u = z at hu
    subst u
    change s ∈ Icc 0 t at hs
    apply mem_interior_iff_mem_nhds.mpr
    rcases hs.1.eq_or_lt with h | h
    · subst s
      filter_upwards [hstart] with w hw hzero
      exact Or.inl (hw hzero)
    rcases hs.2.eq_or_lt with h' | h'
    · subst s
      filter_upwards [hend] with w hw hzero
      exact Or.inr (hw hzero)
    filter_upwards [(hc s ⟨h, h'⟩).eventually_ne (hearly s ⟨h, h'⟩)] with w hw hzero
    exact (hw hzero).elim
  obtain ⟨u, v, hu, hv, hzu, hsv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hsubset
  have hvt : v ∈ 𝓝 t := hv.mem_nhds (hsv ⟨ht.le, le_rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hvt
  have hpos : ∀ᶠ w in 𝓝 z, 0 < τ w :=
    continuousAt_const.eventually_lt hτ (by simpa only [hτz] using ht)
  have hnear : ∀ᶠ w in 𝓝 z, τ w < t + ε :=
    hτ.eventually_lt continuousAt_const (by rw [hτz]; exact lt_add_of_pos_right t hε)
  filter_upwards [hu.mem_nhds (hzu rfl), hr, hpos, hnear] with w hw hrw hτw hεw
  apply firstTime_eq hτw hrw
  rintro s ⟨h0, h1⟩ hs
  have hsv' : s ∈ v := by
    rcases le_or_gt s t with h | h
    · exact hsv ⟨h0.le, h⟩
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
      linarith
  have hn : (w, s) ∈ S := interior_subset (huv ⟨hw, hsv'⟩)
  exact (hn hs).elim (ne_of_gt h0) (ne_of_gt h1)

/-- Combined implicit-function and first-return criterion. The hypothesis excluding
intermediate roots concerns only the reference trajectory. -/
theorem firstTime_smooth [CompleteSpace E] {a b : ℝ}
    (hp0 : ContDiffAt ℝ ∞ p (z, 0)) (h0 : ∀ᶠ w in 𝓝 z, p (w, 0) = 0)
    (ha : HasDerivAt (fun s => p (z, s)) a 0) (ha0 : a ≠ 0)
    (hp : ContDiffAt ℝ ∞ p (z, t)) (ht : 0 < t) (hrt : p (z, t) = 0)
    (hb : HasDerivAt (fun s => p (z, s)) b t) (hb0 : b ≠ 0)
    (hc : ∀ s ∈ Ioo 0 t, ContinuousAt p (z, s))
    (hearly : ∀ s ∈ Ioo 0 t, p (z, s) ≠ 0) :
    firstTime p z = t ∧ ContDiffAt ℝ ∞ (firstTime p) z ∧
      ∀ᶠ w in 𝓝 z, p (w, firstTime p w) = 0 := by
  obtain ⟨τ, hτz, hτ, hzero, hlocal⟩ := exists_time hp hrt hb hb0
  have heq := firstTime_eventuallyEq ht hτ.continuousAt hτz hzero
    (isolated_start hp0 h0 ha ha0) (hlocal.mono fun _ hw => hw.mp) hc hearly
  refine ⟨firstTime_eq ht hrt hearly, hτ.congr_of_eventuallyEq heq, ?_⟩
  filter_upwards [heq, hzero] with w hw hzw
  rw [hw]
  exact hzw

/-- For the low oscillator, the short-interval estimate proves the missing global hypothesis
of the smooth first-return criterion. The velocity starts zero on the entire local section. -/
theorem oscillator_firstTime [CompleteSpace E] {x c : ℝ → ℝ}
    (hp : ∀ s, ContDiffAt ℝ ∞ p (z, s)) (h0 : ∀ᶠ w in 𝓝 z, p (w, 0) = 0)
    (hx : ∀ s, HasDerivAt x (p (z, s)) s)
    (hacc : ∀ s, HasDerivAt (fun r => p (z, r)) (-c s * x s) s)
    (hc : ∀ s, 0 < c s ∧ c s ≤ 2001 / 2000) (hx0 : 0 < x 0)
    (ht : 0 < t) (hT : t ≤ 401 / 100) (hxt : x t < 0) (hrt : p (z, t) = 0) :
    firstTime p z = t ∧ ContDiffAt ℝ ∞ (firstTime p) z ∧
      ∀ᶠ w in 𝓝 z, p (w, firstTime p w) = 0 := by
  have hn := FirstReturn.no_earlier_zero (p := fun r => p (z, r)) hx hacc hc hx0
    h0.self_of_nhds hT hxt hrt
  exact firstTime_smooth (hp 0) h0 (hacc 0)
    (mul_ne_zero (neg_ne_zero.mpr (hc 0).1.ne') hx0.ne') (hp t) ht hrt (hacc t)
    (mul_ne_zero (neg_ne_zero.mpr (hc t).1.ne') hxt.ne)
    (fun s _ => (hp s).continuousAt) hn

/-- Higher-pair sign after the common negation and the additional flip at the exit of B. -/
def highSign (i : ℕ) : ℝ := if i = 90 then 1 else -1

@[simp] theorem highSign_exit : highSign 90 = 1 := by simp [highSign]

theorem highSign_before {i : ℕ} (hi : i < 90) : highSign i = -1 := by simp [highSign, hi.ne]

@[simp] theorem highSign_sq (i : ℕ) : highSign i ^ 2 = 1 := by
  unfold highSign
  split <;> norm_num

/-- Negating both pairs gives `-1` on the higher pair. Node 90 negates it once more. -/
theorem highSign_restore (i : ℕ) (w : ℝ × ℝ) :
    highSign i • w = if i = 90 then -(-w) else -w := by
  unfold highSign
  split <;> simp

/-- Higher-pair output immediately before the sign changes. -/
def rawReturn (τ : E → ℝ) (y v : E × ℝ → ℝ) (w : E) : ℝ × ℝ :=
  (y (w, τ w), v (w, τ w))

/-- Section map after both prescribed sign changes. -/
def signedReturn (i : ℕ) (τ : E → ℝ) (y v : E × ℝ → ℝ) : E → ℝ × ℝ :=
  highSign i • rawReturn τ y v

/-- The physical variation in the higher pair after correcting the event time. -/
def raw_column (g x c y v δp δy δv : ℝ) : ℝ × ℝ :=
  (δy + g * v * (δp / (x * c)), δv - g * c * y * (δp / (x * c)))

/-- In second-order coordinates `ẏ = g v` and `δẏ = g δv`. -/
theorem raw_column_secondOrder {g x c y v δp δy δv dy δdy : ℝ}
    (hg : g ≠ 0) (hy : dy = g * v) (hδ : δdy = g * δv) :
    raw_column g x c y v δp δy δv =
      (δy + dy * (δp / (x * c)), δdy / g - g * c * y * (δp / (x * c))) := by
  simp [raw_column, hy, hδ, hg]

variable {y v : E × ℝ → ℝ} {g x c : ℝ}

theorem contDiffAt_signedReturn (i : ℕ)
    (hy : ContDiffAt ℝ ∞ y (z, t)) (hv : ContDiffAt ℝ ∞ v (z, t))
    (hτ : ContDiffAt ℝ ∞ τ z) (ht : τ z = t) :
    ContDiffAt ℝ ∞ (signedReturn i τ y v) z := by
  subst t
  have he := (contDiffAt_id (𝕜 := ℝ)).prodMk hτ
  exact contDiffAt_const.smul ((hy.comp z he).prodMk (hv.comp z he))

private theorem diff_at_time {f : E × ℝ → F}
    (hf : DifferentiableAt ℝ f (z, t)) (hτ : DifferentiableAt ℝ τ z) (ht : τ z = t) :
    DifferentiableAt ℝ (fun w => f (w, τ w)) z := by
  subst t
  exact hf.comp z (differentiableAt_id.prodMk hτ)

/-- Fixed-time variations in all three physical coordinates determine the corrected
section derivative. The input direction may be either column of the source frame. -/
theorem raw_return_column
    (hp : DifferentiableAt ℝ p (z, t))
    (ha : HasDerivAt (fun s => p (z, s)) (-c * x) t) (hcx : c * x ≠ 0)
    (hy : DifferentiableAt ℝ y (z, t)) (hv : DifferentiableAt ℝ v (z, t))
    (hdy : HasDerivAt (fun s => y (z, s)) (g * v (z, t)) t)
    (hdv : HasDerivAt (fun s => v (z, s)) (-g * c * y (z, t)) t)
    (hτ : DifferentiableAt ℝ τ z) (ht : τ z = t)
    (hzero : ∀ᶠ w in 𝓝 z, p (w, τ w) = 0) (d : E) :
    fderiv ℝ (rawReturn τ y v) z d =
      raw_column g x c (y (z, t)) (v (z, t))
        (fderiv ℝ (fun w => p (w, t)) z d)
        (fderiv ℝ (fun w => y (w, t)) z d)
        (fderiv ℝ (fun w => v (w, t)) z d) := by
  unfold rawReturn
  rw [(diff_at_time hy hτ ht).fderiv_prodMk (diff_at_time hv hτ ht),
      ContinuousLinearMap.prod_apply, fderiv_at_time hy hdy hτ ht,
      fderiv_at_time hv hdv hτ ht, time_derivative hp ha hcx hτ ht hzero]
  unfold raw_column
  rw [mul_comm x c]
  simp only [smul_eq_mul]
  congr 1 <;> ring

/-- Sign restoration acts on both columns as it does on the centre. -/
theorem signed_return_column (i : ℕ)
    (hp : DifferentiableAt ℝ p (z, t))
    (ha : HasDerivAt (fun s => p (z, s)) (-c * x) t) (hcx : c * x ≠ 0)
    (hy : DifferentiableAt ℝ y (z, t)) (hv : DifferentiableAt ℝ v (z, t))
    (hdy : HasDerivAt (fun s => y (z, s)) (g * v (z, t)) t)
    (hdv : HasDerivAt (fun s => v (z, s)) (-g * c * y (z, t)) t)
    (hτ : DifferentiableAt ℝ τ z) (ht : τ z = t)
    (hzero : ∀ᶠ w in 𝓝 z, p (w, τ w) = 0) (d : E) :
    fderiv ℝ (signedReturn i τ y v) z d =
      highSign i • raw_column g x c (y (z, t)) (v (z, t))
        (fderiv ℝ (fun w => p (w, t)) z d)
        (fderiv ℝ (fun w => y (w, t)) z d)
        (fderiv ℝ (fun w => v (w, t)) z d) := by
  have hr : DifferentiableAt ℝ (rawReturn τ y v) z :=
    (diff_at_time hy hτ ht).prodMk (diff_at_time hv hτ ht)
  unfold signedReturn
  rw [fderiv_const_smul hr]
  exact congrArg (fun r : ℝ × ℝ => highSign i • r)
    (raw_return_column hp ha hcx hy hv hdy hdv hτ ht hzero d)

/-! ## Receiving frames -/

/-- Linear part of the input chart in exact physical units. -/
def frameMap (r : Input) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (((r.a : ℝ) / frameDen) • X + ((r.b : ℝ) / frameDen) • Y).prod
    (((r.c : ℝ) / frameDen) • X + ((r.d : ℝ) / frameDen) • Y)

theorem frameMap_apply (r : Input) (w : ℝ × ℝ) :
    frameMap r w =
      ((r.a : ℝ) / frameDen * w.1 + (r.b : ℝ) / frameDen * w.2,
       (r.c : ℝ) / frameDen * w.1 + (r.d : ℝ) / frameDen * w.2) := rfl

/-- Projection onto the receiving frame. The determinant in the denominator
is taken *before* division of the integer frame entries by the frame scale. -/
def project (r : Input) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  let scale := (frameDen : ℝ) / r.det
  (scale • ((r.d : ℝ) • X - (r.b : ℝ) • Y)).prod
    (scale • ((r.a : ℝ) • Y - (r.c : ℝ) • X))

theorem project_apply (r : Input) (w : ℝ × ℝ) :
    project r w =
      ((frameDen : ℝ) * (r.d * w.1 - r.b * w.2) / r.det,
       (frameDen : ℝ) * (r.a * w.2 - r.c * w.1) / r.det) := by
  change ((frameDen : ℝ) / r.det * (r.d * w.1 - r.b * w.2),
          (frameDen : ℝ) / r.det * (r.a * w.2 - r.c * w.1)) = _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]

private theorem frameDen_ne_zero : (frameDen : ℝ) ≠ 0 := by
  exact_mod_cast (show frameDen ≠ 0 by decide)

theorem project_frameMap (r : Input) (hr : r.det ≠ 0) (w : ℝ × ℝ) :
    project r (frameMap r w) = w := by
  have hd : (r.det : ℝ) ≠ 0 := by exact_mod_cast hr
  have hs := frameDen_ne_zero
  rw [project_apply, frameMap_apply]
  ext <;> dsimp <;> field_simp <;> simp only [Input.det, Int.cast_sub, Int.cast_mul] <;> ring

theorem frameMap_project (r : Input) (hr : r.det ≠ 0) (w : ℝ × ℝ) :
    frameMap r (project r w) = w := by
  have hd : (r.det : ℝ) ≠ 0 := by exact_mod_cast hr
  have hs := frameDen_ne_zero
  rw [frameMap_apply, project_apply]
  ext <;> dsimp <;> field_simp <;> simp only [Input.det, Int.cast_sub, Int.cast_mul] <;> ring

/-- Mutual inverse continuous linear changes of frame. -/
def frameEquiv (r : Input) (hr : r.det ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.ofContinuousLinearMap (frameMap r) (project r)
    (ContinuousLinearMap.ext (frameMap_project r hr))
    (ContinuousLinearMap.ext (project_frameMap r hr))

/-- Translate the image into the coordinates of the receiving box. -/
def projected (r : Input) (b : ℝ × ℝ) (f : E → ℝ × ℝ) (w : E) : ℝ × ℝ :=
  project r (f w - b)

theorem fderiv_projected (r : Input) (b : ℝ × ℝ) {f : E → ℝ × ℝ}
    (hf : DifferentiableAt ℝ f z) (d : E) :
    fderiv ℝ (projected r b f) z d = project r (fderiv ℝ f z d) := by
  have h := (project r).hasFDerivAt.comp z (hf.hasFDerivAt.sub_const b)
  exact DFunLike.congr_fun h.fderiv d

theorem contDiffAt_projected (r : Input) (b : ℝ × ℝ) {f : E → ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (projected r b f) z :=
  (project r).contDiff.contDiffAt.comp z (hf.sub contDiffAt_const)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The receiving frame recovers the original physical point. -/
theorem projected_recovers (r : Input) (hr : r.det ≠ 0) (b : ℝ × ℝ)
    (f : E → ℝ × ℝ) (z : E) :
    b + frameMap r (projected r b f z) = f z := by
  rw [projected, frameMap_project r hr, add_sub_cancel]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- With both charts in place, a frame-coordinate orbit is an orbit in physical coordinates. -/
theorem projected_eq_iff (r : Input) (hr : r.det ≠ 0) (b : ℝ × ℝ)
    (f : E → ℝ × ℝ) (z : E) (w : ℝ × ℝ) :
    projected r b f z = w ↔ f z = b + frameMap r w := by
  constructor
  · rintro rfl
    exact (projected_recovers r hr b f z).symm
  · intro h
    rw [projected, h, add_sub_cancel_left, project_frameMap r hr]

/-- Combine the short-flight criterion, exact first-time derivative, physical return,
node-dependent sign and affine projection. Here `z` denotes the input in the source frame,
so the two canonical choices of `d` give the columns tested by the mixed equations. -/
theorem projected_first_return [CompleteSpace E] (i : ℕ) (r : Input) (b : ℝ × ℝ)
    {X C : ℝ → ℝ} (hp : ∀ s, ContDiffAt ℝ ∞ p (z, s))
    (h0 : ∀ᶠ w in 𝓝 z, p (w, 0) = 0) (hx : ∀ s, HasDerivAt X (p (z, s)) s)
    (hacc : ∀ s, HasDerivAt (fun u => p (z, u)) (-C s * X s) s)
    (hc : ∀ s, 0 < C s ∧ C s ≤ 2001 / 2000) (hx0 : 0 < X 0)
    (ht : 0 < t) (hT : t ≤ 401 / 100) (hxt : X t < 0) (hrt : p (z, t) = 0)
    (hy : ContDiffAt ℝ ∞ y (z, t)) (hv : ContDiffAt ℝ ∞ v (z, t))
    (hdy : HasDerivAt (fun s => y (z, s)) (g * v (z, t)) t)
    (hdv : HasDerivAt (fun s => v (z, s)) (-g * C t * y (z, t)) t) :
    let G := projected r b (signedReturn i (firstTime p) y v)
    firstTime p z = t ∧ ContDiffAt ℝ ∞ G z ∧
    G z = project r (highSign i • (y (z, t), v (z, t)) - b) ∧
    ∀ d : E, fderiv ℝ G z d =
      project r (highSign i • raw_column g (X t) (C t) (y (z, t)) (v (z, t))
        (fderiv ℝ (fun w => p (w, t)) z d)
        (fderiv ℝ (fun w => y (w, t)) z d)
        (fderiv ℝ (fun w => v (w, t)) z d)) := by
  obtain ⟨heq, hτ, hzero⟩ := oscillator_firstTime hp h0 hx hacc hc hx0 ht hT hxt hrt
  have hs := contDiffAt_signedReturn i hy hv hτ heq
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨heq, contDiffAt_projected r b hs, ?_, ?_⟩
  · change project r (highSign i • (y (z, firstTime p z), v (z, firstTime p z)) - b) = _
    rw [heq]
  · intro d
    rw [fderiv_projected r b (hs.differentiableAt hn) d]
    exact congrArg (project r) (signed_return_column i ((hp t).differentiableAt hn)
      (hacc t) (mul_ne_zero (hc t).1.ne' hxt.ne) (hy.differentiableAt hn)
      (hv.differentiableAt hn) hdy hdv (hτ.differentiableAt hn) heq hzero d)

end Kirchhoff.Certificate.Event
