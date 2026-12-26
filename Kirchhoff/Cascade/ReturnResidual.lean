module

public import Kirchhoff.Cascade.Residual
public import Kirchhoff.Cascade.ShortArcs
public import Kirchhoff.Dynamics.Columns
public import Kirchhoff.Dynamics.MarkReturn
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# The return estimates for actual finite modal arcs

The two trajectories may have different numbers of oscillators. A passive
comparison only uses their scalar coefficients, a frequency error, and the
difference of their stopping times. This permits an estimate independent of
the ambient dimension of the trial system.
-/

noncomputable section

namespace Kirchhoff.Cascade.ReturnResidual

open Set Filter Modal
open scoped Topology ContDiff

abbrev Pair := ℝ × ℝ
abbrev Transfer := Pair →L[ℝ] Pair

/-- The two-component linear velocity at frozen coefficient. -/
def phase (r c : ℝ) (p : Pair) : Pair := (r * p.2, -r * c * p.1)

/-- A bound for the norm of the generator of a passive oscillator. -/
def rate (U C : ℝ) : ℝ := U * (1 + C)

/-- Growth over a time window of length `D`. -/
def growth (U C D : ℝ) : ℝ := Real.exp (rate U C * D)

/-- Error amplification, including the change of stopping time. -/
def sensitivity (U C D : ℝ) : ℝ :=
  gronwallBound 0 (rate U C) ((1 + U + C) * growth U C D) D + rate U C * growth U C D

variable {r r' c c' U C D ε t t' : ℝ}

theorem rate_nonneg (hU : 0 ≤ U) (hC : 0 ≤ C) : 0 ≤ rate U C := by
  unfold rate
  positivity

theorem growth_pos (U C D : ℝ) : 0 < growth U C D := Real.exp_pos _

theorem sensitivity_nonneg (hU : 0 ≤ U) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    0 ≤ sensitivity U C D := by
  have hR := rate_nonneg hU hC
  have hG := growth_pos U C D
  have h := gronwallBound_mono (δ := 0) (ε := (1 + U + C) * growth U C D)
    le_rfl (by positivity) hR hD
  rw [gronwallBound_x0] at h
  exact add_nonneg h (mul_nonneg hR hG.le)

/-- Supremum norm bound on the passive generator. -/
theorem phase_bound (hr : |r| ≤ U) (hc : |c| ≤ C) (p : Pair) :
    ‖phase r c p‖ ≤ rate U C * ‖p‖ := by
  have hU := (abs_nonneg r).trans hr
  have hC := (abs_nonneg c).trans hc
  rw [phase, Prod.norm_mk, max_le_iff, rate, norm_mul, norm_mul, norm_mul, norm_neg,
    Real.norm_eq_abs r, Real.norm_eq_abs c]
  constructor
  · exact mul_le_mul (hr.trans (le_mul_of_one_le_right hU (by linarith)))
      (norm_snd_le _) (norm_nonneg _) (by positivity)
  · exact mul_le_mul (mul_le_mul hr (hc.trans (by linarith)) (abs_nonneg _) hU)
      (norm_fst_le _) (norm_nonneg _) (by positivity)

section Column

variable {a b : ℝ → ℝ} {f g : ℝ → Pair}

/-- Uniform growth, with no assumption on the dimension or dynamics
that produced `a`. -/
theorem column_bound (hr : |r| ≤ U)
    (ha : ∀ s ∈ Icc 0 D, |a s| ≤ C)
    (hf : ∀ s, HasDerivAt f (phase r (a s) (f s)) s)
    (ht : t ∈ Icc 0 D) :
    ‖f t‖ ≤ growth U C D * ‖f 0‖ := by
  have hb (s : ℝ) (hs : s ∈ Ico 0 D) :
      ‖phase r (a s) (f s)‖ ≤ rate U C * ‖f s‖ + 0 := by
    rw [add_zero]
    exact phase_bound hr (ha s (Ico_subset_Icc_self hs)) _
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn (fun s _ => hf s))
    (fun s _ => (hf s).hasDerivWithinAt) le_rfl hb t ht
  have hR := rate_nonneg ((abs_nonneg _).trans hr) ((abs_nonneg _).trans (ha t ht))
  rw [sub_zero, gronwallBound_ε0, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hR)) (norm_nonneg _))

theorem column_time (hr : |r| ≤ U)
    (ha : ∀ s ∈ Icc 0 D, |a s| ≤ C)
    (hf : ∀ s, HasDerivAt f (phase r (a s) (f s)) s)
    (ht : t ∈ Icc 0 D) (ht' : t' ∈ Icc 0 D) :
    ‖f t - f t'‖ ≤ rate U C * growth U C D * ‖f 0‖ * |t - t'| := by
  have hR := rate_nonneg ((abs_nonneg _).trans hr) ((abs_nonneg _).trans (ha t ht))
  rw [← Real.norm_eq_abs]
  refine (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hf s).differentiableAt) ?_ ht' ht
  intro s hs
  rw [(hf s).deriv, mul_assoc]
  exact (phase_bound hr (ha s hs) _).trans
    (mul_le_mul_of_nonneg_left (column_bound hr ha hf hs) hR)

private def one (p : Pair) : State Unit := (fun _ => p.1, fun _ => p.2)

private theorem norm_one (p : Pair) : ‖one p‖ = ‖p‖ := by
  rw [one, Prod.norm_mk, Prod.norm_def p]
  simp

private theorem norm_one_sub (p q : Pair) : ‖one p - one q‖ = ‖p - q‖ :=
  norm_one (p - q)

private theorem one_deriv (hf : ∀ s, HasDerivAt f (phase r (a s) (f s)) s) (s : ℝ) :
    HasDerivAt (fun t => one (f t)) (ShortArcs.drift (fun _ => r) (a s) (one (f s))) s := by
  have h₁ := hasFDerivAt_fst.comp_hasDerivAt s (hf s)
  have h₂ := hasFDerivAt_snd.comp_hasDerivAt s (hf s)
  exact (hasDerivAt_pi.mpr (fun _ : Unit => h₁)).prodMk
    (hasDerivAt_pi.mpr (fun _ : Unit => h₂))

/-- Comparison at equal times. Both columns are started at the same vector. -/
theorem column_equal_time (hr : |r| ≤ U) (hr' : |r'| ≤ U)
    (hrr : |r - r'| ≤ ε)
    (ha : ∀ s ∈ Icc 0 D, |a s| ≤ C) (hb : ∀ s ∈ Icc 0 D, |b s| ≤ C)
    (hab : ∀ s ∈ Icc 0 D, |a s - b s| ≤ ε)
    (hf : ∀ s, HasDerivAt f (phase r (a s) (f s)) s)
    (hg : ∀ s, HasDerivAt g (phase r' (b s) (g s)) s)
    (h₀ : f 0 = g 0) (ht : t ∈ Icc 0 D) :
    ‖f t - g t‖ ≤ gronwallBound 0 (rate U C) ((1 + U + C) * growth U C D) D * (ε * ‖g 0‖) := by
  have h := ShortArcs.system_comparison (ρ := fun _ : Unit => r) (η := fun _ => r')
    (δ := 0) (L := 0) (V := growth U C D * ‖g 0‖)
    ((abs_nonneg _).trans hr) le_rfl ((abs_nonneg _).trans hrr)
    (fun _ => hr) (fun _ => hrr) (one_deriv hf) (one_deriv hg)
    ha hb (fun s hs => by simpa only [zero_mul, zero_add] using hab s hs)
    (fun s hs => by simpa only [norm_one] using column_bound hr' hb hg hs)
    (by simp [h₀]) ht
  simp only [norm_one_sub, zero_mul, add_zero] at h
  rw [← ShortArcs.gronwall_factor, zero_mul, rate]
  rw [show (1 + U + C) * growth U C D * (ε * ‖g 0‖) =
    (1 + U + C) * ε * (growth U C D * ‖g 0‖) by ring]
  exact h

/-- Comparison at the actual, possibly different, terminal times. -/
theorem column_comparison (hr : |r| ≤ U) (hr' : |r'| ≤ U)
    (hrr : |r - r'| ≤ ε)
    (ha : ∀ s ∈ Icc 0 D, |a s| ≤ C) (hb : ∀ s ∈ Icc 0 D, |b s| ≤ C)
    (hab : ∀ s ∈ Icc 0 D, |a s - b s| ≤ ε)
    (hf : ∀ s, HasDerivAt f (phase r (a s) (f s)) s)
    (hg : ∀ s, HasDerivAt g (phase r' (b s) (g s)) s)
    (h₀ : f 0 = g 0) (ht : t ∈ Icc 0 D) (ht' : t' ∈ Icc 0 D)
    (htt : |t - t'| ≤ ε) :
    ‖f t - g t'‖ ≤ sensitivity U C D * ε * ‖g 0‖ := by
  have hG := growth_pos U C D
  have hR := rate_nonneg ((abs_nonneg _).trans hr) ((abs_nonneg _).trans (ha t ht))
  have ht₁ := column_equal_time hr hr' hrr ha hb hab hf hg h₀ ht
  have ht₂ := (column_time hr' hb hg ht ht').trans
    (mul_le_mul_of_nonneg_left htt (by positivity))
  calc
    ‖f t - g t'‖ ≤ ‖f t - g t‖ + ‖g t - g t'‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := (add_le_add ht₁ ht₂).trans_eq (by unfold sensitivity; ring)

end Column

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']
  {β β' : ℝ} {h : ι → ℝ} {h' : ι' → ℝ} {z : State ι} {z' : State ι'}

/-- The operator-norm estimate for the matrix used on a trial arc.
Comparisons of coefficients are required only on a common time window. -/
theorem transfer_comparison (hr : |r| ≤ U) (hr' : |r'| ≤ U)
    (hrr : |r - r'| ≤ ε)
    (ha : ∀ s ∈ Icc 0 D, |coeff β (flow β h z s)| ≤ C)
    (hb : ∀ s ∈ Icc 0 D, |coeff β' (flow β' h' z' s)| ≤ C)
    (hab : ∀ s ∈ Icc 0 D, |coeff β (flow β h z s) - coeff β' (flow β' h' z' s)| ≤ ε)
    (ht : t ∈ Icc 0 D) (ht' : t' ∈ Icc 0 D) (htt : |t - t'| ≤ ε) :
    ‖passiveTransfer β h z r t - passiveTransfer β' h' z' r' t'‖ ≤ sensitivity U C D * ε := by
  have hS := sensitivity_nonneg ((abs_nonneg _).trans hr)
    ((abs_nonneg _).trans (ha t ht)) (ht.1.trans ht.2)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hS ((abs_nonneg _).trans hrr))
  intro p
  change ‖passiveTransfer β h z r t p - passiveTransfer β' h' z' r' t' p‖ ≤ _
  rw [passiveTransfer_apply, passiveTransfer_apply]
  have hf : ∀ s, HasDerivAt (passiveColumn β h z r p)
      (phase r (coeff β (flow β h z s)) (passiveColumn β h z r p s)) s :=
    hasDerivAt_passiveColumn β h z r p
  have hg : ∀ s, HasDerivAt (passiveColumn β' h' z' r' p)
      (phase r' (coeff β' (flow β' h' z' s)) (passiveColumn β' h' z' r' p s)) s :=
    hasDerivAt_passiveColumn β' h' z' r' p
  simpa only [passiveColumn_zero] using
    column_comparison hr hr' hrr ha hb hab hf hg (by simp) ht ht' htt

section Section

open Modal.Mark
variable [DecidableEq ι] {o : ι}

abbrev Phase := Pair × Pair
abbrev Axis (o : ι) := {i // i ≠ o}
abbrev Parameters (ι : Type*) := (ℝ × ℝ) × (ι → ℝ)

/-- A three-mode section has exactly two retained pairs in the chart.
The first one is internal and the second one is external. -/
structure Slots (o : ι) where
  inside : Axis o
  outside : Axis o
  ne : inside ≠ outside
  cover : ∀ i, i = inside ∨ i = outside

namespace Slots

variable (l : Slots o) (b : Branch o o) (a : Parameters ι)

/-- The two retained physical pairs in section coordinates. -/
def pack (p : Phase) : Coords o :=
  fun i => if i = l.outside then p.2 else p.1

omit [Fintype ι] in
@[simp] theorem pack_inside (p : Phase) : l.pack p l.inside = p.1 := by
  simp [pack, l.ne]

omit [Fintype ι] in
@[simp] theorem pack_outside (p : Phase) : l.pack p l.outside = p.2 := by
  simp [pack]

/-- Reading both retained pairs. -/
def unpack (q : Coords o) : Phase := (q l.inside, q l.outside)

omit [Fintype ι] in
@[simp] theorem unpack_pack (p : Phase) : l.unpack (l.pack p) = p := by simp [unpack]

omit [Fintype ι] in
@[simp] theorem pack_unpack (q : Coords o) : l.pack (l.unpack q) = q := by
  funext i
  rcases l.cover i with rfl | rfl <;> simp [unpack]

theorem norm_pack (p : Phase) : ‖l.pack p‖ = ‖p‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) ?_
  · intro i
    rcases l.cover i with rfl | rfl
    · rw [pack_inside]
      exact norm_fst_le _
    · rw [pack_outside]
      exact norm_snd_le _
  · rw [Prod.norm_def]
    exact max_le (by simpa using norm_le_pi_norm (l.pack p) l.inside)
      (by simpa using norm_le_pi_norm (l.pack p) l.outside)

/-- Fixed linear coordinates preserve the product norm on the full section. -/
def coordinates : Phase ≃ₗᵢ[ℝ] Coords o where
  toFun := l.pack
  invFun := l.unpack
  left_inv := l.unpack_pack
  right_inv := l.pack_unpack
  map_add' x y := by funext i; simp [pack]; split <;> rfl
  map_smul' c x := by funext i; simp [pack]
  norm_map' := l.norm_pack

/-- Include all physical parameters of the ideal system in the branch input. -/
def params (p : Phase) : Params o := (a, l.pack p)

theorem contDiff_params : ContDiff ℝ ∞ (l.params a) :=
  (contDiff_const (c := a)).prodMk l.coordinates.toContinuousLinearEquiv.contDiff

/-- Ideal return in the internal coordinates. -/
def innerMap (p : Phase) : Pair := b.map (l.params a p) l.inside

/-- Ideal return of the external pair. -/
def outerMap (p : Phase) : Pair := b.map (l.params a p) l.outside

/-- The passive matrix for this very trajectory, at its selected return time. -/
def matrix (p : Phase) : Transfer :=
  passiveTransfer a.1.1 a.2 (start (l.params a p)) (a.2 l.outside.val) (b.time (l.params a p))

theorem start_external (p : Phase) :
    ((start (l.params a p)).1 l.outside.val, (start (l.params a p)).2 l.outside.val) = p.2 := by
  change read o (lift a.1.1 a.1.2 o (l.pack p)) l.outside = _
  rw [read_lift, pack_outside]

/-- This identity is exact along the nonlinear flow. In particular
the external oscillator may itself change the scalar coefficient. -/
theorem outerMap_eq : l.outerMap b a = Residual.transfer (l.matrix b a) := by
  funext p
  have h := passiveTransfer_flow a.1.1 a.2 (start (l.params a p))
    l.outside.val (b.time (l.params a p))
  rw [l.start_external a p] at h
  exact h.symm

theorem contDiffAt_innerMap {p : Phase} (hp : l.params a p ∈ b.source) :
    ContDiffAt ℝ ∞ (l.innerMap b a) p :=
  contDiffAt_pi.mp ((b.contDiffAt_map hp).comp p (l.contDiff_params a).contDiffAt) l.inside

theorem contDiffAt_outerMap {p : Phase} (hp : l.params a p ∈ b.source) :
    ContDiffAt ℝ ∞ (l.outerMap b a) p :=
  contDiffAt_pi.mp ((b.contDiffAt_map hp).comp p (l.contDiff_params a).contDiffAt) l.outside

set_option maxHeartbeats 600000 in
theorem contDiffAt_matrix {p : Phase} (hp : l.params a p ∈ b.source) :
    ContDiffAt ℝ ∞ (l.matrix b a) p := by
  have hstart := (contDiffAt_start (b.valid hp)).comp p (l.contDiff_params a).contDiffAt
  have htime := (b.contDiffAt_time hp).comp p (l.contDiff_params a).contDiffAt
  have hj := (contDiff_passiveTransfer_joint (ι := ι)).contDiffAt.comp p
    ((((contDiffAt_const (c := (a.1.1, a.2))).prodMk hstart).prodMk
      (contDiffAt_const (c := a.2 l.outside.val))).prodMk htime)
  exact hj

/-- At the marked orbit the exterior row is exactly the passive transfer
of the selected physical period. There is no mixed derivative at zero. -/
theorem outerMap_derivative_zero {p : Phase} (hp : l.params a p ∈ b.source) (hz : p.2 = 0)
    (v : Phase) :
    fderiv ℝ (l.outerMap b a) p v = l.matrix b a p v.2 := by
  rw [outerMap_eq, Residual.transfer_derivative
    ((l.contDiffAt_matrix b a hp).differentiableAt (by simp)), hz, map_zero, add_zero]

/-- On the tail, the mixed term in the derivative carries the same small
external reference factor as the quadratic remainder. -/
theorem outerMap_derivative {p : Phase} (hp : l.params a p ∈ b.source) (v : Phase) :
    ‖fderiv ℝ (l.outerMap b a) p v - l.matrix b a p v.2‖ ≤
      ‖fderiv ℝ (l.matrix b a) p‖ * ‖v‖ * ‖p.2‖ := by
  rw [outerMap_eq]
  exact Residual.transfer_derivative_error
    ((l.contDiffAt_matrix b a hp).differentiableAt (by simp)) v

end Slots

/-- The square of the missing velocity on a section input. -/
def inputRad (p : Params o) : ℝ := rad p.1.1.1 p.1.1.2 o p.2

theorem inputRad_positive {p : Params o} (hp : p ∈ admissible o) :
    0 < inputRad p := hp

theorem continuous_inputRad (o : ι) : Continuous (inputRad (o := o)) := by
  have hp : Continuous (pad o) := (contDiff_pad o 1).continuous
  unfold inputRad rad margin
  fun_prop

/-- Uniform crossing parameters for a branch. The margin is at the input,
the positive speed is at the receiving section. -/
structure Safe {k : ι} (b : Branch o k) (p : Params o) (D m r : ℝ) : Prop where
  source : p ∈ b.source
  margin : m ^ 2 ≤ inputRad p
  window : Icc (b.time p - r) (b.time p + r) ⊆ b.window
  duration : Icc (b.time p - r) (b.time p + r) ⊆ Icc 0 D


theorem compact_segments {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (K' : Set X) (R : ℝ), IsCompact K' ∧ 0 < R ∧
      (∀ p ∈ K, ∀ q, ‖q - p‖ ≤ R → segment ℝ p q ⊆ K') ∧ K' ⊆ V := by
  obtain ⟨R,hR,hRV⟩ := hK.exists_cthickening_subset_open hV hKV
  refine ⟨Metric.cthickening R K, R, hK.cthickening, hR, ?_, hRV⟩
  intro p hp q hq
  have hball : q ∈ Metric.closedBall p R := by rwa [Metric.mem_closedBall, dist_eq_norm]
  exact ((convex_closedBall p R).segment_subset (Metric.mem_closedBall_self hR.le)
    hball).trans (Metric.closedBall_subset_cthickening hp R)

theorem compact_windows {K V : Set ℝ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ K, Icc (t - r) (t + r) ⊆ V := by
  obtain ⟨r,hr,hr'⟩ := hK.exists_cthickening_subset_open hV hKV
  refine ⟨r,hr,fun t ht s h => hr' (Metric.closedBall_subset_cthickening ht r ?_)⟩
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith [h.1, h.2]

theorem isOpen_time {k : ι} (b : Branch o k) (D : ℝ) :
    IsOpen {p | p ∈ b.source ∧ b.time p ∈ Ioo 0 D} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h : b.time ⁻¹' Ioo 0 D ∈ 𝓝 p :=
    (b.contDiffAt_time hp.1).continuousAt (isOpen_Ioo.mem_nhds hp.2)
  exact inter_mem (b.isOpen_source.mem_nhds hp.1) h
/-- The constants controlling recovery and the window identifying the
return can be chosen once on a compact neighbourhood of the entire family
of reference inputs. They apply also to all segments to nearby trials. -/
theorem safe_neighborhood {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] {k : ι} (b : Branch o k) (a : Parameters ι)
    {f : X → Coords o} (hf : Continuous f) {K : Set X} (hK : IsCompact K)
    (hs : ∀ x ∈ K, (a, f x) ∈ b.source) (ht : ∀ x ∈ K, b.time (a, f x) ∈ Ioo 0 D) :
    ∃ (K' : Set X) (R m r : ℝ), IsCompact K' ∧ 0 < R ∧ 0 < m ∧ 0 < r ∧
      (∀ p ∈ K, ∀ q, ‖q - p‖ ≤ R → segment ℝ p q ⊆ K') ∧
      ∀ x ∈ K', Safe b (a, f x) D m r := by
  let u := fun x => (a, f x)
  have hu : Continuous u := continuous_const.prodMk hf

  have hV := (isOpen_time b D).preimage hu
  obtain ⟨K',R,hK',hR,hsub,hRV⟩ := compact_segments hK hV fun x hx => ⟨hs x hx, ht x hx⟩
  have hsrc : ∀ x ∈ K', u x ∈ b.source := fun x hx => (hRV hx).1
  have hrad := (continuous_inputRad o).comp hu
  have hpos : ∀ x ∈ K', 0 < (inputRad ∘ u) x :=
    fun x hx => inputRad_positive (b.valid (hsrc x hx))
  obtain ⟨M,hM,hM'⟩ := hK'.exists_forall_le' hrad.continuousOn hpos
  have htime : ContinuousOn (b.time ∘ u) K' :=
    b.contDiffOn_time.continuousOn.comp hu.continuousOn (fun _ hx => hsrc _ hx)
  have him : (b.time ∘ u) '' K' ⊆ b.window ∩ Ioo 0 D := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨b.time_mem _ (hsrc x hx), (hRV hx).2⟩
  obtain ⟨r,hr,hr'⟩ := compact_windows (hK'.image_of_continuousOn htime)
    (b.isOpen_window.inter isOpen_Ioo) him
  refine ⟨K', R, Real.sqrt M, r, hK', hR, Real.sqrt_pos.mpr hM, hr, hsub, ?_⟩
  intro x hx
  have hwin := hr' _ (mem_image_of_mem (b.time ∘ u) hx)
  exact ⟨hsrc x hx, (Real.sq_sqrt hM.le).le.trans (hM' x hx),
    hwin.trans inter_subset_left, (hwin.trans inter_subset_right).trans Ioo_subset_Icc_self⟩

end Section


end Kirchhoff.Cascade.ReturnResidual
