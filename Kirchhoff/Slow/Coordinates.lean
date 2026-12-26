module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local coordinates for a pair of nearly equal frequencies

The two columns of the physical state are rotated together. The larger
eigenvalue of their Gram matrix selects an axis. We lift its angle locally
by centering a half-angle formula at the reference angle. This gives an
explicit smooth inverse on the region with separated eigenvalues and
nonzero detuning. The forward formula also makes sense at zero detuning.
-/

noncomputable section

open Real Filter Topology
open scoped ContDiff

namespace Kirchhoff.Slow.Coordinates

abbrev Pair := ℝ × ℝ
abbrev Point := Pair × Pair

def dot (q p : Pair) : ℝ := q.1 * p.1 + q.2 * p.2
def det (q p : Pair) : ℝ := q.1 * p.2 - q.2 * p.1
def sq (q : Pair) : ℝ := q.1 ^ 2 + q.2 ^ 2
def perp (q : Pair) : Pair := (-q.2, q.1)

def aux (ε : ℝ) (q : Pair) (ℓ : ℝ) : Pair := (ε * ℓ / sq q) • perp q

def mix (θ : ℝ) (q p : Pair) : Point :=
  (cos θ • q - sin θ • p, sin θ • q + cos θ • p)

/-- The input is `((x,v),(θ,ℓ))`. Each output component is a modal pair. -/
def chart (ε : ℝ) (z : Point) : Point := mix z.2.1 z.1 (aux ε z.1 z.2.2)

theorem sq_nonneg (q : Pair) : 0 ≤ sq q := add_nonneg (_root_.sq_nonneg _) (_root_.sq_nonneg _)

theorem sq_pos_iff (q : Pair) : 0 < sq q ↔ q ≠ 0 := by
  constructor
  · rintro h rfl
    simp [sq] at h
  · intro h
    by_contra! hx
    apply h
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
      unfold sq at hx <;> nlinarith [_root_.sq_nonneg q.1, _root_.sq_nonneg q.2]

@[simp] theorem dot_self (q : Pair) : dot q q = sq q := by
  simp [dot, sq, pow_two]

@[simp] theorem dot_aux (ε : ℝ) (q : Pair) (ℓ : ℝ) : dot q (aux ε q ℓ) = 0 := by
  simp [aux, dot, perp]
  ring

@[simp] theorem det_aux (ε : ℝ) {q : Pair} (hq : sq q ≠ 0) (ℓ : ℝ) :
    det q (aux ε q ℓ) = ε * ℓ := by
  calc
    _ = ε * ℓ / sq q * sq q := by simp [det, aux, perp, sq]; ring
    _ = _ := div_mul_cancel₀ _ hq

theorem sq_aux (ε : ℝ) (q : Pair) (ℓ : ℝ) :
    sq (aux ε q ℓ) = (ε * ℓ) ^ 2 / sq q := by
  by_cases h : sq q = 0
  · rw [aux, h, div_zero, zero_smul, div_zero]; simp [sq]
  calc
    _ = (ε * ℓ / sq q) ^ 2 * sq q := by simp [aux, perp, sq]; ring
    _ = _ := by field_simp

theorem mix_add (φ θ : ℝ) (q p : Pair) :
    mix φ (mix θ q p).1 (mix θ q p).2 = mix (φ + θ) q p := by
  ext <;> simp [mix, cos_add, sin_add] <;> ring

@[simp] theorem mix_zero (q p : Pair) : mix 0 q p = (q, p) := by simp [mix]

theorem det_mix (θ : ℝ) (q p : Pair) : det (mix θ q p).1 (mix θ q p).2 = det q p := by
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * det q p := by simp [-sin_sq_add_cos_sq, det, mix]; ring
    _ = _ := by rw [sin_sq_add_cos_sq, one_mul]

theorem det_chart (ε : ℝ) (z : Point) (hq : sq z.1 ≠ 0) :
    det (chart ε z).1 (chart ε z).2 = ε * z.2.2 := by
  rw [chart, det_mix, det_aux ε hq]

theorem chart_neg (ε : ℝ) (q : Pair) (θ ℓ : ℝ) :
    chart ε (-q, θ, ℓ) = -chart ε (q, θ, ℓ) := by
  ext <;> simp [chart, mix, aux, perp, sq] <;> ring

theorem chart_period (ε : ℝ) (q : Pair) (θ ℓ : ℝ) :
    chart ε (-q, θ + π, ℓ) = chart ε (q, θ, ℓ) := by
  rw [chart_neg]
  ext <;> simp [chart, mix, cos_add_pi, sin_add_pi] <;> ring

@[simp] theorem left_plane (ε : ℝ) (q : Pair) :
    chart ε (q, 0, 0) = (q, 0) := by simp [-sin_sq_add_cos_sq, chart, aux]

@[simp] theorem right_plane (ε : ℝ) (q : Pair) :
    chart ε (q, π / 2, 0) = (0, q) := by simp [-sin_sq_add_cos_sq, chart, mix, aux]

theorem add_sq_mix (θ : ℝ) (q p : Pair) :
    sq (mix θ q p).1 + sq (mix θ q p).2 = sq q + sq p := by
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * (sq q + sq p) := by simp [-sin_sq_add_cos_sq, sq, mix]; ring
    _ = _ := by rw [sin_sq_add_cos_sq, one_mul]

theorem fst_sq_mix (θ : ℝ) (q p : Pair) :
    (mix θ q p).1.1 ^ 2 + (mix θ q p).2.1 ^ 2 = q.1 ^ 2 + p.1 ^ 2 := by
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * (q.1 ^ 2 + p.1 ^ 2) := by simp [-sin_sq_add_cos_sq, mix]; ring
    _ = _ := by rw [sin_sq_add_cos_sq, one_mul]

theorem snd_sq_mix (θ : ℝ) (q p : Pair) :
    (mix θ q p).1.2 ^ 2 + (mix θ q p).2.2 ^ 2 = q.2 ^ 2 + p.2 ^ 2 := by
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * (q.2 ^ 2 + p.2 ^ 2) := by simp [-sin_sq_add_cos_sq, mix]; ring
    _ = _ := by rw [sin_sq_add_cos_sq, one_mul]

/-- Matrix action of the Gram matrix of the two physical vectors. -/
def gram (w : Point) (r : Pair) : Pair :=
  let y := r.1 • w.1 + r.2 • w.2
  (dot w.1 y, dot w.2 y)

theorem gram_axes (θ : ℝ) (q p : Pair) (h : dot q p = 0) :
    gram (mix θ q p) (cos θ, sin θ) = sq q • (cos θ, sin θ) ∧
    gram (mix θ q p) (-sin θ, cos θ) = sq p • (-sin θ, cos θ) ∧
    det (cos θ, sin θ) (-sin θ, cos θ) = 1 := by
  have hq : cos θ • (mix θ q p).1 + sin θ • (mix θ q p).2 = q := by
    simpa only [mix, cos_neg, sin_neg, neg_smul, sub_neg_eq_add] using
      congrArg Prod.fst ((mix_add (-θ) θ q p).trans (by rw [neg_add_cancel, mix_zero]))
  have hp : -sin θ • (mix θ q p).1 + cos θ • (mix θ q p).2 = p := by
    simpa only [mix, cos_neg, sin_neg] using
      congrArg Prod.snd ((mix_add (-θ) θ q p).trans (by rw [neg_add_cancel, mix_zero]))
  unfold dot at h
  refine ⟨?_, ?_, ?_⟩
  · simp only [gram, hq]
    ext <;> simp [mix, dot, sq] <;> first | linear_combination - sin θ * h | linear_combination cos θ * h
  · simp only [gram, hp]
    ext <;> simp [mix, dot, sq] <;> first | linear_combination cos θ * h | linear_combination sin θ * h
  · simp only [det]
    nlinarith [sin_sq_add_cos_sq θ]

/-- Twice the off-diagonal entry after rotation. -/
theorem dot_mix (θ : ℝ) (q p : Pair) :
    2 * dot (mix θ q p).1 (mix θ q p).2 =
      (sq q - sq p) * sin (2 * θ) + 2 * dot q p * cos (2 * θ) := by
  rw [sin_two_mul, cos_two_mul']
  simp [mix, dot, sq]
  ring

/-- The difference of the diagonal entries after rotation. -/
theorem gap_mix (θ : ℝ) (q p : Pair) :
    sq (mix θ q p).1 - sq (mix θ q p).2 =
      (sq q - sq p) * cos (2 * θ) - 2 * dot q p * sin (2 * θ) := by
  rw [sin_two_mul, cos_two_mul']
  simp [mix, dot, sq]
  ring

/-- Rotating a physical pair by `-θ` recovers its two orthogonal vectors. -/
def rotate (θ : ℝ) (w : Point) : Point := mix θ w.1 w.2

theorem rotate_add (φ θ : ℝ) (w : Point) :
    rotate φ (rotate θ w) = rotate (φ + θ) w := mix_add φ θ w.1 w.2

@[simp] theorem rotate_zero (w : Point) : rotate 0 w = w := by simp [rotate]

def gap (w : Point) : ℝ := sq w.1 - sq w.2
def off (w : Point) : ℝ := 2 * dot w.1 w.2

theorem gap_rotate (θ : ℝ) (w : Point) :
    gap (rotate θ w) = gap w * cos (2 * θ) - off w * sin (2 * θ) := gap_mix θ w.1 w.2

theorem off_rotate (θ : ℝ) (w : Point) :
    off (rotate θ w) = gap w * sin (2 * θ) + off w * cos (2 * θ) := dot_mix θ w.1 w.2

/-- Local displacement from the reference angle, lying in `(-π/4,π/4)`. -/
def angle (w : Point) : ℝ := arctan (off w / gap w) / 2

def align (w : Point) : Point := rotate (-angle w) w

theorem angle_rotate {w : Point} (h : 0 < gap w) (hd : off w = 0)
    {θ : ℝ} (hθ : 2 * θ ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    angle (rotate θ w) = θ := by
  rw [angle, off_rotate, gap_rotate, hd, zero_mul, zero_mul, sub_zero, add_zero,
    mul_div_mul_left _ _ h.ne', ← tan_eq_sin_div_cos, arctan_tan hθ.1 hθ.2]
  ring

theorem align_rotate {w : Point} (h : 0 < gap w) (hd : off w = 0)
    {θ : ℝ} (hθ : 2 * θ ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    align (rotate θ w) = w := by
  rw [align, angle_rotate h hd hθ, rotate_add, neg_add_cancel, rotate_zero]

theorem angle_window (w : Point) :
    2 * angle w ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  simpa [angle, mul_div_cancel₀] using arctan_mem_Ioo (off w / gap w)

theorem align_gram {w : Point} (h : 0 < gap w) :
    dot (align w).1 (align w).2 = 0 ∧ 0 < gap (align w) := by
  let α := arctan (off w / gap w)
  have hc : 0 < cos α := cos_arctan_pos _
  have ht : sin α = off w / gap w * cos α := by
    exact (div_eq_iff hc.ne').mp ((tan_eq_sin_div_cos α).symm.trans (tan_arctan _))
  have ha : 2 * -angle w = -α := by unfold α angle; ring
  constructor
  · suffices off (align w) = 0 by
      rw [off] at this
      linarith
    rw [align, off_rotate, ha, sin_neg, cos_neg, ht]
    field_simp
    ring
  · rw [align, gap_rotate, ha, sin_neg, cos_neg, ht]
    have h0 : 0 ≤ off w ^ 2 / gap w * cos α :=
      mul_nonneg (div_nonneg (_root_.sq_nonneg _) h.le) hc.le
    have hp := mul_pos h hc
    convert add_pos_of_pos_of_nonneg hp h0 using 1
    ring

/-- Recover the orthogonal companion from a signed area. -/
theorem aux_of_orthogonal {ε : ℝ} (hε : ε ≠ 0) {q p : Pair}
    (hq : sq q ≠ 0) (hd : dot q p = 0) :
    aux ε q (det q p / ε) = p := by
  rw [aux, mul_div_cancel₀ _ hε]
  unfold dot at hd
  ext <;> simp only [perp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> unfold det sq
  · linear_combination -q.1 * hd
  · linear_combination -q.2 * hd

/-- The local sign is fixed by an interval of width π/2 around `θ₀`. -/
def source (ε θ₀ : ℝ) : Set Point :=
  {z | sq (aux ε z.1 z.2.2) < sq z.1 ∧
    2 * (z.2.1 - θ₀) ∈ Set.Ioo (-(π / 2)) (π / 2)}

def target (θ₀ : ℝ) : Set Point := {w | 0 < gap (rotate (-θ₀) w)}

def recover (ε θ₀ : ℝ) (w : Point) : Point :=
  let y := rotate (-θ₀) w
  ((align y).1, θ₀ + angle y, det w.1 w.2 / ε)

theorem mem_source {ε : ℝ} {z : Point} (h : sq (aux ε z.1 z.2.2) < sq z.1) :
    z ∈ source ε z.2.1 := by
  refine ⟨h, ?_⟩
  simp only [sub_self, mul_zero, Set.mem_Ioo]
  constructor <;> linarith [pi_pos]

theorem source_nonzero {ε θ₀ : ℝ} {z : Point} (hz : z ∈ source ε θ₀) :
    sq z.1 ≠ 0 := ((sq_nonneg _).trans_lt hz.1).ne'

theorem chart_center (ε θ₀ : ℝ) (z : Point) :
    rotate (-θ₀) (chart ε z) = rotate (z.2.1 - θ₀) (z.1, aux ε z.1 z.2.2) := by
  rw [rotate, chart, mix_add, sub_eq_neg_add]
  rfl

theorem chart_mem_target {ε θ₀ : ℝ} {z : Point} (hz : z ∈ source ε θ₀) :
    chart ε z ∈ target θ₀ := by
  change 0 < gap (rotate (-θ₀) (chart ε z))
  rw [chart_center, gap_rotate]
  simp only [off, dot_aux, mul_zero, zero_mul, sub_zero]
  exact mul_pos (sub_pos.mpr hz.1) (cos_pos_of_mem_Ioo hz.2)

theorem recover_chart {ε θ₀ : ℝ} (hε : ε ≠ 0) {z : Point} (hz : z ∈ source ε θ₀) :
    recover ε θ₀ (chart ε z) = z := by
  have h : 0 < gap (z.1, aux ε z.1 z.2.2) := sub_pos.mpr hz.1
  have hd : off (z.1, aux ε z.1 z.2.2) = 0 := by simp [off]
  simp only [recover, chart_center, align_rotate h hd hz.2, angle_rotate h hd hz.2,
    det_chart ε z (source_nonzero hz), mul_div_cancel_left₀ _ hε, add_sub_cancel, Prod.mk.eta]

theorem physical_axes {ε θ₀ : ℝ} (hε : ε ≠ 0) {w : Point} (hw : w ∈ target θ₀) :
    aux ε (align (rotate (-θ₀) w)).1 (det w.1 w.2 / ε) =
      (align (rotate (-θ₀) w)).2 := by
  have h := align_gram (w := rotate (-θ₀) w) hw
  have hq : sq (align (rotate (-θ₀) w)).1 ≠ 0 :=
    ((sq_nonneg _).trans_lt (sub_pos.mp h.2)).ne'
  have hd : det (align (rotate (-θ₀) w)).1 (align (rotate (-θ₀) w)).2 = det w.1 w.2 := by
    rw [align, rotate, det_mix, rotate, det_mix]
  rw [← hd]
  exact aux_of_orthogonal hε hq h.1

theorem recover_mem_source {ε θ₀ : ℝ} (hε : ε ≠ 0) {w : Point} (hw : w ∈ target θ₀) :
    recover ε θ₀ w ∈ source ε θ₀ := by
  simp only [source, Set.mem_ofPred_eq, recover, physical_axes hε hw, add_sub_cancel_left]
  exact ⟨sub_pos.mp (align_gram (w := rotate (-θ₀) w) hw).2, angle_window _⟩

theorem chart_recover {ε θ₀ : ℝ} (hε : ε ≠ 0) {w : Point} (hw : w ∈ target θ₀) :
    chart ε (recover ε θ₀ w) = w := by
  simp only [chart, recover, physical_axes hε hw]
  change rotate (θ₀ + angle (rotate (-θ₀) w)) (align (rotate (-θ₀) w)) = w
  rw [align, rotate_add, add_neg_cancel_right, rotate_add, add_neg_cancel, rotate_zero]

/-- Both maps are smooth on the open regions specified above. -/
theorem contDiff_sq : ContDiff ℝ ∞ sq := by unfold sq; fun_prop

theorem contDiff_gap : ContDiff ℝ ∞ gap := by unfold gap sq; fun_prop

theorem contDiff_off : ContDiff ℝ ∞ off := by unfold off dot; fun_prop

theorem contDiff_rotate (θ : ℝ) : ContDiff ℝ ∞ (rotate θ) := by
  unfold rotate mix
  fun_prop

theorem contDiffAt_aux {ε : ℝ} {z : Point} (hq : sq z.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Point => aux ε y.1 y.2.2) z := by
  have h : ContDiffAt ℝ ∞ (fun y : Point => sq y.1) z := by unfold sq; fun_prop
  unfold aux perp
  fun_prop (disch := assumption)

theorem contDiffAt_chart {ε : ℝ} {z : Point} (hq : sq z.1 ≠ 0) :
    ContDiffAt ℝ ∞ (chart ε) z := by
  have ha := contDiffAt_aux (ε := ε) hq
  unfold chart mix
  fun_prop

theorem contDiffAt_angle {w : Point} (hw : 0 < gap w) :
    ContDiffAt ℝ ∞ angle w := by
  have h : ContDiffAt ℝ ∞ (fun y : Point => off y / gap y) w :=
    contDiff_off.contDiffAt.div contDiff_gap.contDiffAt hw.ne'
  exact h.arctan.div_const 2

theorem contDiffAt_align {w : Point} (hw : 0 < gap w) :
    ContDiffAt ℝ ∞ align w := by
  have h := contDiffAt_angle hw
  unfold align rotate mix
  fun_prop

theorem contDiffAt_recover {ε θ₀ : ℝ} {w : Point} (hw : w ∈ target θ₀) :
    ContDiffAt ℝ ∞ (recover ε θ₀) w := by
  have h := (contDiff_rotate (-θ₀)).contDiffAt (x := w)
  have ha := (contDiffAt_align (w := rotate (-θ₀) w) hw).comp w h
  have hb := (contDiffAt_angle (w := rotate (-θ₀) w) hw).comp w h
  have hd : ContDiffAt ℝ ∞ (fun y : Point => det y.1 y.2) w := by unfold det; fun_prop
  exact ha.fst.prodMk ((contDiffAt_const (c := θ₀) |>.add hb).prodMk (hd.div_const ε))

theorem isOpen_source (ε θ₀ : ℝ) : IsOpen (source ε θ₀) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have ha := (contDiffAt_aux (ε := ε) (source_nonzero hz)).continuousAt
  have hs : ContinuousAt (fun y : Point => sq y.1) z := contDiff_sq.continuous.continuousAt.comp
    continuousAt_fst
  have hp := (contDiff_sq.continuous.continuousAt.comp ha).eventually_lt hs hz.1
  have ht : ContinuousAt (fun y : Point => 2 * (y.2.1 - θ₀)) z := by fun_prop
  filter_upwards [hp, ht.eventually (isOpen_Ioo.eventually_mem hz.2)] with y hy hy'
  exact ⟨hy, hy'⟩

theorem isOpen_target (θ₀ : ℝ) : IsOpen (target θ₀) :=
  isOpen_lt continuous_const (contDiff_gap.continuous.comp (contDiff_rotate (-θ₀)).continuous)

/-- A chart with a specific inverse branch. There is no uniform inverse at ε = 0. -/
def homeomorph {ε : ℝ} (hε : ε ≠ 0) (θ₀ : ℝ) : OpenPartialHomeomorph Point Point where
  toFun := chart ε
  invFun := recover ε θ₀
  source := source ε θ₀
  target := target θ₀
  map_source' _ h := chart_mem_target h
  map_target' _ h := recover_mem_source hε h
  left_inv' _ h := recover_chart hε h
  right_inv' _ h := chart_recover hε h
  continuousOn_toFun _ h := (contDiffAt_chart (ε := ε) (source_nonzero h)).continuousAt.continuousWithinAt
  continuousOn_invFun _ h := (contDiffAt_recover (ε := ε) h).continuousAt.continuousWithinAt
  open_source := isOpen_source _ _
  open_target := isOpen_target _

/-- Differential of the local inverse as a left inverse on tangent spaces. -/
theorem fderiv_recover_chart {ε θ₀ : ℝ} (hε : ε ≠ 0) {z : Point} (hz : z ∈ source ε θ₀) :
    Function.LeftInverse (fderiv ℝ (recover ε θ₀) (chart ε z)) (fderiv ℝ (chart ε) z) := by
  have h : recover ε θ₀ ∘ chart ε =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_source ε θ₀).eventually_mem hz] with y hy
    exact recover_chart hε hy
  have he := h.fderiv_eq (𝕜 := ℝ)
  have hg := (contDiffAt_recover (ε := ε) (chart_mem_target hz)).differentiableAt (by simp)
  have hf := (contDiffAt_chart (ε := ε) (source_nonzero hz)).differentiableAt (by simp)
  rw [fderiv_comp z hg hf, fderiv_id] at he
  intro v
  exact DFunLike.congr_fun he v

theorem jacobian_ne_zero {ε : ℝ} (hε : ε ≠ 0) {z : Point}
    (h : sq (aux ε z.1 z.2.2) < sq z.1) :
    LinearMap.det (fderiv ℝ (chart ε) z).toLinearMap ≠ 0 := by
  intro hd
  have hi := (fderiv_recover_chart hε (mem_source h)).injective
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd) (LinearMap.ker_eq_bot.mpr hi)

/-- The missing mode at the left and right ends, as a function of the slow variables. -/
def absentLeft (ε : ℝ) (q η : Pair) := (chart ε (q, η)).2
def absentRight (ε : ℝ) (q η : Pair) := (chart ε (q, η)).1

private theorem axis_columns {f : Pair → Pair} {θ : ℝ} {u v : Pair}
    (hf : DifferentiableAt ℝ f (θ, 0))
    (hθ : HasDerivAt (fun t => f (t, 0)) u θ)
    (hℓ : HasDerivAt (fun t => f (θ, t)) v 0) :
    fderiv ℝ f (θ, 0) (1, 0) = u ∧ fderiv ℝ f (θ, 0) (0, 1) = v := by
  have p := (hasDerivAt_id' θ).prodMk (hasDerivAt_const θ (0 : ℝ))
  have r := (hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id' (0 : ℝ))
  exact ⟨(hf.hasFDerivAt.comp_hasDerivAt θ p).unique hθ, (hf.hasFDerivAt.comp_hasDerivAt 0 r).unique hℓ⟩

private theorem hasDerivAt_aux (ε : ℝ) (q : Pair) :
    HasDerivAt (aux ε q) (aux ε q 1) 0 := by
  simpa [aux] using! (((hasDerivAt_id' (0 : ℝ)).const_mul ε).div_const (sq q)).smul_const (perp q)

theorem left_columns (ε : ℝ) (q : Pair) :
    fderiv ℝ (absentLeft ε q) (0, 0) (1, 0) = q ∧
    fderiv ℝ (absentLeft ε q) (0, 0) (0, 1) = aux ε q 1 := by
  apply axis_columns
  · change DifferentiableAt ℝ (fun η : Pair => sin η.1 • q + cos η.1 • ((ε * η.2 / sq q) • perp q)) (0, 0)
    simp only [div_eq_mul_inv]
    fun_prop
  · simpa [absentLeft, chart, mix, aux] using (Real.hasDerivAt_sin 0).smul_const q
  · simpa [absentLeft, chart, mix] using hasDerivAt_aux ε q

theorem right_columns (ε : ℝ) (q : Pair) :
    fderiv ℝ (absentRight ε q) (π / 2, 0) (1, 0) = -q ∧
    fderiv ℝ (absentRight ε q) (π / 2, 0) (0, 1) = -aux ε q 1 := by
  apply axis_columns
  · change DifferentiableAt ℝ (fun η : Pair => cos η.1 • q - sin η.1 • ((ε * η.2 / sq q) • perp q)) (π / 2, 0)
    simp only [div_eq_mul_inv]
    fun_prop
  · simpa [absentRight, chart, mix, aux] using (Real.hasDerivAt_cos (π / 2)).smul_const q
  · simpa [absentRight, chart, mix] using! (hasDerivAt_aux ε q).neg

/-- The two signs agree at each end. The derivative is invertible at fixed
nonzero detuning and its signed determinant goes to zero with ε. -/
theorem absent_determinants (ε : ℝ) {q : Pair} (hq : sq q ≠ 0) :
    det (fderiv ℝ (absentLeft ε q) (0, 0) (1, 0))
        (fderiv ℝ (absentLeft ε q) (0, 0) (0, 1)) = ε ∧
    det (fderiv ℝ (absentRight ε q) (π / 2, 0) (1, 0))
        (fderiv ℝ (absentRight ε q) (π / 2, 0) (0, 1)) = ε := by
  have hd : det q (aux ε q 1) = ε := by rw [det_aux ε hq, mul_one]
  rw [(left_columns ε q).1, (left_columns ε q).2, (right_columns ε q).1, (right_columns ε q).2]
  exact ⟨hd, by simpa [det] using hd⟩

end Kirchhoff.Slow.Coordinates
