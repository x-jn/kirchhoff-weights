module

public import Weights.OldForm

@[expose] public section

/-!
# Uniform expansion of a full period, with a moving coefficient

The unit interval is the period parameter. Its speed s is the product of
the physical frequency and the period in the same units. We prove the
first order expansion, coercivity and a Lipschitz estimate for the
normalized generator directly from the passive oscillator.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.PassiveTransfer Gevrey.Averaging Real Set MeasureTheory

variable {M r r' ε : ℝ} {c d : ℝ → ℝ}

/-- Bounded positive period profile, parametrized by the unit interval. -/
def Regular (M : ℝ) (c : ℝ → ℝ) : Prop :=
  Continuous c ∧ ∀ u ∈ Icc (0:ℝ) 1, Admissible M (c u)

def mean (c : ℝ → ℝ) : ℝ := ∫ u in (0:ℝ)..1, c u

def turn (c : ℝ → ℝ) (r : ℝ) : Op := transfer c r 0 1

def frame (c : ℝ → ℝ) (r : ℝ) : Op := normalized (turn c r) r

theorem Regular.mean_bounds (hc : Regular M c) : Admissible M (mean c) := by
  have hi := hc.1.intervalIntegrable (0:ℝ) 1 (μ := volume)
  constructor
  · have h := intervalIntegral.integral_mono_on (zero_le_one : (0:ℝ) ≤ 1)
      (intervalIntegrable_const (c := M⁻¹)) hi (fun t ht => (hc.2 t ht).1)
    simpa [mean] using h
  · have h := intervalIntegral.integral_mono_on (zero_le_one : (0:ℝ) ≤ 1)
      hi (intervalIntegrable_const (c := M)) (fun t ht => (hc.2 t ht).2)
    simpa [mean] using h

theorem Regular.abs (hc : Regular M c) (hM : 1 ≤ M) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |c u| ≤ M := by
  rw [abs_of_pos ((hc.2 u hu).pos hM)]
  exact (hc.2 u hu).2

theorem Regular.speed_le (hc : Regular M c) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hs : r*M ≤ 1) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |r * c u| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (hc.abs hM hu) hr).trans hs

theorem speed_one (hM : 1 ≤ M) (hr : 0 ≤ r) (hs : r*M ≤ 1) : |r| ≤ 1 := by
  rw [abs_of_nonneg hr]
  exact (le_mul_of_one_le_right hr hM).trans hs

theorem Regular.transfers (hc : Regular M c) (hM : Real.exp 1 ≤ M)
    (hr : 0 ≤ r) (hs : r*M ≤ 1) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (z : Pair) :
    ‖transfer c r 0 u z‖ ≤ M * ‖z‖ := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  exact (norm_unit_le hc.1 zero_le_one (speed_one hm hr hs)
    (fun t ht => hc.speed_le hm hr hs ht) z hu).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

theorem Regular.norm_turn (hc : Regular M c) (hM : Real.exp 1 ≤ M)
    (hr : 0 ≤ r) (hs : r*M ≤ 1) : ‖turn c r‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ ((Real.exp_pos _).le.trans hM)
    (hc.transfers hM hr hs (right_mem_Icc.mpr zero_le_one))

theorem continuous_basic {y : ℝ → Pair} (hc : Continuous c) (hy : Continuous y) :
    Continuous (fun t => basic (c t) (y t)) := by
  simp only [basic_apply]
  exact hy.snd.prodMk (hc.neg.mul hy.fst)

theorem continuous_orbit (hc : Continuous c) (r : ℝ) (z : Pair) :
    Continuous (fun t => transfer c r 0 t z) :=
  (solves hc r 0 z).continuous_x.prodMk (solves hc r 0 z).continuous_v

theorem evolution (hc : Continuous c) (r t : ℝ) (z : Pair) :
    r • (∫ u in (0:ℝ)..t, basic (c u) (transfer c r 0 u z)) =
      transfer c r 0 t z - z := by
  have hder (u : ℝ) : HasDerivAt (fun y => transfer c r 0 y z)
      (r • basic (c u) (transfer c r 0 u z)) u := by
    refine (((solves hc r 0 z u).1.prodMk (solves hc r 0 z u).2)).congr_deriv ?_
    ext <;> simp [basic_apply]
    ring
  have hcont := continuous_const (y := r) |>.smul
    (continuous_basic hc (continuous_orbit hc r z))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u)
    (hcont.intervalIntegrable (0:ℝ) t)
  rw [intervalIntegral.integral_smul, transfer_self hc] at h
  exact h

/-- Integration of the vector generator at a fixed vector. -/
theorem mean_formula (hc : Continuous c) (z : Pair) :
    (∫ t in (0:ℝ)..1, basic (c t) z) = basic (mean c) z := by
  have hi : IntervalIntegrable (fun t => basic (c t) z) volume 0 1 :=
    (continuous_basic hc continuous_const).intervalIntegrable _ _
  ext
  · have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hi
    change (∫ t in (0:ℝ)..1, z.2) = (∫ t in (0:ℝ)..1, basic (c t) z).1 at h
    rw [← h, basic_apply, intervalIntegral.integral_const]
    simp
  · have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi
    change (∫ t in (0:ℝ)..1, -c t * z.1) = (∫ t in (0:ℝ)..1, basic (c t) z).2 at h
    rw [← h, basic_apply, intervalIntegral.integral_mul_const, intervalIntegral.integral_neg]
    rfl

theorem Regular.motion (hc : Regular M c) (hM : Real.exp 1 ≤ M)
    (hr : 0 ≤ r) (hs : r*M ≤ 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : Pair) :
    ‖transfer c r 0 t z - z‖ ≤ r * M^2 * ‖z‖ := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  rw [← evolution hc.1, norm_smul, Real.norm_eq_abs r, abs_of_nonneg hr]
  have hv (u : ℝ) (hu : u ∈ uIoc (0:ℝ) t) :
      ‖basic (c u) (transfer c r 0 u z)‖ ≤ M * (M * ‖z‖) := by
    rw [uIoc_of_le ht.1] at hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.trans ht.2⟩
    exact ((basic (c u)).le_of_opNorm_le (basic_bound hm (hc.2 u hu')) _).trans
      (mul_le_mul_of_nonneg_left (hc.transfers hM hr hs hu' z) hm0)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hv
  rw [sub_zero, abs_of_nonneg ht.1] at hb
  refine (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_of_le_one_right (by positivity) ht.2)) hr).trans_eq ?_
  ring

theorem Regular.turn_sub_one (hc : Regular M c) (hM : Real.exp 1 ≤ M)
    (hr : 0 ≤ r) (hs : r*M ≤ 1) : ‖turn c r - 1‖ ≤ r * M^2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (hc.motion hM hr hs (right_mem_Icc.mpr zero_le_one))

/-- The first-order error of the normalized generator. There is no
frequency-independent per-return error. -/
theorem Regular.expansion (hc : Regular M c) (hM : Real.exp 1 ≤ M)
    (hr : 0 < r) (hs : r*M ≤ 1) :
    ‖frame c r - basic (mean c)‖ ≤ r * M^3 := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have h₁ : frame c r z = ∫ u in (0:ℝ)..1, basic (c u) (transfer c r 0 u z) := by
    rw [frame, normalized_apply, turn, ← evolution hc.1, inv_smul_smul₀ hr.ne']
  have hi := (continuous_basic hc.1 (continuous_orbit hc.1 r z)).intervalIntegrable (0:ℝ) 1
    (μ := volume)
  have hi' : IntervalIntegrable (fun u => basic (c u) z) volume 0 1 :=
    (continuous_basic hc.1 continuous_const).intervalIntegrable _ _
  change ‖frame c r z - basic (mean c) z‖ ≤ _
  rw [h₁, ← mean_formula hc.1, ← intervalIntegral.integral_sub hi hi']
  have hv (u : ℝ) (hu : u ∈ uIoc (0:ℝ) 1) :
      ‖basic (c u) (transfer c r 0 u z) - basic (c u) z‖ ≤ r*M^3*‖z‖ := by
    rw [uIoc_of_le zero_le_one] at hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
    rw [← map_sub]
    refine ((basic (c u)).le_of_opNorm_le (basic_bound hm (hc.2 u hu')) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hc.motion hM hr.le hs hu' z) hm0).trans_eq ?_
    ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hv

theorem Regular.near (hc : Regular M c) (hM : Real.exp 1 ≤ M)
    (hr : 0 < r) (hs : r*M ≤ 1) (hsmall : 4*M*(r*M^3) ≤ 1) :
    Near M (mean c) (frame c r) := by
  have hm := (Real.exp_pos _).le.trans hM
  exact ⟨hc.mean_bounds, (mul_le_mul_of_nonneg_left (hc.expansion hM hr hs)
    (by positivity : 0 ≤ 4*M)).trans hsmall⟩


theorem smul_frame (c : ℝ → ℝ) (hr : 0 < r) :
    r • frame c r = turn c r - 1 := by
  rw [frame, normalized, smul_inv_smul₀ hr.ne']

/-- The normalized generator is Lipschitz uniformly down to zero speed.
Both input errors are relative to the first speed. -/
theorem Regular.frame_lip (hc : Regular M c) (hd : Regular M d)
    (hM : Real.exp 1 ≤ M) (hr : 0 < r) (hr' : 0 < r')
    (hs : r*M ≤ 1) (hs' : r'*M ≤ 1) (hsmall' : 4*M*(r'*M^3) ≤ 1)
    (he : 0 ≤ ε) (hΔ : |r-r'| ≤ r*ε)
    (hΔc : ∀ u ∈ Icc (0:ℝ) 1, |r*c u-r'*d u| ≤ r*ε) :
    ‖frame c r - frame d r'‖ ≤ (M^2+2*M)*ε := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  have hb : ‖turn c r-turn d r'‖ ≤ r*ε * M^2 :=
    (perturbation hc.1 hd.1 le_rfl (mul_nonneg hr.le he)
      (speed_one hm hr.le hs) (speed_one hm hr'.le hs')
      (fun _ hu => hc.speed_le hm hr.le hs hu)
      (fun _ hu => hd.speed_le hm hr'.le hs' hu) hΔ hΔc).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hM _) (by positivity))
  have hb' := (hd.near hM hr' hs' hsmall').bound hm
  have heq : r • (frame c r - frame d r') =
      turn c r - turn d r' - (r-r') • frame d r' := by
    rw [smul_sub, sub_smul r r' (frame d r'), smul_frame c hr, smul_frame d hr']
    abel
  apply le_of_mul_le_mul_left _ hr
  have hex : r*‖frame c r - frame d r'‖ = ‖r • (frame c r - frame d r')‖ := by
    rw [norm_smul, Real.norm_eq_abs r, abs_of_pos hr]
  rw [hex, heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (add_le_add hb (mul_le_mul hΔ hb' (norm_nonneg _) (by positivity))).trans_eq (by ring)

/-- Physical period and its coefficient on the normalized interval. -/
structure Period where
  duration : ℝ
  curve : ℝ → ℝ

namespace Period

def ofPhysical (c : ℝ → ℝ) (T : ℝ) : Period := ⟨T, fun u => c (T * u)⟩

def meanValue (p : Period) := mean p.curve

def speed (p : Period) (ρ : ℝ) := p.duration * ρ

def U (p : Period) (ρ : ℝ) : Op := turn p.curve (p.speed ρ)

def B (p : Period) (ρ : ℝ) : Op := frame p.curve (p.speed ρ)

theorem U_physical {c : ℝ → ℝ} (hc : Continuous c) (ρ T : ℝ) :
    (ofPhysical c T).U ρ = transfer c ρ 0 T := by
  simpa only [Period.U, speed, ofPhysical, turn, sub_zero, zero_add] using
    unit_interval hc ρ 0 T

theorem mean_physical (c : ℝ → ℝ) {T : ℝ} (ht : 0 < T) :
    (ofPhysical c T).meanValue = (∫ t in (0:ℝ)..T, c t) / T := by
  rw [meanValue, ofPhysical, mean]
  dsimp only
  rw [intervalIntegral.integral_comp_mul_left c ht.ne', mul_zero, mul_one,
    smul_eq_mul, div_eq_inv_mul]

/-- Changing the orbit speed by a common factor preserves the entire
normalized coefficient, not merely its integral. -/
theorem retime_curve (c : ℝ → ℝ) (T : ℝ) {a : ℝ} (ha : 0 < a) :
    (ofPhysical (fun t => c (a*t)) (T/a)).curve = (ofPhysical c T).curve := by
  funext u
  change c (a * (T/a * u)) = c (T*u)
  rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']

theorem retime_mean (c : ℝ → ℝ) (T : ℝ) {a : ℝ} (ha : 0 < a) :
    (ofPhysical (fun t => c (a*t)) (T/a)).meanValue = (ofPhysical c T).meanValue := by
  rw [meanValue, retime_curve _ _ ha]
  rfl

theorem retime_B (c : ℝ → ℝ) (T ρ : ℝ) {a : ℝ} (ha : 0 < a) :
    (ofPhysical (fun t => c (a*t)) (T/a)).B (a*ρ) = (ofPhysical c T).B ρ := by
  rw [B, B, retime_curve _ _ ha]
  have h : T/a * (a*ρ) = T*ρ := by rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
  exact congrArg (frame (ofPhysical c T).curve) h

def Valid (M : ℝ) (p : Period) : Prop :=
  Admissible M p.duration ∧ Regular M p.curve

/-- The raw changes actually supplied by a smooth family of marked orbits. -/
def Close (p q : Period) (δ : ℝ) : Prop :=
  |p.duration-q.duration| ≤ δ ∧ ∀ u ∈ Icc (0:ℝ) 1, |p.curve u - q.curve u| ≤ δ

/-- Smallness depends only on the positive lower and upper bounds. -/
def Slow (M ρ : ℝ) : Prop := 0 < ρ ∧ 4*M^5*ρ ≤ 1

variable {p q : Period} {ρ δ : ℝ}

theorem Valid.of_physical (hc : Continuous c) {T : ℝ} (ht : Admissible M T)
    (hM : 1 ≤ M) (hb : ∀ u ∈ Icc 0 T, Admissible M (c u)) :
    Valid M (ofPhysical c T) := by
  refine ⟨ht, hc.comp (continuous_const.mul continuous_id), fun u hu => ?_⟩
  have ht' := (ht.pos hM).le
  exact hb _ ⟨mul_nonneg ht' hu.1, mul_le_of_le_one_right ht' hu.2⟩

theorem Valid.speed_bounds (hp : Valid M p) (hM : 1 ≤ M) (hs : Slow M ρ) :
    0 < p.speed ρ ∧ p.speed ρ * M ≤ 1 ∧ 4*M*(p.speed ρ*M^3) ≤ 1 := by
  have hm := zero_le_one.trans hM
  have hρ := hs.1
  have ht : 0 < p.speed ρ := mul_pos (hp.1.pos hM) hρ
  have he : 4*M*(p.speed ρ*M^3) ≤ 1 := by
    calc
      _ ≤ 4*M*(M*ρ*M^3) := by
        unfold speed
        gcongr
        exact hp.1.2
      _ = 4*M^5*ρ := by ring
      _ ≤ _ := hs.2
  have hf := mul_le_mul_of_nonneg_left (one_le_pow₀ hM (n := 3))
    (mul_nonneg hm ht.le)
  exact ⟨ht, by linarith only [hf, he], he⟩

theorem Valid.near (hp : Valid M p) (hM : Real.exp 1 ≤ M) (hs : Slow M ρ) :
    Near M p.meanValue (p.B ρ) := by
  obtain ⟨hr,h₁,h₂⟩ := hp.speed_bounds ((Real.one_le_exp zero_le_one).trans hM) hs
  exact hp.2.near hM hr h₁ h₂

theorem Valid.B_sub_basic (hp : Valid M p) (hM : Real.exp 1 ≤ M) (hs : Slow M ρ) :
    ‖p.B ρ - basic p.meanValue‖ ≤ M^4 * ρ := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  obtain ⟨hr,h₁,_⟩ := hp.speed_bounds hm hs
  refine (hp.2.expansion hM hr h₁).trans ?_
  calc
    _ ≤ M*ρ*M^3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp.1.2 hs.1.le) (by positivity)
    _ = _ := by ring

theorem Valid.U_norm (hp : Valid M p) (hM : Real.exp 1 ≤ M) (hs : Slow M ρ) :
    ‖p.U ρ‖ ≤ M := by
  obtain ⟨hr,h₁,_⟩ := hp.speed_bounds ((Real.one_le_exp zero_le_one).trans hM) hs
  exact hp.2.norm_turn hM hr.le h₁

theorem Valid.U_sub_one (hp : Valid M p) (hM : Real.exp 1 ≤ M) (hs : Slow M ρ) :
    ‖p.U ρ - 1‖ ≤ M^3*ρ := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  obtain ⟨hr,h₁,_⟩ := hp.speed_bounds hm hs
  refine (hp.2.turn_sub_one hM hr.le h₁).trans ?_
  calc
    _ ≤ M*ρ*M^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp.1.2 hs.1.le) (by positivity)
    _ = _ := by ring

theorem Valid.area (hp : Valid M p) (ρ : ℝ) : Area (p.U ρ) :=
  area_transfer hp.2.1 _ _ _

theorem Valid.invariant (hp : Valid M p) (ρ : ℝ) (z : Pair) :
    quad (p.B ρ) (p.U ρ z) = quad (p.B ρ) z :=
  Old.invariant (hp.area ρ) _ z

theorem Close.nonneg (h : Close p q δ) : 0 ≤ δ := (abs_nonneg _).trans h.1

theorem Close.speed_sub (h : Close p q δ) (hp : Valid M p)
    (hM : 1 ≤ M) (hr : 0 ≤ ρ) :
    |p.speed ρ - q.speed ρ| ≤ p.speed ρ * (M*δ) := by
  have hm := zero_lt_one.trans_le hM
  have he : 1 ≤ M * p.duration := by
    simpa [hm.ne'] using mul_le_mul_of_nonneg_left hp.1.1 hm.le
  rw [speed, speed, ← sub_mul, abs_mul, abs_of_nonneg hr]
  calc
    _ ≤ δ * ρ := mul_le_mul_of_nonneg_right h.1 hr
    _ ≤ (M * p.duration) * (δ * ρ) := le_mul_of_one_le_left (mul_nonneg h.nonneg hr) he
    _ = _ := by ring

theorem Close.fields (h : Close p q δ) (hp : Valid M p) (hq : Valid M q)
    (hM : 1 ≤ M) (hr : 0 ≤ ρ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |p.speed ρ * p.curve u - q.speed ρ * q.curve u| ≤ p.speed ρ * ((1+M^2)*δ) := by
  have hm := zero_le_one.trans hM
  have hs : 0 ≤ p.speed ρ := mul_nonneg (hp.1.pos hM).le hr
  refine (abs_sub_le _ (p.speed ρ * q.curve u) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hs]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h.2 _ hu) hs)
    (mul_le_mul (h.speed_sub hp hM hr) (hq.2.abs hM hu) (abs_nonneg _)
      (mul_nonneg hs (mul_nonneg hm h.nonneg)))).trans_eq (by ring)

def lip (M : ℝ) := (M^2+2*M)*(1+M^2)

theorem Close.B_sub (h : Close p q δ) (hp : Valid M p) (hq : Valid M q)
    (hM : Real.exp 1 ≤ M) (hs : Slow M ρ) :
    ‖p.B ρ - q.B ρ‖ ≤ lip M * δ := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  obtain ⟨hr,hr₁,_⟩ := hp.speed_bounds hm hs
  obtain ⟨hr',hr₁',hr₂'⟩ := hq.speed_bounds hm hs
  have hd := h.nonneg
  have hb : M ≤ 1+M^2 := by nlinarith only [hm]
  rw [lip, mul_assoc]
  exact hp.2.frame_lip hq.2 hM hr hr' hr₁ hr₁' hr₂' (by positivity)
    ((h.speed_sub hp hm hs.1.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hd) hr.le))
    (fun _ hu => h.fields hp hq hm hs.1.le hu)


/-- The passive transfer perturbation has the factor ρ, including a
change of duration. This applies, for example, to rounded active arcs. -/
def transferLip (M : ℝ) := M^3 * (1+M^2)

theorem Close.U_sub (h : Close p q δ) (hp : Valid M p) (hq : Valid M q)
    (hM : Real.exp 1 ≤ M) (hs : Slow M ρ) :
    ‖p.U ρ - q.U ρ‖ ≤ transferLip M * ρ * δ := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  obtain ⟨hr,hr₁,_⟩ := hp.speed_bounds hm hs
  obtain ⟨hr',hr₁',_⟩ := hq.speed_bounds hm hs
  have hd := h.nonneg
  have hb : M ≤ 1+M^2 := by nlinarith only [hm]
  have hΔ : |p.speed ρ-q.speed ρ| ≤ p.speed ρ * ((1+M^2)*δ) :=
    (h.speed_sub hp hm hs.1.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hd) hr.le)
  have hu := perturbation hp.2.1 hq.2.1 le_rfl (by positivity)
    (speed_one hm hr.le hr₁) (speed_one hm hr'.le hr₁')
    (fun _ hu => hp.2.speed_le hm hr.le hr₁ hu)
    (fun _ hu => hq.2.speed_le hm hr'.le hr₁' hu) hΔ
    (fun _ hu => h.fields hp hq hm hs.1.le hu)
  refine hu.trans ?_
  have hρ := hs.1
  have ht : p.speed ρ ≤ M*ρ := mul_le_mul_of_nonneg_right hp.1.2 hs.1.le
  exact (mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity))
    (pow_le_pow_left₀ (Real.exp_pos _).le hM _) (by positivity) (by positivity)).trans_eq
    (by unfold transferLip; ring)

theorem Close.mean_sub (h : Close p q δ) (hp : Valid M p) (hq : Valid M q) :
    |p.meanValue - q.meanValue| ≤ δ := by
  have hi := hp.2.1.intervalIntegrable (0:ℝ) 1 (μ := volume)
  have hj := hq.2.1.intervalIntegrable (0:ℝ) 1 (μ := volume)
  rw [meanValue, meanValue, mean, mean, ← intervalIntegral.integral_sub hi hj,
    ← Real.norm_eq_abs]
  have hv (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖p.curve t - q.curve t‖ ≤ δ := by
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]
    exact h.2 t ⟨ht.1.le, ht.2⟩
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hv

end Period
end Kirchhoff.Weights.Old
